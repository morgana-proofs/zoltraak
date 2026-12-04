use super::*;

pub(super) fn universal(
    ps: &mut ProverState,
    s: &Shape,
    parts: &[Part],
    ops: &tensor::Operands,
    y: &[F128],
    z0: &[F128],
) -> (LocalPoint, F128) {
    let eqy = eq_table(y);
    let eqz = eq_table(z0);
    let maps = tables::InstanceProjection::new(y);
    let columns: Vec<_> = parts
        .iter()
        .map(|p| p.projections(&eqy, &maps, p.input.len()))
        .collect();
    let [an, ab, slot] = [&ops.native, &ops.boolean, &ops.slot].map(|v| eq_table(&native_point(v)));
    let stride = 1 << s.program.words();
    let mut tuple = vec![F128::ZERO; (1 << s.slot_bits) * stride];
    for (row, &weight) in tuple.chunks_exact_mut(stride).zip(&slot) {
        for (v, &g) in row.iter_mut().zip(&ops.gamma) {
            *v = native(g) * weight;
        }
    }
    let rows: [Vec<_>; 8] = std::array::from_fn(|ch| {
        let weights = match ch {
            0..=2 => &an,
            3..=5 => &ab,
            _ => &tuple,
        };
        let scale = native(ops.scales[ch]);
        weights.iter().map(|&v| v * scale).collect()
    });
    let mut ranges = vec![Vec::new(); parts.len()];
    for entries in [&s.program.tensor[..], &s.key.fixed[..]] {
        for run in entries.chunk_by(|a, b| a.component == b.component) {
            ranges[run[0].component as usize].push(run);
        }
    }
    let matrices = parallel::map_collect(parts.len(), |c| {
        let mut m = vec![];
        for run in &ranges[c] {
            for e in *run {
                let weight = rows[e.channel as usize][e.row as usize];
                let j = e.column.map_or(1, |x| 2 * x as usize);
                if m.len() <= j {
                    m.resize(j + 1, F128::ZERO);
                }
                m[j] += match e.coefficient {
                    [1, 0] => weight,
                    [a, 0] => weight.mul_base(F64(a)),
                    _ => weight * native(e.value()),
                };
            }
        }
        for value in &mut m {
            *value *= eqz[c];
        }
        m
    });
    let mut pairs = matrices
        .into_iter()
        .zip(&columns)
        .zip(parts)
        .map(|((mut m, col), p)| {
            let mut f = vec![F128::ZERO; (col.len() * 2).max(2)];
            for (dst, &x) in f.iter_mut().step_by(2).zip(col) {
                *dst = x;
            }
            f[1] = eqy[..p.n].iter().sum();
            let n = m.len().max(f.len());
            m.resize(n, F128::ZERO);
            f.resize(n, F128::ZERO);
            (m, f)
        })
        .collect::<Vec<_>>();
    let mut u = vec![];
    for _ in 0..1 + s.x() {
        let mut msg = [F128::ZERO; 3];
        for (m, f) in &mut pairs {
            if m.len() % 2 != 0 {
                m.push(F128::ZERO);
                f.push(F128::ZERO);
            }
            let v = crate::kernels::sumcheck::product_round(m, f);
            msg[0] += v[0];
            msg[2] += v[2];
        }
        ps.add_round_poly(&msg, false);
        let r = ps.sample();
        u.push(r);
        for (m, f) in &mut pairs {
            for v in [m, f] {
                let n = v.len().div_ceil(2);
                let mut dst = vec![F128::ZERO; n];
                crate::kernels::sumcheck::fold_adjacent(&mut dst, v, r);
                *v = dst;
            }
        }
    }
    let (mut m, mut f): (Vec<_>, Vec<_>) = pairs.iter().map(|(m, f)| (m[0], f[0])).unzip();
    m.resize(1 << s.z(), F128::ZERO);
    f.resize(m.len(), F128::ZERO);
    let (z, m, _) = poly::product(ps, m, f);
    ps.add_scalar(m);
    let ex = eq_table(&u[1..]);
    let ez = eq_table(&z);
    let mut views = [F128::ZERO; 2];
    for (j, col) in columns.iter().enumerate() {
        views[usize::from(s.program.components[j].view == View::Bit)] +=
            ez[j] * poly::dot(&ex, col);
    }
    ps.add_scalar(views[0] + views[1]);
    (
        LocalPoint {
            a: scalars(&u[1..]),
            y: scalars(y),
            z: scalars(&z),
        },
        views[0],
    )
}
