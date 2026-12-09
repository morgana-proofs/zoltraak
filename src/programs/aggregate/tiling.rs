//! Chunked suffix-equality tables and matched prefix products in immutable
//! scratch memory. Each lookup advances the cell's private read counter.
pub(super) mod address;
#[cfg(feature = "prover")]
mod lookup;
#[cfg(all(test, feature = "prover"))]
mod tests;
mod tile;
mod tree;
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Definition};
use super::{
    field::{Builder, Expr, encode as map, fields, port, sum, table, wires},
    fold::Layout,
    header, shape,
};
use crate::{E, description::WordSource, transcript::ONE};
use WordSource::Constant as C;
const ROOT: usize = shape::END;
const QUERY: usize = ROOT + 1;
const CHUNK: usize = QUERY + 1;
const SPLIT: usize = CHUNK + 1;
const LEAF: usize = SPLIT + 4;
const MATCH_Y: usize = LEAF + 1;
const MATCH_X: usize = MATCH_Y + 1;
const WORD_TILE: usize = MATCH_X + 1;
const BIT_TILE: usize = WORD_TILE + 1;
const KECCAK_TILE: usize = BIT_TILE + 1;
pub(super) const END: usize = KECCAK_TILE + 1;
pub(super) const Y: usize = 24;
const SOURCE: usize = leanvm_verifier::MAX_STACKED_LOG + 6;
const W: usize = 12;
const CURSOR: u64 = u64::from_le_bytes(*b"RCStlcur");
const TREE: u64 = u64::from_le_bytes(*b"RCStree1");
const COORD: u64 = u64::from_le_bytes(*b"RCStrbit");
const CELL: u64 = u64::from_le_bytes(*b"RCScell2");
const MATCH: u64 = u64::from_le_bytes(*b"RCSmatch");
pub(super) const POINT: u64 = u64::from_le_bytes(*b"RCStpnt1");
pub(super) const RESULT: u64 = u64::from_le_bytes(*b"RCStres1");

fn ext(words: &[WordSource]) -> Expr {
    Expr::pair(words)
}
fn lengths(l: Layout) -> [usize; 4] {
    [l.x, Y, l.z, SOURCE]
}
fn register(b: &mut Builder, key: &[WordSource], value: &[WordSource]) {
    let end = b.advice(1);
    b.left.push(port(CELL, &[key, &[C(0)], value]));
    b.right.push(port(CELL, &[key, &end, value]));
}
fn root() -> Definition {
    let mut b = Builder::new(4, 0);
    let w = wires(0, 4); // child,D,y,number of tiles
    b.right.push(port(header::SHAPE, &[&w]));
    let ends = b.advice(6);
    b.left
        .push(port(CURSOR, &[&[w[0].clone(), C(0)], &vec![C(0); 8]]));
    b.right.push(port(
        CURSOR,
        &[&[w[0].clone(), w[3].clone()], &ends, &[C(1), C(1)]],
    ));
    for q in 0..3 {
        b.call(
            C(QUERY as u64),
            vec![w[0].clone(), C(q), w[1].clone(), w[2].clone()],
            0,
        );
        b.left.push(port(
            RESULT,
            &[
                &[w[0].clone(), C(q)],
                &ends[2 * q as usize..2 * q as usize + 2],
            ],
        ));
    }
    b.finish(None, vec![])
}
fn query(l: Layout) -> Definition {
    let mut b = Builder::new(4, 0);
    let w = wires(0, 4);
    let d = table(&mut b, &w[2], 5);
    let src = b.base(map(&d, |i| (i + 6) as u64));
    let lens = [C(l.x as u64), w[3].clone(), C(l.z as u64), src.clone()];
    let mut axes: Vec<Vec<WordSource>> = vec![];
    for (axis, max) in lengths(l).into_iter().enumerate() {
        let point = b.advice(2 * max);
        b.right
            .push(port(POINT, &[&w[..2], &[C(axis as u64)], &point]));
        let len = table(&mut b, &lens[axis], 6);
        for (i, v) in fields(&point).into_iter().enumerate() {
            let invalid = b.mul(sum(&len[..=i]), v);
            b.zero(invalid);
        }
        for (j, data) in point.chunks(2 * W).enumerate() {
            let n = b.base(map(&len, |i| i.saturating_sub(j * W).min(W) as u64));
            let mut coords = data.to_vec();
            coords.resize(2 * W, C(0));
            b.call(
                C(CHUNK as u64),
                [
                    w[..2].to_vec(),
                    vec![C(axis as u64), C(j as u64), n],
                    coords,
                ]
                .concat(),
                0,
            );
        }
        axes.push(point);
    }
    let src = &axes[3];
    for shift in [0, 6] {
        b.call(
            C(MATCH_Y as u64),
            [w[..2].to_vec(), vec![C(shift as u64)], axes[1].clone(),
                src[2 * shift..2 * (Y + shift)].to_vec()].concat(),
            0,
        );
    }
    let basis = b.product(fields(&src[..12]).into_iter().enumerate().map(|(i, r)| {
        r.scale(E::new(crate::verifier::basis_power(i) ^ 1, 0)).plus_one()
    }));
    let basis = b.field(basis);
    register(&mut b, &[w[..2].to_vec(), vec![C(6), C(0), C(0)]].concat(), &basis);
    let y = table(&mut b, &w[3], 5);
    let s = table(&mut b, &lens[3], 6);
    // Row j uses s[j..]. Native destinations start six axes later, so
    // the shared table also covers rows through min(y + 6, source_width).
    let mut end = Expr::default();
    for j in 0..=Y + 6 {
        let live = b.mul(sum(&y[j.saturating_sub(6)..]), sum(&s[j..]));
        end = end.add(&live.scale(E::new((j ^ (j + 1)) as u64, 0)));
    }
    let end = b.base(end);
    let after = b.advice(2 * SOURCE);
    b.left.push(port(MATCH, &[&w[..2], &[C(0)], &axes[0], src]));
    b.right
        .push(port(MATCH, &[&w[..2], &[end], &axes[0], &after]));
    b.finish(Some(QUERY), vec![])
}
fn chunk() -> Definition {
    // child, kind, axis, chunk, actual width, then low-first coordinates
    let mut b = Builder::new(5 + 2 * W, 0);
    let w = wires(0, 5 + 2 * W);
    let eq = table(&mut b, &w[4], 4);
    b.zero(sum(&eq[W + 1..]));
    let p = fields(&w[5..]);
    let reads = b.advice(W);
    b.left
        .push(port(TREE, &[&w[..4], &[C(1), C(1), C(1), C(0)]]));
    for j in 0..W {
        let base = 1 << j;
        let coord = (j + 1..=W).fold(Expr::default(), |a, n| {
            a.add(&b.mul(eq[n].clone(), p[n - 1 - j].clone()))
        });
        let coord = b.field(coord);
        // A zero-length history at inactive heights makes it impossible to
        // split past this chunk's actual width.
        let inactive = b.mul(sum(&eq[..=j]), Expr::word(&reads[j]));
        b.zero(inactive);
        let key = [w[..4].to_vec(), vec![C(base)]].concat();
        b.left.push(port(COORD, &[&key, &[C(0)], &coord]));
        b.right.push(port(COORD, &[&key, &reads[j..j + 1], &coord]));
    }
    b.finish(Some(CHUNK), vec![])
}
fn matches(width: usize, axis: usize) -> Definition {
    let n = 3 + 2 * (width + if axis == 5 { SOURCE } else { width });
    let mut b = Builder::new(n, 0);
    let w = wires(0, n);
    let (p, s) = w[3..].split_at(2 * width);
    if axis == 5 {
        let next = b.increment(&w[2]);
        b.right.push(port(MATCH, &[&w]));
        b.left
            .push(port(MATCH, &[&w[..2], &[next], p, &s[2..], &[C(0), C(0)]]));
    }
    let mut v = Expr::lit(ONE);
    for i in 0..=width {
        let key = [
            w[..2].to_vec(),
            vec![C(axis as u64), w[2].clone(), C(i as u64)],
        ]
        .concat();
        let limbs = b.field(v.clone());
        register(&mut b, &key, &limbs);
        if i < width {
            v = b.mul(
                v,
                ext(&p[2 * i..2 * i + 2])
                    .plus_one()
                    .add(&ext(&s[2 * i..2 * i + 2])),
            );
        }
    }
    b.finish((axis == 4).then_some(MATCH_Y), vec![])
}
pub(super) struct Tiles {
    #[cfg(feature = "prover")]
    kernels: Vec<Kernel>,
    #[cfg(feature = "prover")]
    bit_ends: Vec<u64>,
    #[cfg(feature = "prover")]
    l: Layout,
}
impl Tiles {
    pub fn build(p: &mut Assembly, l: Layout, meta: &[crate::verifier::Component]) -> Self {
        assert_eq!(p.len(), ROOT);

        let cs = [
            root(),
            query(l),
            chunk(),
            tree::node(Some(0)),
            tree::node(Some(1)),
            tree::node(Some(2)),
            tree::node(Some(3)),
            tree::node(None),
            matches(Y, 4),
            matches(l.x, 5),
            tile::definition(l, tile::Kind::Word),
            tile::definition(l, tile::Kind::Bit),
            tile::definition(l, tile::Kind::Keccak),
        ];
        let kernels: Vec<_> = cs.into_iter().map(|d| p.add(d)).collect();
        #[cfg(not(feature = "prover"))]
        let _ = (kernels, meta);
        Self {
            #[cfg(feature = "prover")]
            kernels,
            #[cfg(feature = "prover")]
            bit_ends: meta.iter().map(|c| c.bit_end(l.x)).collect(),
            #[cfg(feature = "prover")]
            l,
        }
    }
}

#[cfg(feature = "prover")]
impl Tiles {
    pub fn frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        ordinal: usize,
        node: &super::NodeProof,
        trace: &crate::verifier::trace::ChildTrace,
    ) -> crate::Result<()> {
        use crate::{Error, Result, transcript::ZERO};
        fn words(xs: &[E]) -> Vec<u64> {
            xs.iter().flat_map(|v| [v.c0, v.c1]).collect()
        }
        let h = &node.header;
        let id = ordinal as u64;
        let y = usize::from(h.instance_bits);
        let d = usize::from(h.word_bits);
        let mut axes = (0..3)
            .map(|_| [self.l.x, y, self.l.z, d + 6].map(|n| vec![ZERO; n]))
            .collect::<Vec<_>>();
        let mut wanted = [ZERO; 3];
        for q in &trace.tiling {
            axes[q.kind].clone_from(&q.axes);
            wanted[q.kind] = q.value;
        }
        let mut cells = lookup::Tables::new(self.l, &axes);
        let mut sums = vec![0; 8];
        for (i, t) in h.tiles.iter().enumerate() {
            let c = t.component as usize;
            let n = node.statement.counts[c];
            let view = if t.local.offset < self.bit_ends[c] {
                crate::verifier::View::Bit
            } else {
                crate::verifier::View::Word
            };
            let kind = if c == super::partition::PERM {
                tile::Kind::Keccak
            } else if view == crate::verifier::View::Bit {
                tile::Kind::Bit
            } else {
                tile::Kind::Word
            };
            let packed = address::pack(self.l, h, t, n, view);
            let advice = tile::witness(
                self.l,
                kind,
                &packed,
                t.instance_bits,
                t.local.free_bits,
                &mut cells,
            )?;
            let args = [
                &[
                    id,
                    i as u64,
                    u64::from(t.instance_bits),
                    u64::from(t.local.free_bits),
                ][..],
                &packed,
                &sums,
            ]
            .concat();
            let (f, next) =
                self.kernels[kind.id() - ROOT].run(&args, &advice, |_, _| unreachable!())?;
            f.emit(kind.id(), out);
            sums = next;
        }
        if sums[..6] != words(&wanted) || sums[6..] != [1, 1] {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive tiling result"));
        }
        let solve_match = |q: usize,
                           a: usize,
                           j: usize,
                           l: usize,
                           args: &[u64],
                           out: &mut [Vec<Vec<u64>>]|
         -> Result<()> {
            let load = (0..=l)
                .map(|i| cells.matched_reads([q, a, j, i]))
                .collect::<Vec<_>>();
            let k = if a == 4 { MATCH_Y } else { MATCH_X };
            let (f, _) = self.kernels[k - ROOT].run(args, &load, |_, _| unreachable!())?;
            f.emit(k, out);
            Ok(())
        };
        let rootargs = [id, d as u64, y as u64, h.tiles.len() as u64];
        let (f, _) = self.kernels[0].run(&rootargs, &sums[..6], |which, w| {
            if which != QUERY {
                return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "tiling query component"));
            }
            let q = w[1] as usize;
            let points = &axes[q];
            let mut padded = points.clone();
            for (p, n) in padded.iter_mut().zip(lengths(self.l)) {
                p.resize(n, ZERO);
            }
            let mut data = padded.iter().flat_map(|v| words(v)).collect::<Vec<_>>();
            let end = (y + 6).min(points[3].len()) + 1;
            let suffix = |j: usize| {
                let mut tail = padded[3][j..].to_vec();
                tail.resize(SOURCE, ZERO);
                words(&tail)
            };
            data.push(cells.matched_reads([q, 6, 0, 0]));
            data.extend(suffix(end));
            let (f, _) = self.kernels[QUERY - ROOT].run(w, &data, |target, args| {
                if target == MATCH_Y {
                    solve_match(q, 4, args[2] as usize, Y, args, out)?;
                    return Ok(vec![]);
                }
                if target != CHUNK {
                    return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "tiling dispatcher component"));
                }
                cells.chunk_frames(args, &self.kernels, out)?;
                Ok(vec![])
            })?;
            f.emit(QUERY, out);
            for j in 0..end {
                let args = [vec![id, q as u64, j as u64], words(&padded[0]), suffix(j)].concat();
                solve_match(q, 5, j, self.l.x, &args, out)?;
            }
            Ok(vec![])
        })?;
        f.emit(ROOT, out);
        Ok(())
    }
}
