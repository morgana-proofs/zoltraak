//! Several queries at one WHIR level share its coefficients, point and folding
//! challenges. The walk advances once per authenticated row, including in a group.
use super::*;
use leanvm_verifier::{INITIAL_FOLDING_FACTOR, RESIDUAL_MAX_LOG, SUBSEQUENT_FOLDING_FACTOR};

pub(super) const GROUP: usize = 8;
const RECURSIVE_STACK: usize = 21;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Base,
    WideBase,
    Extension,
    WideExtension,
    Final,
}

impl Kind {
    pub(super) const ALL: [Self; 5] = [
        Self::Base,
        Self::WideBase,
        Self::Extension,
        Self::WideExtension,
        Self::Final,
    ];

    fn base(self) -> bool {
        matches!(self, Self::Base | Self::WideBase)
    }

    fn cap(self) -> usize {
        match self {
            Self::Base => RECURSIVE_STACK - INITIAL_FOLDING_FACTOR,
            Self::WideBase => D - INITIAL_FOLDING_FACTOR,
            Self::Extension => RECURSIVE_STACK - INITIAL_FOLDING_FACTOR - SUBSEQUENT_FOLDING_FACTOR,
            Self::WideExtension => D - INITIAL_FOLDING_FACTOR - SUBSEQUENT_FOLDING_FACTOR,
            Self::Final => RESIDUAL_MAX_LOG,
        }
    }

    #[cfg(feature = "prover")]
    fn select(ext: bool, last: bool, mu: usize) -> Self {
        if last {
            Self::Final
        } else if ext {
            if mu <= Self::Extension.cap() {
                Self::Extension
            } else {
                Self::WideExtension
            }
        } else if mu <= Self::Base.cap() {
            Self::Base
        } else {
            Self::WideBase
        }
    }
}

pub(super) fn worker(mode: Backend, kind: Kind, count: usize) -> Definition {
    let mut b = Builder::new(mode, CTX + 7, 7);
    let mut ctx = wires(0, CTX);
    let cap = kind.cap();
    let final_level = kind == Kind::Final;
    let folds = if kind.base() {
        INITIAL_FOLDING_FACTOR
    } else {
        SUBSEQUENT_FOLDING_FACTOR
    };
    // Carry the full walk tuple. Binding unused coordinates to literal zero on
    // both ends makes the short worker equivalent to the full-width calculation.
    ctx[5] = C(u64::from(final_level));
    ctx[6] = C(u64::from(!kind.base()));
    ctx[8 + 4 * folds..32].fill(C(0));
    if !final_level {
        ctx[32..96].fill(C(0));
    }
    ctx[96 + 2 * folds..108].fill(C(0));
    ctx[108 + 2 * cap..168].fill(C(0));
    let mut state = wires(CTX, 7);
    b.right.push(port(WALK, &[&ctx, &state]));
    let mu = table(&mut b, &ctx[3], 5);
    b.zero(sum(&mu[cap + 1..]));
    let point = fields(&ctx[108..108 + 2 * cap]);
    let high = fields(&ctx[96..96 + 2 * folds]);
    let low = fields(&ctx[32..96]);
    let basis_len = if final_level { low.len() } else { high.len() };
    let roots = leanvm_verifier::whir::subspace_roots(cap);
    for _ in 0..count {
        let row = b.advice(3);
        let key = [&ctx[..2], &state[..1], &row[..1]].concat();
        receive(&mut b, INDEX, &key);
        b.left.push(port(
            merkle::QUERY,
            &[&ctx[6..7], &key, &ctx[7..8 + 4 * folds]],
        ));
        b.right.push(port(merkle::VALUE, &[&key, &row[1..]]));

        let mut x = Expr::word(&row[0]);
        let mut what = Vec::with_capacity(cap + 1);
        for (i, root) in roots.iter().enumerate() {
            what.push(x.clone().scale(E::new(root.inv().0, 0)));
            if i < cap {
                x = b.mul(x.clone(), x.clone()).add(&x.scale(E::new(root.0, 0)));
            }
        }
        let at = b.dot(&mu[..=cap], &what);
        let mut basis = Vec::with_capacity(basis_len);
        basis.push(Expr::lit(ONE));
        for wi in &what {
            let n = basis.len();
            if n == basis_len {
                break;
            }
            for i in 0..n.min(basis_len - n) {
                let v = b.mul(basis[i].clone(), wi.clone());
                basis.push(v);
            }
        }
        let high_value = b.dot(&high, &basis[..folds]);
        let corrected = b.mul(at, high_value).add(&Expr::pair(&row[1..]));
        if final_level {
            let low_value = b.dot(&low, &basis);
            b.zero(corrected.clone().add(&low_value));
        }
        let mut weight = Expr::lit(ONE);
        for (r, x) in point.iter().zip(&what) {
            let factor = b.mul(r.clone(), x.clone().plus_one()).plus_one();
            weight = b.mul(weight, factor);
        }
        let power = Expr::pair(&state[1..3]);
        let v = b
            .mul(power.clone(), corrected)
            .add(&Expr::pair(&state[3..5]));
        let wt = b.mul(power.clone(), weight).add(&Expr::pair(&state[5..]));
        let power = b.mul(power, Expr::pair(&ctx[168..]));
        state = [
            vec![b.increment(&state[0])],
            packed(&mut b, &[power, v, wt]),
        ]
        .concat();
    }
    b.left.push(port(WALK, &[&ctx, &state]));
    b.finish(None, state)
}

#[cfg(feature = "prover")]
impl Opening {
    pub(super) fn batch(
        &self,
        out: &mut [Vec<Vec<u64>>],
        paths: &[leanvm_verifier::MerklePath],
        level: &crate::verifier::whir_trace::Level,
        ctx: &[u64],
    ) -> crate::Result<Vec<u64>> {
        let ext = ctx[6] != 0;
        let kind = Kind::select(ext, ctx[5] != 0, ctx[3] as usize);
        let mut rows = Vec::with_capacity(level.queries.len());
        for (&index, path) in level.queries.iter().zip(paths) {
            let mut values: Vec<E> = if ext {
                path.leaf
                    .chunks_exact(2)
                    .map(|v| E::new(v[0].0, v[1].0))
                    .collect()
            } else {
                path.leaf.iter().rev().map(|v| E::new(v.0, 0)).collect()
            };
            for &[alpha, beta] in &level.rounds {
                let scale = alpha + beta * E::new(index, 0);
                let half = values.len() / 2;
                for i in 0..half {
                    values[i] = values[2 * i + 1] + scale * values[2 * i];
                }
                values.truncate(half);
            }
            rows.push([index, values[0].c0, values[0].c1]);
        }
        let mut state = vec![0, 1, 0, 0, 0, 0, 0];
        let mut emit = |rows: &[[u64; 3]]| -> crate::Result<()> {
            let id = FIRST_QUERY + 2 * kind as usize + usize::from(rows.len() == GROUP);
            let (frame, next) = self.plans[id - ROOT].run(
                &[ctx, &state].concat(),
                rows.as_flattened(),
                |_, _| unreachable!(),
            )?;
            frame.emit(id, out);
            state = next;
            Ok(())
        };
        let (groups, tail) = rows.as_chunks::<GROUP>();
        for group in groups {
            emit(group)?;
        }
        for row in tail {
            emit(std::slice::from_ref(row))?;
        }
        let (frame, result) =
            self.plans[BATCH - ROOT].run(ctx, &state[1..], |_, _| unreachable!())?;
        frame.emit(BATCH, out);
        Ok(result)
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::{K, dsl::Stage, transcript::ZERO};

    #[test]
    fn query_groups_cover_the_pinned_ladder_and_match_native_weights() {
        for stack in MIN..=D {
            let config = leanvm_verifier::derive_config(
                stack,
                crate::programs::aggregate::CHILD_LOG_INV_RATE,
            )
            .unwrap();
            let mut mu = stack;
            for (i, &folds) in config.folds.iter().enumerate() {
                mu -= folds;
                let last = i + 1 == config.folds.len();
                let kind = Kind::select(i != 0, last, mu);
                assert_eq!(kind.base(), i == 0);
                assert!(mu <= kind.cap());
                assert!(i < 8 && mu + config.log_inv_rates[i] <= 29);
            }
        }
        for kind in Kind::ALL {
            let mu = kind.cap();
            let space = leanvm_verifier::whir::Subspace::new(mu);
            let mut ctx = vec![0; CTX];
            ctx[3] = mu as u64;
            ctx[4] = GROUP as u64;
            ctx[5] = u64::from(kind == Kind::Final);
            ctx[6] = u64::from(!kind.base());
            let scalar = |j: usize| E::new(j as u64 + 7, j as u64 + 3);
            let put = |words: &mut [u64], e: E| words[..2].copy_from_slice(&[e.c0, e.c1]);
            put(&mut ctx[96..], scalar(0));
            put(&mut ctx[102..], scalar(3));
            put(&mut ctx[108 + 2 * (mu - 1)..], scalar(4));
            put(&mut ctx[168..], scalar(5));
            let (mut power, mut value, mut weight) = (ONE, ZERO, ZERO);
            let mut rows = Vec::new();
            for i in 0..GROUP {
                let index = (1 << mu) | i as u64;
                let w = space.at(K(index));
                let correction = (scalar(0) + scalar(3) * w[0] * w[1]) * w[mu];
                let lane = if kind == Kind::Final {
                    correction
                } else {
                    scalar(i)
                };
                rows.push([index, lane.c0, lane.c1]);
                value += power * (lane + correction);
                weight += power * (ONE + scalar(4) * (K(1) + w[mu - 1]));
                power *= scalar(5);
            }
            for count in [1, GROUP] {
                let Definition::Word { body, .. } = worker(Backend::Dsl, kind, count) else {
                    unreachable!()
                };
                let plan = body.compile(0, &[]).unwrap();
                let mut state = vec![0, 1, 0, 0, 0, 0, 0];
                for group in rows.chunks_exact(count) {
                    let mut stage = plan
                        .kernel
                        .start(&[ctx.as_slice(), &state].concat())
                        .unwrap();
                    for row in group {
                        let Stage::Waiting(_, next) = stage else {
                            panic!("missing query row")
                        };
                        stage = next.resume(row).unwrap();
                    }
                    let Stage::Finished(done) = stage else {
                        panic!("extra query row")
                    };
                    state = done.outputs;
                }
                assert_eq!(
                    state,
                    [
                        GROUP as u64,
                        power.c0,
                        power.c1,
                        value.c0,
                        value.c1,
                        weight.c0,
                        weight.c1
                    ]
                );
            }
        }
    }
}
