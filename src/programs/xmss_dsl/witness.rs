use super::{Claim, Scheme, XmssProgram, layout as c};
#[cfg(any(test, feature = "bench"))]
use crate::dsl::Request;
use crate::{
    Error, Result, Statement,
    dsl::NativeHost,
    verifier::{Header, pack_frames},
};

fn digest(bytes: &[u8; 16]) -> [u64; 2] {
    [
        u64::from_le_bytes(bytes[..8].try_into().unwrap()),
        u64::from_le_bytes(bytes[8..].try_into().unwrap()),
    ]
}

struct Signature<'a, S: Scheme> {
    addr: usize,
    claim: &'a Claim,
    signature: &'a S::Signature,
    sponge: [u64; 25],
    frames: Vec<Vec<Vec<u64>>>,
}
impl<S: Scheme> Signature<'_, S> {
    fn generated(mut self) -> Result<Vec<Vec<Vec<u64>>>> {
        let address = self.addr as u64;
        if S::SINGLE_LAYER {
            zoltraak_witness::xmss_1_layer::witness_verify_signature(&mut self, [address])?;
        } else {
            zoltraak_witness::xmss_legacy::witness_verify_signature(&mut self, [address])?;
        }
        Ok(self.frames)
    }
}

impl<S: Scheme> NativeHost for Signature<'_, S> {
    type Error = Error;

    fn advice(&mut self, _: u32, site: &'static str, w: &[u64], out: &mut [u64]) -> Result<()> {
        match (site, w) {
            ("public row", &[addr]) if addr == self.addr as u64 => {
                out.copy_from_slice(&self.claim.words())
            }
            ("leaf index", []) => out[0] = u64::from(S::index(self.signature)),
            ("randomizer", &[ctx]) => {
                out.copy_from_slice(&digest(S::randomizer(self.signature, ctx)))
            }
            ("sibling", &[ctx]) => {
                out.copy_from_slice(&digest(&S::path(self.signature, ctx)[(ctx >> 33) as usize]));
            }
            ("chain values", &[ctx, block]) => {
                let start = c::CHAIN_STARTS[block as usize];
                let counts = if S::SINGLE_LAYER {
                    c::SINGLE_COUNTS
                } else {
                    c::CHAIN_COUNTS
                };
                let n = counts[block as usize];
                out.fill(0);
                for (out, src) in out
                    .as_chunks_mut::<2>()
                    .0
                    .iter_mut()
                    .zip(&S::values(self.signature, ctx)[start..start + n])
                {
                    *out = digest(src);
                }
            }
            ("checksum bytes", &[digits, initial]) => {
                let mut sum = initial;
                let mut bytes = [0; 8];
                for (j, prefix) in bytes.iter_mut().enumerate() {
                    sum += (digits >> (2 * j)) & 3;
                    *prefix = sum as u8;
                }
                out.copy_from_slice(&[u64::from_le_bytes(bytes), sum + ((digits >> 16) & 3)]);
            }
            ("shift digest", &[lo, hi, shift]) => {
                let next = ((u128::from(hi) << 64) | u128::from(lo)) >> shift;
                out.copy_from_slice(&[next as u64, (next >> 64) as u64]);
            }
            ("sponge state", &[token]) => {
                if token & 15 == 0 {
                    out.fill(0);
                } else {
                    out.copy_from_slice(&self.sponge);
                }
            }
            _ => return Err(Error::Statement("XMSS DSL advice request")),
        }
        Ok(())
    }
    fn external(&mut self, owner: u32, target: u32, args: &[u64], out: &mut [u64]) -> Result<()> {
        if target as usize != c::PERMUTATION || out.len() != 25 {
            return Err(Error::Statement("unknown XMSS witness call"));
        }
        let mut state: [u64; 25] = args
            .try_into()
            .map_err(|_| Error::Statement("XMSS Keccak input"))?;
        tracing::info_span!("Keccak evaluation").in_scope(|| keccak256::keccak_f(&mut state));
        if owner as usize == c::FULL {
            self.sponge = state;
        }
        self.frames[c::PERMUTATION].push([state.as_slice(), args].concat());
        out.copy_from_slice(&state);
        Ok(())
    }
    fn push_frame(&mut self, component: u32, frame: Vec<u64>) {
        self.frames[component as usize].push(frame);
    }
}

impl<S: Scheme> Signature<'_, S> {
    #[cfg(any(test, feature = "bench"))]
    fn interpreted(mut self, app: &XmssProgram<S>) -> Result<Vec<Vec<Vec<u64>>>> {
        let mut result = app.program.run_with(
            c::VERIFY as u32,
            &[self.addr as u64],
            |owner, req, size, _| match req {
                Request::Advice { site, context } => {
                    let mut out = vec![0; size];
                    self.advice(owner, site, context, &mut out)?;
                    Ok(Some(out))
                }
                Request::Call { target, arguments } if *target as usize == c::PERMUTATION => {
                    let mut out = vec![0; size];
                    self.external(owner, *target, arguments, &mut out)?;
                    Ok(Some(out))
                }
                Request::Call { .. } => Ok(None),
            },
        )?;
        result.frames[c::PERMUTATION] = std::mem::take(&mut self.frames[c::PERMUTATION]);
        Ok(result.frames)
    }
}

// Each signature runs in its own worker. The calls emitted by a batch frame
// correspond to signature and successor jobs already scheduled by the coordinator.
struct BatchFrames<'a>(&'a mut [Vec<Vec<u64>>]);
impl NativeHost for BatchFrames<'_> {
    type Error = Error;
    fn advice(&mut self, _: u32, site: &'static str, args: &[u64], out: &mut [u64]) -> Result<()> {
        out[0] = match (site, args) {
            ("batch end", &[count]) => u64::from(count == 0),
            ("remaining", &[count]) if count != 0 => count - 1,
            _ => return Err(Error::Statement("XMSS batch advice")),
        };
        Ok(())
    }
    fn external(&mut self, _: u32, id: u32, _: &[u64], out: &mut [u64]) -> Result<()> {
        if out.is_empty() && matches!(id as usize, c::BATCH | c::BATCH_DONE | c::VERIFY) {
            Ok(())
        } else {
            Err(Error::Statement("XMSS batch call"))
        }
    }
    fn push_frame(&mut self, id: u32, frame: Vec<u64>) {
        self.0[id as usize].push(frame);
    }
}
impl<S: Scheme> XmssProgram<S> {
    fn batch_step(&self, id: usize, args: &[u64], frames: &mut [Vec<Vec<u64>>]) -> Result<()> {
        zoltraak_witness::xmss_batch::run(id as u32, &mut BatchFrames(frames), args)?;
        Ok(())
    }
    pub fn solve_frames(
        &self,
        claims: &[Claim],
        signatures: &[S::Signature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        self.batch(claims, signatures, None, |job| job.generated())
    }
    /// Benchmark the very same linked kernels through the stage interpreter.
    #[cfg(any(test, feature = "bench"))]
    pub fn solve_frames_interpreted(
        &self,
        claims: &[Claim],
        signatures: &[S::Signature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        self.batch(claims, signatures, None, |job| job.interpreted(self))
    }

    #[cfg(feature = "bench")]
    pub fn prepare_grouped(&self) -> Result<GroupedSignatures<'_, S>> {
        use crate::dsl::InputKind;

        let graph = self.program.kernel(c::VERIFY as u32)?.witness_graph();
        let mut groups = graph.groups.iter().filter(|group| group.completes_frame());
        let argument = graph
            .inputs
            .iter()
            .find(|input| input.kind == InputKind::Arguments);
        if !matches!((groups.next(), argument), (Some(group), Some(input))
            if group.preimage == [input.id] && input.words == 1)
            || groups.next().is_some()
        {
            return Err(Error::Description(
                "unexpected XMSS signature preimage".into(),
            ));
        }
        Ok(GroupedSignatures(self))
    }

    fn batch(
        &self,
        claims: &[Claim],
        signatures: &[S::Signature],
        addresses: Option<&[usize]>,
        run: impl Fn(Signature<'_, S>) -> Result<Vec<Vec<Vec<u64>>>> + Sync,
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        let n = claims.len();
        if n != signatures.len() || n > u32::MAX as usize {
            return Err(Error::Statement("XMSS batch shape"));
        }
        let empty = || vec![vec![]; self.program.source.components.len()];
        let mut frames = empty();
        self.batch_step(c::ROOT, &[n as u64], &mut frames)?;
        self.batch_step(c::BATCH_DONE, &[n as u64, 0], &mut frames)?;
        let batches = parallel::map_collect(n, |index| {
            let addr = addresses.map_or(index, |addresses| addresses[index]);
            let mut rows = run(Signature::<S> {
                addr,
                claim: &claims[addr],
                signature: &signatures[addr],
                sponge: [0; 25],
                frames: empty(),
            })?;
            self.batch_step(c::BATCH, &[addr as u64, (n - addr) as u64], &mut rows)?;
            Ok(rows)
        });
        let mut batches = batches.into_iter().collect::<Result<Vec<_>>>()?;
        for (id, dest) in frames.iter_mut().enumerate() {
            dest.reserve(batches.iter().map(|e| e[id].len()).sum());
            for e in &mut batches {
                dest.append(&mut e[id]);
            }
        }
        let counts = frames
            .iter()
            .map(|f| u32::try_from(f.len()).map_err(|_| Error::Statement("XMSS component count")))
            .collect::<Result<_>>()?;
        Ok((
            Statement {
                counts,
                public_input: vec![n as u64],
                read_once: claims.iter().map(Claim::words).collect(),
                initial_ram: vec![],
                final_ram: vec![],
                log_inv_rate: 1,
            },
            frames,
        ))
    }
    pub fn solve(
        &self,
        claims: &[Claim],
        signatures: &[S::Signature],
    ) -> Result<(Statement, Header, Vec<u64>)> {
        let (st, frames) = self.solve_frames(claims, signatures)?;
        let (h, w) = pack_frames(self.verifier.program(), &frames, vec![])?;
        Ok((st, h, w))
    }
}

/// Bench-only dispatcher for the existing whole-signature kernel.
#[cfg(feature = "bench")]
pub struct GroupedSignatures<'a, S: Scheme>(&'a XmssProgram<S>);

#[cfg(feature = "bench")]
impl<S: Scheme> GroupedSignatures<'_, S> {
    pub fn solve_frames(
        &self,
        claims: &[Claim],
        signatures: &[S::Signature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        use crate::dsl2::scheduler::Scheduler;

        let mut scheduler = Scheduler::default();
        let mut inputs = Vec::with_capacity(claims.len());
        for addr in 0..claims.len() {
            let input = scheduler.hint();
            scheduler
                .schedule(&[input.dependency()], vec![addr])
                .expect("signature input belongs to this scheduler");
            inputs.push(input);
        }
        for (addr, input) in inputs.iter_mut().enumerate() {
            scheduler
                .publish(input, addr)
                .expect("each input is published once");
        }
        let addresses: Vec<_> = std::iter::from_fn(|| scheduler.pop_ready())
            .map(|job| *inputs[job].value().expect("ready signature input"))
            .collect();
        assert_eq!(addresses.len(), claims.len());
        self.0
            .batch(claims, signatures, Some(&addresses), |job| job.generated())
    }
}

impl<S: Scheme> XmssProgram<S> {
    pub(in crate::programs) fn signature_frames(
        addr: usize,
        claim: &Claim,
        signature: &S::Signature,
    ) -> Result<Vec<Vec<Vec<u64>>>> {
        Signature::<S> {
            addr,
            claim,
            signature,
            sponge: [0; 25],
            frames: vec![vec![]; super::COMPONENT_NAMES.len()],
        }
        .generated()
    }
}
