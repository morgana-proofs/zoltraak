use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use lean_xmss::{LeanXmssSignature, internals::{sig_chain_values, sig_path, sig_randomizer}};
use super::{Claim, XmssProgram, layout as c, sharing::{self, XmssLayout}};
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

pub struct Signature<'a> {
    addr: usize,
    claim: &'a Claim,
    signature: &'a LeanXmssSignature,
    sponge: [u64; 25],
    // The WOTS chain lengths interleave short and full calls differently for
    // each signature. Record the caller at dispatch, never infer it from data.
    full_calls: Option<Vec<Vec<u64>>>,
    frames: Vec<Vec<Vec<u64>>>,
}
impl Signature<'_> {
    fn generated(mut self, run: SignatureKernel) -> Result<Vec<Vec<Vec<u64>>>> {
        let address = self.addr as u64;
        run(&mut self, [address])?;
        if let Some(full) = self.full_calls {
            self.frames[sharing::PERM].extend(full);
        }
        Ok(self.frames)
    }
}

impl NativeHost for Signature<'_> {
    type Error = Error;

    fn advice(&mut self, _: u32, site: &'static str, w: &[u64], out: &mut [u64]) -> Result<()> {
        match (site, w) {
            ("public row", &[addr]) if addr == self.addr as u64 => {
                out.copy_from_slice(&self.claim.words())
            }
            ("leaf index", []) => out[0] = u64::from(self.signature.leaf_index()),
            ("randomizer", &[_]) => {
                out.copy_from_slice(&digest(sig_randomizer(self.signature)))
            }
            ("sibling", &[ctx]) => {
                out.copy_from_slice(&digest(&sig_path(self.signature)[(ctx >> 33) as usize]));
            }
            ("chain values", &[_, block]) => {
                let start = c::CHAIN_STARTS[block as usize];
                let n = c::SINGLE_COUNTS[block as usize];
                out.fill(0);
                for (out, src) in out
                    .as_chunks_mut::<2>()
                    .0
                    .iter_mut()
                    .zip(&sig_chain_values(self.signature)[start..start + n])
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
    fn external(&mut self, _: u32, _: u32, _: &[u64], _: &mut [u64]) -> Result<()> {
        Err(Error::Statement("unknown XMSS witness call"))
    }

    fn push_native_frame(&mut self, owner: u32, component: u32, frame: Vec<u64>) {
        if component as usize == literal_id!(REGISTRY; components::keccak_f) && owner as usize == literal_id!(REGISTRY; components::sponge_full) {
            self.sponge.copy_from_slice(&frame[..25]);
            if let Some(full) = &mut self.full_calls {
                full.push(frame);
                return;
            }
        }
        self.push_frame(component, frame);
    }

    fn push_frame(&mut self, component: u32, frame: Vec<u64>) {
        self.frames[component as usize].push(frame);
    }
}

impl Signature<'_> {
    fn interpreted(mut self, app: &XmssProgram) -> Result<Vec<Vec<Vec<u64>>>> {
        let mut result = app.program.run_with(
            literal_id!(REGISTRY; components::verify) as u32,
            &[self.addr as u64],
            |owner, req, size, _| match req {
                Request::Advice { site, context } => {
                    let mut out = vec![0; size];
                    self.advice(owner, site, context, &mut out)?;
                    Ok(Some(out))
                }
                Request::Call { target, arguments } if *target as usize == literal_id!(REGISTRY; components::keccak_f) => {
                    let done = app.program.run_native(*target, arguments)?
                        .ok_or(Error::Statement("missing XMSS Keccak witness"))?;
                    for (component, frame) in done.frames {
                        self.push_native_frame(owner, component, frame);
                    }
                    Ok(Some(done.outputs))
                }
                Request::Call { .. } => Ok(None),
            },
        )?;
        result.frames[literal_id!(REGISTRY; components::keccak_f)] = std::mem::take(&mut self.frames[literal_id!(REGISTRY; components::keccak_f)]);
        Ok(result.frames)
    }
}

// Each signature runs in its own worker. The calls emitted by a batch frame
// correspond to signature and successor jobs already scheduled by the coordinator.
pub struct BatchFrames<'a>(&'a mut [Vec<Vec<u64>>]);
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
        if out.is_empty() && [literal_id!(REGISTRY; components::batch_next), literal_id!(REGISTRY; components::batch_done), literal_id!(REGISTRY; components::verify)].contains(&(id as usize)) {
            Ok(())
        } else {
            Err(Error::Statement("XMSS batch call"))
        }
    }
    fn push_frame(&mut self, id: u32, frame: Vec<u64>) {
        self.0[id as usize].push(frame);
    }
}
pub type SignatureKernel = fn(&mut Signature<'_>, [u64; 1]) -> Result<[u64; 0]>;
pub type BatchKernel = fn(u32, &mut BatchFrames<'_>, &[u64]) -> Result<Vec<u64>>;

pub(super) struct Compiled {
    signature: SignatureKernel,
    batch: BatchKernel,
}

impl XmssProgram {
    /// Attach the generated witness entrypoints selected by the executable.
    pub fn with_witness(mut self, signature: SignatureKernel, batch: BatchKernel) -> Self {
        self.witness = Some(Compiled { signature, batch });
        self
    }

    fn compiled(&self) -> Result<&Compiled> {
        self.witness.as_ref().ok_or(Error::Statement("XMSS witness kernels are not attached"))
    }

    fn batch_step(&self, id: usize, args: &[u64], frames: &mut [Vec<Vec<u64>>]) -> Result<()> {
        (self.compiled()?.batch)(id as u32, &mut BatchFrames(frames), args)?;
        Ok(())
    }
    pub fn solve_frames(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        let run = self.compiled()?.signature;
        self.batch(claims, signatures, None, false, |job| job.generated(run))
    }
    /// Interpret each signature and use the attached batch kernel for dispatch.
    pub fn solve_frames_interpreted(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        self.batch(claims, signatures, None, false, |job| job.interpreted(self))
    }

    pub fn prepare_grouped(&self) -> Result<GroupedSignatures<'_>> {
        use crate::dsl::InputKind;

        let graph = self.program.kernel(literal_id!(REGISTRY; components::verify) as u32)?.witness_graph();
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
        signatures: &[LeanXmssSignature],
        addresses: Option<&[usize]>,
        group_calls: bool,
        run: impl Fn(Signature<'_>) -> Result<Vec<Vec<Vec<u64>>>> + Sync,
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        let n = claims.len();
        if n != signatures.len() || n > u32::MAX as usize {
            return Err(Error::Statement("XMSS batch shape"));
        }
        let empty = || vec![vec![]; self.program.source.components.len()];
        let mut frames = empty();
        self.batch_step(literal_id!(REGISTRY; components::entry), &[n as u64], &mut frames)?;
        self.batch_step(literal_id!(REGISTRY; components::batch_done), &[n as u64, 0], &mut frames)?;
        let batches = parallel::map_collect(n, |index| {
            let addr = addresses.map_or(index, |addresses| addresses[index]);
            let mut rows = run(Signature {
                addr,
                claim: &claims[addr],
                signature: &signatures[addr],
                sponge: [0; 25],
                full_calls: group_calls.then(Vec::new),
                frames: empty(),
            })?;
            self.batch_step(literal_id!(REGISTRY; components::batch_next), &[addr as u64, (n - addr) as u64], &mut rows)?;
            Ok(rows)
        });
        let mut batches = batches.into_iter().collect::<Result<Vec<_>>>()?;
        let mut full = Vec::new();
        if group_calls {
            for batch in &mut batches {
                sharing::collect_full(batch, &mut full)?;
            }
        }
        for (id, dest) in frames.iter_mut().enumerate() {
            dest.reserve(batches.iter().map(|e| e[id].len()).sum());
            for e in &mut batches {
                dest.append(&mut e[id]);
            }
        }
        frames[sharing::PERM].append(&mut full);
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
    /// Select the layout from the public batch size. Use solve_with_layout
    /// to request a particular proof-size versus proving-time trade-off.
    pub fn solve(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Header, Vec<u64>)> {
        self.solve_with_layout(claims, signatures, XmssLayout::for_batch(claims.len()))
    }

    /// Select the physical packing without changing the statement or verifier key.
    pub fn solve_with_layout(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
        layout: XmssLayout,
    ) -> Result<(Statement, Header, Vec<u64>)> {
        let run = self.compiled()?.signature;
        let group = layout != XmssLayout::Original;
        let (st, mut frames) = self.batch(claims, signatures, None, group, |job| job.generated(run))?;
        let program = self.verifier.program();
        let (h, w) = if layout == XmssLayout::Original {
            pack_frames(program, &frames, vec![])?
        } else {
            sharing::pack(program, &mut frames, layout, false)?
        };
        Ok((st, h, w))
    }
}

/// Scheduler-backed dispatcher for the existing whole-signature kernel.
pub struct GroupedSignatures<'a>(&'a XmssProgram);

impl GroupedSignatures<'_> {
    pub fn solve_frames(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        use crate::dsl::scheduler::Scheduler;

        let mut scheduler = Scheduler::default();
        let mut inputs = Vec::with_capacity(claims.len());
        for addr in 0..claims.len() {
            let input = scheduler.hint();
            scheduler
                .schedule(&[input.dependency()], vec![addr])
                .expect("signature input belongs to this scheduler");
            inputs.push(input);
        }
        for (addr, input) in inputs.iter().enumerate() {
            scheduler
                .publish(input, addr)
                .expect("each input is published once");
        }
        let addresses: Vec<_> = std::iter::from_fn(|| scheduler.pop_ready())
            .map(|job| *inputs[job].value().expect("ready signature input"))
            .collect();
        assert_eq!(addresses.len(), claims.len());
        let run = self.0.compiled()?.signature;
        self.0
            .batch(claims, signatures, Some(&addresses), false, |job| job.generated(run))
    }
}

impl XmssProgram {
    pub(in crate::programs) fn signature_frames(
        run: SignatureKernel,
        addr: usize,
        claim: &Claim,
        signature: &LeanXmssSignature,
        group_calls: bool,
    ) -> Result<Vec<Vec<Vec<u64>>>> {
        Signature {
            addr,
            claim,
            signature,
            sponge: [0; 25],
            full_calls: group_calls.then(Vec::new),
            frames: vec![vec![]; components::REGISTRY.len()],
        }
        .generated(run)
    }
}
