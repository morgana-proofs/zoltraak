//! Mutable instance witnesses and component-owned packed layer provers.

use super::gkr::witness::{CompactCircuit, CompiledCircuit, PackedCircuit, PackedInputs};
use super::gkr::{NativeQuadraticLayer, QuadraticLayerProver, Scratch};
use crate::description::{Component, Layout, ProgramLayout, instance_blocks};
use crate::{Error, Program, Result, Statement};
use primitives::field::F64;
use std::{any::Any, cell::RefCell, rc::Rc, sync::Arc};

pub trait ComponentWitness: Any {
    fn words(&self) -> &[F64];
    fn word_view(&self) -> super::word_view::Words<'_> {
        super::word_view::Words::Dense(self.words())
    }
    #[cfg(feature = "flock")]
    fn committed_source(&self) -> Option<(&[F64], &[(usize, usize)], usize)> {
        None
    }
    #[cfg(feature = "flock")]
    fn check_operands(&self) -> Option<[&[u64]; 2]> {
        None
    }
    fn as_any_mut(&mut self) -> &mut dyn Any;
}

pub trait ComponentProver {
    /// Opt into shared built-in witness jobs and Keccak storage. Custom provers
    /// remain local unless they explicitly delegate to the built-in implementation.
    fn builtin(&mut self) -> Option<&mut GenericComponentProver> {
        None
    }
    /// Profiling classification, independent of the verifier and proof protocol.
    fn is_keccak(&self) -> bool {
        false
    }
    fn prepare(
        &mut self,
        instances: &mut [Box<dyn ComponentWitness>],
        component: &Component,
        layout: &Layout,
    );
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver>;
    fn inputs(&self) -> Arc<dyn PackedInputs>;
    fn invalidate(&mut self) {}
}

pub struct GenericComponentProver {
    plan: Arc<CompiledCircuit>,
    keccak: bool,
    circuit: Option<Circuit>,
    scratch: Option<Rc<RefCell<Scratch>>>,
}
enum Circuit {
    Compact(Arc<CompactCircuit>),
    Keccak(Arc<PackedCircuit>),
}
impl GenericComponentProver {
    pub fn new(plan: Arc<CompiledCircuit>) -> Self {
        let keccak = plan.is_keccak();
        Self {
            plan,
            keccak,
            circuit: None,
            scratch: None,
        }
    }
    fn install_compact(&mut self, circuit: Arc<CompactCircuit>) {
        self.scratch = (circuit.count != 0 && self.plan.has_stored_layers()).then(|| {
            Rc::new(RefCell::new(Scratch::new(
                circuit.max_pool_width(),
                circuit.written().div_ceil(16),
            )))
        });
        self.circuit = Some(Circuit::Compact(circuit));
    }
    fn install_shared(&mut self, circuit: Arc<PackedCircuit>) {
        self.scratch = Some(Rc::new(RefCell::new(Scratch::new(
            circuit.max_pool_width(),
            2 * circuit.written(),
        ))));
        self.circuit = Some(Circuit::Keccak(circuit));
    }
}
impl ComponentProver for GenericComponentProver {
    fn builtin(&mut self) -> Option<&mut GenericComponentProver> {
        Some(self)
    }
    fn is_keccak(&self) -> bool {
        self.keccak
    }
    fn prepare(
        &mut self,
        instances: &mut [Box<dyn ComponentWitness>],
        _component: &Component,
        _layout: &Layout,
    ) {
        if self.circuit.is_some() {
            return;
        }
        let inputs = instances.iter().map(|w| w.words()).collect::<Vec<_>>();
        let circuit = if self.keccak {
            let circuit = Arc::new(PackedCircuit::generate_keccak(self.plan.clone(), &inputs));
            self.scratch = (circuit.count != 0 && self.plan.has_stored_layers()).then(|| {
                Rc::new(RefCell::new(Scratch::new(
                    circuit.max_pool_width(),
                    2 * circuit.written(),
                )))
            });
            Circuit::Keccak(circuit)
        } else {
            let circuit = Arc::new(CompactCircuit::generate(self.plan.clone(), &inputs));
            self.scratch = (circuit.count != 0 && self.plan.has_stored_layers()).then(|| {
                Rc::new(RefCell::new(Scratch::new(
                    circuit.max_pool_width(),
                    circuit.written().div_ceil(16),
                )))
            });
            Circuit::Compact(circuit)
        };
        self.circuit = Some(circuit);
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        let (count, width) = match self.circuit.as_ref().unwrap() {
            Circuit::Compact(c) => (c.count, *c.widths.last().unwrap()),
            Circuit::Keccak(c) => (c.count, *c.widths.last().unwrap()),
        };
        if count == 0 || self.plan.is_zero_layer(index) {
            return Box::new(super::gkr::ZeroLayer(width));
        }
        let scratch = self.scratch.as_ref().unwrap().clone();
        match self.circuit.as_ref().unwrap() {
            Circuit::Compact(c) => Box::new(super::gkr::compact::CompactLayer::new(
                c.clone(),
                index,
                scratch,
            )),
            Circuit::Keccak(c) => Box::new(NativeQuadraticLayer::new(c.clone(), index, scratch)),
        }
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        match self.circuit.as_ref().unwrap() {
            Circuit::Compact(c) => c.clone(),
            Circuit::Keccak(c) => c.clone(),
        }
    }
    fn invalidate(&mut self) {
        self.circuit = None;
        self.scratch = None;
    }
}

pub struct DenseWitness {
    words: Vec<F64>,
    #[cfg(feature = "flock")]
    shared: Option<SharedFrame>,
    #[cfg(feature = "flock")]
    materialized: std::sync::OnceLock<Vec<F64>>,
    #[cfg(feature = "flock")]
    operands: Option<[Vec<u64>; 2]>,
}
#[cfg(feature = "flock")]
pub(crate) struct SharedFrame {
    pub data: Arc<Vec<F64>>,
    pub columns: Arc<[(usize, usize)]>,
    pub row: usize,
    pub dirty: Arc<std::sync::atomic::AtomicBool>,
}
#[cfg(feature = "flock")]
impl SharedFrame {
    fn view(&self) -> super::word_view::Words<'_> {
        super::word_view::Words::Indexed {
            data: &self.data,
            columns: &self.columns,
            row: self.row,
        }
    }
}
impl DenseWitness {
    pub fn new(words: Vec<u64>) -> Self {
        Self {
            words: words.into_iter().map(F64).collect(),
            #[cfg(feature = "flock")]
            shared: None,
            #[cfg(feature = "flock")]
            materialized: std::sync::OnceLock::new(),
            #[cfg(feature = "flock")]
            operands: None,
        }
    }
    pub fn completed(words: Vec<u64>, _aux: crate::compiler::WitnessAux) -> Self {
        Self {
            words: words.into_iter().map(F64).collect(),
            #[cfg(feature = "flock")]
            shared: None,
            #[cfg(feature = "flock")]
            materialized: std::sync::OnceLock::new(),
            #[cfg(feature = "flock")]
            operands: _aux.operands,
        }
    }

    pub fn words_mut(&mut self) -> &mut [F64] {
        #[cfg(feature = "flock")]
        {
            self.operands = None;
            if let Some(shared) = self.shared.take() {
                shared
                    .dirty
                    .store(true, std::sync::atomic::Ordering::Release);
                if self.words.is_empty() {
                    self.words = self.materialized.take().unwrap_or_else(|| {
                        let view = shared.view();
                        (0..view.len()).map(|i| view[i]).collect()
                    });
                }
            }
        }
        &mut self.words
    }
    #[cfg(feature = "flock")]
    pub(crate) fn from_shared(shared: SharedFrame, aux: crate::compiler::WitnessAux) -> Self {
        Self {
            words: Vec::new(),
            shared: Some(shared),
            materialized: std::sync::OnceLock::new(),
            operands: aux.operands,
        }
    }
    #[cfg(feature = "flock")]
    pub(crate) fn bind_shared(mut self, shared: SharedFrame) -> Self {
        self.shared = Some(shared);
        self
    }
}
impl ComponentWitness for DenseWitness {
    #[cfg(feature = "flock")]
    fn check_operands(&self) -> Option<[&[u64]; 2]> {
        self.operands
            .as_ref()
            .map(|ab| ab.each_ref().map(Vec::as_slice))
    }
    fn words(&self) -> &[F64] {
        #[cfg(feature = "flock")]
        if self.words.is_empty() {
            if let Some(shared) = &self.shared {
                return self.materialized.get_or_init(|| {
                    let view = shared.view();
                    (0..view.len()).map(|i| view[i]).collect()
                });
            }
        }
        &self.words
    }
    #[cfg(feature = "flock")]
    fn word_view(&self) -> super::word_view::Words<'_> {
        if self.words.is_empty() {
            if let Some(shared) = &self.shared {
                return shared.view();
            }
        }
        super::word_view::Words::Dense(&self.words)
    }
    #[cfg(feature = "flock")]
    fn committed_source(&self) -> Option<(&[F64], &[(usize, usize)], usize)> {
        self.shared
            .as_ref()
            .map(|s| (s.data.as_slice(), s.columns.as_ref(), s.row))
    }
    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Instance {
    pub component: usize,
    pub index: usize,
}

pub struct ComponentState {
    pub instances: Vec<Box<dyn ComponentWitness>>,
    pub prover: Box<dyn ComponentProver>,
    prepared: bool,
}
/// Compile immutable public maps once, then share them across independent executions.
#[derive(Clone)]
pub struct CompiledProgram {
    components: Arc<Vec<Arc<CompiledCircuit>>>,
    domain: crate::Digest,
    layout: Arc<ProgramLayout>,
    pcs_configs: Arc<
        std::sync::Mutex<std::collections::BTreeMap<(usize, usize), Arc<pcs::whir::ProverConfig>>>,
    >,
    #[cfg(feature = "flock")]
    flock: Arc<crate::flock::PreparedChecks>,
    #[cfg(feature = "flock")]
    port_words: Arc<super::port_words::Prepared>,
}
impl CompiledProgram {
    pub fn new(program: &Program, domain: crate::Digest) -> Self {
        let _span = tracing::info_span!("Compile Boolean maps").entered();
        if program
            .components
            .iter()
            .any(crate::programs::keccak::has_standard_prefix)
        {
            super::gkr::witness::shared_round_plan();
        }
        Self {
            domain,
            pcs_configs: Arc::new(std::sync::Mutex::new(std::collections::BTreeMap::new())),
            #[cfg(feature = "flock")]
            flock: Arc::new(crate::flock::PreparedChecks::new(program)),
            #[cfg(feature = "flock")]
            port_words: Arc::new(super::port_words::Prepared::new(program)),
            layout: Arc::new(ProgramLayout::new(program).expect("valid RCS program")),
            components: Arc::new(
                program
                    .components
                    .iter()
                    .map(|c| Arc::new(CompiledCircuit::new(c)))
                    .collect(),
            ),
        }
    }
    #[cfg(feature = "flock")]
    pub(crate) fn flock_checks(&self) -> &crate::flock::PreparedChecks {
        &self.flock
    }

    #[cfg(feature = "flock")]
    pub(super) fn port_words(&self) -> &super::port_words::Prepared {
        &self.port_words
    }

    /// Reuse the immutable security analysis across proofs of the same shape.
    pub(crate) fn pcs_config(&self, log: usize, rate: usize) -> Arc<pcs::whir::ProverConfig> {
        self.pcs_configs
            .lock()
            .expect("PCS configuration cache")
            .entry((log, rate))
            .or_insert_with(|| {
                Arc::new(pcs::whir::config_for_rate(log, rate).expect("validated PCS shape"))
            })
            .clone()
    }

    pub fn component(&self, index: usize) -> Arc<CompiledCircuit> {
        self.components[index].clone()
    }
    pub fn xor_count(&self) -> usize {
        self.components.iter().map(|c| c.xor_count()).sum()
    }
    pub fn domain(&self) -> crate::Digest {
        self.domain
    }
    pub fn layout(&self, statement: &Statement) -> Result<Layout> {
        self.layout.layout(statement)
    }
}
pub struct Execution {
    pub components: Vec<ComponentState>,
    pub final_times: Vec<u32>,
    pub(crate) compiled: CompiledProgram,
    pub(crate) shared: Option<super::gkr::shared::Core>,
    #[cfg(feature = "flock")]
    committed_stack: Option<CommittedStack>,
}

#[cfg(feature = "flock")]
pub(crate) struct CommittedStack {
    pub data: Arc<Vec<F64>>,
    pub columns: Vec<Arc<[(usize, usize)]>>,
    pub counts: Vec<u32>,
    pub dirty: Arc<std::sync::atomic::AtomicBool>,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct SharedKeccakStatistics {
    pub components: usize,
    pub instance_slots: usize,
    pub blocks: usize,
    pub state_cache_bytes: usize,
    pub input_cache_bytes: usize,
}
impl Execution {
    pub fn compiled(&self) -> &CompiledProgram {
        &self.compiled
    }
    pub fn new(program: &CompiledProgram) -> Self {
        Self {
            components: program
                .components
                .iter()
                .map(|plan| ComponentState {
                    instances: Vec::new(),
                    prover: Box::new(GenericComponentProver::new(plan.clone())),
                    prepared: false,
                })
                .collect(),
            final_times: Vec::new(),
            compiled: program.clone(),
            shared: None,
            #[cfg(feature = "flock")]
            committed_stack: None,
        }
    }
    #[cfg(feature = "flock")]
    pub(crate) fn install_committed_stack(&mut self, stack: CommittedStack) {
        self.committed_stack = Some(stack);
    }
    #[cfg(feature = "flock")]
    pub(crate) fn committed_stack(
        &self,
        counts: &[u32],
        padded_words: usize,
    ) -> Option<Arc<Vec<F64>>> {
        let stack = self.committed_stack.as_ref()?;
        if stack.counts != counts
            || stack.data.len() != padded_words
            || stack.dirty.load(std::sync::atomic::Ordering::Acquire)
        {
            return None;
        }
        for (c, state) in self.components.iter().enumerate() {
            for (i, witness) in state.instances.iter().enumerate() {
                let (data, columns, row) = witness.committed_source()?;
                if data.as_ptr() != stack.data.as_ptr()
                    || data.len() != stack.data.len()
                    || columns.as_ptr() != stack.columns[c].as_ptr()
                    || row != i
                {
                    return None;
                }
            }
        }
        Some(stack.data.clone())
    }
    pub fn spawn<W: ComponentWitness>(&mut self, component: usize, witness: W) -> Instance {
        let state = &mut self.components[component];
        state.prover.invalidate();
        state.prepared = false;
        let index = state.instances.len();
        state.instances.push(Box::new(witness));
        Instance { component, index }
    }
    /// Construct independent witnesses on the existing pool, preserving their index order.
    pub fn spawn_batch<W, F>(
        &mut self,
        component: usize,
        count: usize,
        make: F,
    ) -> std::ops::Range<usize>
    where
        W: ComponentWitness + Send,
        F: Fn(usize) -> W + Sync,
    {
        let witnesses = parallel::map_collect(count, |i| -> Box<dyn ComponentWitness + Send> {
            Box::new(make(i))
        });
        let state = &mut self.components[component];
        let start = state.instances.len();
        if count != 0 {
            state.prover.invalidate();
            state.prepared = false;
            state.instances.extend(
                witnesses
                    .into_iter()
                    .map(|w| -> Box<dyn ComponentWitness> { w }),
            );
        }
        start..state.instances.len()
    }
    pub fn witness_mut<W: ComponentWitness>(&mut self, instance: Instance) -> &mut W {
        let state = &mut self.components[instance.component];
        state.prover.invalidate();
        state.prepared = false;
        state.instances[instance.index]
            .as_any_mut()
            .downcast_mut()
            .unwrap()
    }
    pub fn set_prover(&mut self, component: usize, prover: impl ComponentProver + 'static) {
        self.components[component].prover = Box::new(prover);
        self.components[component].prepared = false;
    }
    pub fn prepare(&mut self, program: &Program, layout: &Layout) {
        let _span = tracing::info_span!("Boolean witness").entered();
        let pool = layout.gkr.shared_keccak.as_ref().filter(|pool| {
            pool.members
                .iter()
                .all(|m| self.components[m.component].prover.builtin().is_some())
        });
        if let Some(pool) = pool {
            if self.shared.is_none()
                || pool
                    .members
                    .iter()
                    .any(|m| !self.components[m.component].prepared)
            {
                let ids = pool.components().collect::<Vec<_>>();
                let plans = ids
                    .iter()
                    .map(|&c| self.components[c].prover.builtin().unwrap().plan.clone())
                    .collect::<Vec<_>>();
                let inputs = ids
                    .iter()
                    .zip(plans)
                    .map(|(&c, plan)| {
                        (
                            plan,
                            self.components[c]
                                .instances
                                .iter()
                                .map(|w| w.words())
                                .collect::<Vec<_>>(),
                        )
                    })
                    .collect::<Vec<_>>();
                let (source, views) =
                    tracing::info_span!("Keccak witness", component_id = pool.first())
                        .in_scope(|| super::gkr::witness::generate_shared(pool, &inputs));
                drop(inputs);
                let input_bytes = views.iter().map(|v| v.bytes()).sum();
                for (&c, view) in ids.iter().zip(views) {
                    let state = &mut self.components[c];
                    state.prover.builtin().unwrap().install_shared(view);
                    state.prepared = true;
                }
                self.shared = Some(super::gkr::shared::Core::new(
                    source,
                    input_bytes,
                    ids.len(),
                ));
            }
        } else {
            self.shared = None;
        }
        let ordinary = self
            .components
            .iter_mut()
            .enumerate()
            .filter_map(|(c, state)| {
                if state.prepared {
                    return None;
                }
                let builtin = state.prover.builtin()?;
                (!builtin.keccak).then(|| (c, builtin.plan.clone()))
            })
            .collect::<Vec<_>>();
        if !ordinary.is_empty() {
            let inputs = ordinary
                .iter()
                .map(|(c, plan)| {
                    (
                        plan.clone(),
                        self.components[*c]
                            .instances
                            .iter()
                            .map(|w| w.words())
                            .collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>();
            let circuits = tracing::info_span!("R1CS witness")
                .in_scope(|| CompactCircuit::generate_many(&inputs));
            drop(inputs);
            for ((c, _), circuit) in ordinary.into_iter().zip(circuits) {
                let state = &mut self.components[c];
                state
                    .prover
                    .builtin()
                    .unwrap()
                    .install_compact(Arc::new(circuit));
                state.prepared = true;
            }
        }
        for (component_id, (state, component)) in self
            .components
            .iter_mut()
            .zip(&program.components)
            .enumerate()
        {
            if !state.prepared {
                let _component = if state.prover.is_keccak() {
                    tracing::info_span!("Keccak witness", component_id)
                } else {
                    tracing::info_span!("Control witness", component_id)
                }
                .entered();
                state
                    .prover
                    .prepare(&mut state.instances, component, layout);
                state.prepared = true;
            }
        }
    }
    pub fn shared_keccak_statistics(&self) -> Option<SharedKeccakStatistics> {
        let shared = self.shared.as_ref()?;
        let components = shared.components;
        Some(SharedKeccakStatistics {
            components,
            instance_slots: shared.source.count,
            blocks: shared.source.written(),
            state_cache_bytes: shared.source.bytes(),
            input_cache_bytes: shared.input_bytes,
        })
    }
    pub(crate) fn flatten(&self, layout: &Layout) -> Vec<F64> {
        // Reserve the existing PCS tail as well, so its later zero-fill does
        // not reallocate and copy the complete live witness.
        let lane = 1usize << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
        let mut out = Vec::with_capacity(layout.words.next_multiple_of(lane));
        for component in &self.components {
            // Read each witness's word slice once; all heavy GKR representations
            // remain owned by the component. Emit directly into the committed order.
            let instances = component
                .instances
                .iter()
                .map(|w| w.words())
                .collect::<Vec<_>>();
            let Some(first) = instances.first() else {
                continue;
            };
            #[cfg(feature = "flock")]
            for block in instance_blocks(first.len()) {
                let width = block.count();
                let start = out.len();
                let len = instances.len() * width;
                parallel::chunks_mut(
                    &mut out.spare_capacity_mut()[..len],
                    32 * width,
                    |tile, dst| {
                        for (dst, row) in dst.chunks_exact_mut(width).zip(&instances[32 * tile..]) {
                            let source = &row[block.start..block.start + width];
                            #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                            if layout.words >= 1 << 20 && width >= 64 {
                                copy_streaming_words(source, dst);
                                continue;
                            }

                            // SAFETY: this task owns its complete destination, and
                            // the checked source slice has exactly the same length.
                            unsafe {
                                std::ptr::copy_nonoverlapping(
                                    source.as_ptr(),
                                    dst.as_mut_ptr().cast::<F64>(),
                                    width,
                                );
                            }
                        }
                        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
                        if layout.words >= 1 << 20 && width >= 64 {
                            // SAFETY: finish this worker's streaming writes
                            // before another stage reads the initialized block.
                            unsafe {
                                core::arch::x86_64::_mm_sfence();
                            }
                        }
                    },
                );
                // SAFETY: the disjoint joined tasks initialize the full block.
                unsafe {
                    out.set_len(start + len);
                }
            }
            #[cfg(not(feature = "flock"))]
            for block in instance_blocks(instances.len()) {
                let rows = &instances[block.start..block.start + block.count()];
                for word in 0..first.len() {
                    out.extend(rows.iter().map(|row| row[word]));
                }
            }
        }

        out
    }
    pub(crate) fn check_shape(&self, program: &Program, statement: &Statement) -> Result<()> {
        if self.components.len() != program.components.len() {
            return Err(Error::Statement("witness components"));
        }
        for ((state, component), &count) in self
            .components
            .iter()
            .zip(&program.components)
            .zip(&statement.counts)
        {
            if state.instances.len() != count as usize
                || state.instances.iter().any(|w| {
                    #[cfg(feature = "flock")]
                    let n = w.word_view().len();
                    #[cfg(not(feature = "flock"))]
                    let n = w.words().len();
                    n != component.witness_words as usize
                })
            {
                return Err(Error::Statement("witness shape"));
            }
        }
        Ok(())
    }
}

#[cfg(all(test, feature = "flock"))]
#[test]
fn packed_word_blocks_preserve_all_words_and_non_power_of_two_instance_counts() {
    use crate::compiler::ComponentBuilder;
    use crate::description::WordSource;
    let mut program = Program {
        version: crate::PROTOCOL_VERSION,
        entry: 0,
        components: [0, 2, 10, 670]
            .map(|w| ComponentBuilder::new(0, w).finish().component)
            .to_vec(),
    };
    for c in &mut program.components {
        c.left.clear();
        c.right.clear();
    }
    program.components[0].right = vec![vec![WordSource::Constant(0); 2]];
    let statement = Statement {
        counts: vec![1, 3, 17, 65],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let compiled = CompiledProgram::new(&program, crate::Digest([0; 32]));
    let mut execution = Execution::new(&compiled);
    for (c, component) in program.components.iter().enumerate() {
        execution.spawn_batch(c, statement.counts[c] as usize, |i| {
            DenseWitness::new(
                (0..component.witness_words as usize)
                    .map(|w| (1000003 * c + 1009 * i + 17 * w) as u64)
                    .collect(),
            )
        });
    }
    let layout = compiled.layout(&statement).unwrap();
    let actual = execution.flatten(&layout);
    let mut expected = Vec::new();
    for (c, component) in program.components.iter().enumerate() {
        let width = component.witness_words as usize;
        let mut start = 0;
        for bit in (0..usize::BITS as usize).rev() {
            let n = 1usize << bit;
            if width & n == 0 {
                continue;
            }
            for i in 0..statement.counts[c] as usize {
                for w in start..start + n {
                    expected.push(F64((1000003 * c + 1009 * i + 17 * w) as u64));
                }
            }
            start += n;
        }
    }
    assert_eq!(actual, expected);
    assert_eq!(actual.len(), layout.words);

    // Reuse the independently checked PCS order as immutable shared storage.
    // Exercise mapped reads, lazy contiguous reads and both invalidation paths.
    let padded = layout
        .words
        .next_multiple_of(1 << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR));
    let mut data = actual;
    data.resize(padded, F64::ZERO);
    let data = Arc::new(data);
    let dirty = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let columns = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            let mut columns = Vec::new();
            for block in instance_blocks(component.witness_words as usize) {
                for word in block.start..block.start + block.count() {
                    columns.push((
                        layout.offsets[c] + block.start * statement.counts[c] as usize + word
                            - block.start,
                        block.count(),
                    ));
                }
            }
            Arc::<[(usize, usize)]>::from(columns)
        })
        .collect::<Vec<_>>();
    for (c, state) in execution.components.iter_mut().enumerate() {
        for (row, w) in state.instances.iter_mut().enumerate() {
            *w = Box::new(DenseWitness::from_shared(
                SharedFrame {
                    data: data.clone(),
                    columns: columns[c].clone(),
                    row,
                    dirty: dirty.clone(),
                },
                crate::compiler::WitnessAux::default(),
            ));
            let view = w.word_view();
            let packed = view.flock();
            for word in 0..view.len() {
                let expected = (1000003 * c + 1009 * row + 17 * word) as u64;
                assert_eq!(view[word].0, expected);
                assert_eq!(packed[word], expected);
            }
            assert!(packed.get(view.len()).is_none());
        }
    }
    execution.install_committed_stack(CommittedStack {
        data: data.clone(),
        columns: columns.clone(),
        counts: statement.counts.clone(),
        dirty,
    });
    assert!(
        execution
            .committed_stack(&statement.counts, padded)
            .is_some()
    );
    assert_eq!(execution.flatten(&layout), expected);
    assert!(
        execution
            .committed_stack(&statement.counts, padded)
            .is_some(),
        "lazy reads preserve the fast path"
    );
    let old = std::mem::replace(
        &mut execution.components[1].instances[0],
        Box::new(DenseWitness::new(vec![
            0;
            program.components[1].witness_words
                as usize
        ])),
    );
    assert!(
        execution
            .committed_stack(&statement.counts, padded)
            .is_none(),
        "replacement must not reuse a stale commitment input"
    );
    execution.components[1].instances[0] = old;
    let mut changed_counts = statement.counts.clone();
    changed_counts[1] -= 1;
    assert!(execution.committed_stack(&changed_counts, padded).is_none());
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: 2,
            index: 3,
        })
        .words_mut()[1]
        .0 ^= 0x1234;
    assert!(
        execution
            .committed_stack(&statement.counts, padded)
            .is_none()
    );
    let at = columns[2][1].0 + 3 * columns[2][1].1;
    assert_eq!(
        data[at], expected[at],
        "published shared storage is immutable"
    );
    expected[at].0 ^= 0x1234;
    assert_eq!(execution.flatten(&layout), expected);
    assert!(data[layout.words..].iter().all(|v| *v == F64::ZERO));
}

#[cfg(all(feature = "flock", target_arch = "x86_64", target_feature = "avx512f"))]
fn copy_streaming_words(source: &[F64], dst: &mut [std::mem::MaybeUninit<F64>]) {
    use core::arch::x86_64::*;
    assert_eq!(source.len(), dst.len());
    let prefix = dst.as_ptr().align_offset(64).min(dst.len());
    for (dst, &v) in dst[..prefix].iter_mut().zip(source) {
        dst.write(v);
    }
    let n = (dst.len() - prefix) / 8 * 8;
    for i in (prefix..prefix + n).step_by(8) {
        // SAFETY: prefix aligns the destination and both full cache lines are
        // in bounds. The caller fences before publishing the initialized block.
        unsafe {
            _mm512_stream_si512(
                dst.as_mut_ptr().add(i).cast(),
                _mm512_loadu_si512(source.as_ptr().add(i).cast()),
            );
        }
    }
    for (dst, &v) in dst[prefix + n..].iter_mut().zip(&source[prefix + n..]) {
        dst.write(v);
    }
}

#[cfg(all(
    test,
    feature = "flock",
    target_arch = "x86_64",
    target_feature = "avx512f"
))]
#[test]
fn streaming_word_copies_preserve_unaligned_boundaries_and_short_tails() {
    use std::mem::MaybeUninit;
    for n in [0, 1, 7, 8, 17, 63, 64, 127, 512] {
        for shift in 0..8 {
            let input = (0..n)
                .map(|i| F64((1009 * i + 17) as u64))
                .collect::<Vec<_>>();
            let mut output = vec![MaybeUninit::new(F64(u64::MAX)); shift + n + 8];
            copy_streaming_words(&input, &mut output[shift..shift + n]);
            unsafe {
                core::arch::x86_64::_mm_sfence();
            }
            // SAFETY: helper initializes its full destination and sentinels start
            // initialized. Check both boundaries for unintended writes too.
            let output = output
                .iter()
                .map(|v| unsafe { v.assume_init() })
                .collect::<Vec<_>>();
            assert_eq!(&output[shift..shift + n], input);
            assert!(
                output[..shift]
                    .iter()
                    .chain(&output[shift + n..])
                    .all(|v| v.0 == u64::MAX)
            );
        }
    }
}
