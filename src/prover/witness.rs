//! Mutable instance witnesses and component-owned packed layer provers.

use super::gkr::witness::{CompactCircuit, CompiledCircuit, PackedCircuit, PackedInputs};
use super::gkr::{NativeQuadraticLayer, QuadraticLayerProver, Scratch};
use crate::description::{Component, Layout, ProgramLayout, instance_blocks};
use crate::{Error, Program, Result, Statement};
use primitives::field::F64;
use std::{any::Any, cell::RefCell, rc::Rc, sync::Arc};

pub trait ComponentWitness: Any {
    fn words(&self) -> &[F64];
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
    operands: Option<[Vec<u64>; 2]>,
}
impl DenseWitness {
    pub fn new(words: Vec<u64>) -> Self {
        Self {
            words: words.into_iter().map(F64).collect(),
            #[cfg(feature = "flock")]
            operands: None,
        }
    }
    pub fn completed(words: Vec<u64>, _aux: crate::compiler::WitnessAux) -> Self {
        Self {
            words: words.into_iter().map(F64).collect(),
            #[cfg(feature = "flock")]
            operands: _aux.operands,
        }
    }

    pub fn words_mut(&mut self) -> &mut [F64] {
        #[cfg(feature = "flock")]
        {
            self.operands = None;
        }
        &mut self.words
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
        &self.words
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
    #[cfg(feature = "flock")]
    flock: Arc<crate::flock::PreparedChecks>,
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
            #[cfg(feature = "flock")]
            flock: Arc::new(crate::flock::PreparedChecks::new(program)),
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
        }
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
                || state
                    .instances
                    .iter()
                    .any(|w| w.words().len() != component.witness_words as usize)
            {
                return Err(Error::Statement("witness shape"));
            }
        }
        Ok(())
    }
}
