//! Mutable instance witnesses and component-owned packed layer provers.

use super::gkr::witness::{CompiledCircuit, PackedCircuit, PackedInputs};
use super::gkr::{NativeQuadraticLayer, QuadraticLayerProver, Scratch};
use crate::description::{Component, Layout};
use crate::{Error, Program, Result, Statement};
use primitives::field::F64;
use std::{any::Any, cell::RefCell, rc::Rc, sync::Arc};

pub trait ComponentWitness: Any {
    fn words(&self) -> &[F64];
    fn as_any_mut(&mut self) -> &mut dyn Any;
}

pub trait ComponentProver {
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
    circuit: Option<Arc<PackedCircuit>>,
    scratch: Option<Rc<RefCell<Scratch>>>,
}
impl GenericComponentProver {
    pub fn new(plan: Arc<CompiledCircuit>) -> Self {
        Self {
            plan,
            keccak: false,
            circuit: None,
            scratch: None,
        }
    }
    /// Use the donor's bit-sliced Keccak witness kernels with the generic layer protocol.
    /// The component must contain the standard 24 permutation rounds and no carry wires.
    pub fn keccak(plan: Arc<CompiledCircuit>) -> Self {
        Self {
            keccak: true,
            ..Self::new(plan)
        }
    }
}
impl ComponentProver for GenericComponentProver {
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
        let circuit = Arc::new(if self.keccak {
            PackedCircuit::generate_keccak(self.plan.clone(), &inputs)
        } else {
            PackedCircuit::generate(self.plan.clone(), &inputs)
        });
        let width = circuit.max_pool_width();
        self.scratch = (circuit.count != 0 && self.plan.has_stored_layers())
            .then(|| Rc::new(RefCell::new(Scratch::new(width, circuit.written()))));
        self.circuit = Some(circuit);
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        if self.circuit.as_ref().unwrap().count == 0 || self.plan.is_zero_layer(index) {
            return Box::new(super::gkr::ZeroLayer(
                *self.circuit.as_ref().unwrap().widths.last().unwrap(),
            ));
        }
        Box::new(NativeQuadraticLayer::new(
            self.circuit.as_ref().unwrap().clone(),
            index,
            self.scratch.as_ref().unwrap().clone(),
        ))
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        self.circuit.as_ref().unwrap().clone()
    }
    fn invalidate(&mut self) {
        self.circuit = None;
        self.scratch = None;
    }
}

pub struct DenseWitness {
    words: Vec<F64>,
}
impl DenseWitness {
    pub fn new(words: Vec<u64>) -> Self {
        Self {
            words: words.into_iter().map(F64).collect(),
        }
    }
    pub fn words_mut(&mut self) -> &mut [F64] {
        &mut self.words
    }
}
impl ComponentWitness for DenseWitness {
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
    digest: crate::Digest,
}
impl CompiledProgram {
    pub fn new(program: &Program) -> Self {
        let _span = tracing::info_span!("Compile Boolean maps").entered();
        let depth = program
            .components
            .iter()
            .map(|c| c.layers.len())
            .max()
            .unwrap();
        Self {
            digest: program.digest().expect("serializable public program"),
            components: Arc::new(
                program
                    .components
                    .iter()
                    .map(|c| Arc::new(CompiledCircuit::new(c, depth)))
                    .collect(),
            ),
        }
    }
    pub fn component(&self, index: usize) -> Arc<CompiledCircuit> {
        self.components[index].clone()
    }
    pub fn xor_count(&self) -> usize {
        self.components.iter().map(|c| c.xor_count()).sum()
    }
    pub fn digest(&self) -> crate::Digest {
        self.digest
    }
}
pub struct Execution {
    pub components: Vec<ComponentState>,
    pub final_times: Vec<u32>,
    pub(crate) compiled: CompiledProgram,
}
impl Execution {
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
        for (state, component) in self.components.iter_mut().zip(&program.components) {
            if !state.prepared {
                let _component = if state.prover.is_keccak() {
                    tracing::info_span!("Keccak witness")
                } else {
                    tracing::info_span!("Control witness")
                }
                .entered();
                state
                    .prover
                    .prepare(&mut state.instances, component, layout);
                state.prepared = true;
            }
        }
    }
    pub(crate) fn flatten(&self) -> Vec<F64> {
        self.components
            .iter()
            .flat_map(|c| c.instances.iter().flat_map(|w| w.words().iter().copied()))
            .collect()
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
