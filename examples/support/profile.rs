//! Optional tracing-span timings; benchmark runs leave this subscriber disabled.

use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use tracing::field::{Field, Visit};
use tracing::span::{Attributes, Id, Record};
use tracing::{Event, Metadata, Subscriber};

#[derive(Clone, Default)]
pub struct Profile(Arc<Mutex<State>>);
#[derive(Default)]
struct State {
    next: u64,
    names: HashMap<u64, &'static str>,
    components: HashMap<u64, usize>,
    entered: HashMap<(std::thread::ThreadId, u64), Vec<Instant>>,
    totals: BTreeMap<&'static str, (usize, f64)>,
    component_totals: BTreeMap<(usize, &'static str), (usize, f64)>,
}
#[derive(Default)]
struct ComponentId(Option<usize>);
impl Visit for ComponentId {
    fn record_u64(&mut self, field: &Field, value: u64) {
        if field.name() == "component_id" {
            self.0 = Some(value as usize);
        }
    }
    fn record_debug(&mut self, _: &Field, _: &dyn std::fmt::Debug) {}
}
impl Profile {
    pub fn report(&self) -> serde_json::Value {
        let state = self.0.lock().unwrap();
        let mut report = serde_json::to_value(&state.totals).unwrap();
        for (&(component, name), &total) in &state.component_totals {
            report[format!("component/{component}/{name}")] = serde_json::json!(total);
        }
        report
    }
}
impl Subscriber for Profile {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        metadata.is_span()
            && (matches!(
                metadata.name(),
                "Solve XMSS"
                    | "Boolean witness"
                    | "Flatten witness"
                    | "Commitment"
                    | "OOD"
                    | "Initial OOD"
                    | "OOD grind"
                    | "Grand product"
                    | "Tuple transpose"
                    | "Boolean GKR"
                    | "Flock checks"
                    | "Witness binding"
                    | "Witness ring switch"
                    | "Jagged"
                    | "PCS opening"
                    | "Verify RCS"
                    | "Verify grand product"
                    | "Verify multiclaim reduction"
                    | "Verify ring switch"
                    | "Verify jagged"
                    | "Verify PCS"
            ) || std::env::var_os("ZOLTRAAK_DETAILED_PROFILE").is_some())
    }
    fn new_span(&self, attrs: &Attributes<'_>) -> Id {
        let mut state = self.0.lock().unwrap();
        state.next += 1;
        let id = state.next;
        state.names.insert(id, attrs.metadata().name());
        let mut component = ComponentId::default();
        attrs.record(&mut component);
        if let Some(component) = component.0 {
            state.components.insert(id, component);
        }
        Id::from_u64(id)
    }
    fn record(&self, _: &Id, _: &Record<'_>) {}
    fn record_follows_from(&self, _: &Id, _: &Id) {}
    fn event(&self, _: &Event<'_>) {}
    fn enter(&self, span: &Id) {
        self.0
            .lock()
            .unwrap()
            .entered
            .entry((std::thread::current().id(), span.into_u64()))
            .or_default()
            .push(Instant::now());
    }
    fn exit(&self, span: &Id) {
        let now = Instant::now();
        let mut state = self.0.lock().unwrap();
        let started = state
            .entered
            .get_mut(&(std::thread::current().id(), span.into_u64()))
            .unwrap()
            .pop()
            .unwrap();
        let name = state.names[&span.into_u64()];
        let total = state.totals.entry(name).or_default();
        total.0 += 1;
        let elapsed = now.duration_since(started).as_secs_f64() * 1000.;
        total.1 += elapsed;
        if let Some(&component) = state.components.get(&span.into_u64()) {
            let total = state.component_totals.entry((component, name)).or_default();
            total.0 += 1;
            total.1 += elapsed;
        }
    }
}
