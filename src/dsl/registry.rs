//! Explicit linking of annotated component constructors.

use super::{Definition, External, Program};
use super::{native::NativeDefinition, program::LinkComponent};
use crate::{Error, Result};
use std::cell::RefCell;
use std::collections::BTreeMap;

struct LinkContext {
    ids: BTreeMap<&'static str, usize>,
    missing: Option<&'static str>,
}

thread_local! {
    static LINK_CONTEXT: RefCell<Option<LinkContext>> = const { RefCell::new(None) };
}

struct RegistryScope(Option<LinkContext>);

impl RegistryScope {
    fn enter(ids: BTreeMap<&'static str, usize>) -> Self {
        Self(LINK_CONTEXT.with(|current| current.replace(Some(LinkContext { ids, missing: None }))))
    }
}

impl Drop for RegistryScope {
    fn drop(&mut self) {
        LINK_CONTEXT.with(|current| current.replace(self.0.take()));
    }
}

/// Constructs a constant circuit word in the registry selected for lowering.
#[doc(hidden)]
pub fn component_word<W: super::typed::ComponentWord>(symbol: &'static str) -> W {
    W::constant_component_id(linked_component_id(symbol))
}

#[doc(hidden)]
pub fn linked_component_id(symbol: &'static str) -> usize {
    LINK_CONTEXT.with(|context| {
        let mut context = context.borrow_mut();
        let context = context.as_mut().expect("component ID lookup requires a linked registry");
        if let Some(&id) = context.ids.get(symbol) {
            id
        } else {
            // Allow this constructor to finish so the linker can return a diagnostic.
            context.missing.get_or_insert(symbol);
            0
        }
    })
}

#[derive(Clone, Copy)]
pub struct ComponentId(&'static str);

impl From<&'static str> for ComponentId {
    fn from(name: &'static str) -> Self {
        Self::new(name)
    }
}

impl ComponentId {
    #[doc(hidden)]
    pub const fn new(name: &'static str) -> Self {
        Self(name)
    }

    const fn same(self, other: Self) -> bool {
        let a = self.0.as_bytes();
        let b = other.0.as_bytes();
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }
}

#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct RegisteredComponent<C> {
    id: ComponentId,
    symbol: &'static str,
    pinned: Option<usize>,
    build: fn(C) -> ComponentDefinition,
}

/// A component constructor can lower DSL operations or supply a prebuilt relation.
pub enum ComponentDefinition {
    Dsl(Definition),
    Native(NativeDefinition),
}

impl From<Definition> for ComponentDefinition {
    fn from(value: Definition) -> Self {
        Self::Dsl(value)
    }
}

impl From<NativeDefinition> for ComponentDefinition {
    fn from(value: NativeDefinition) -> Self {
        Self::Native(value)
    }
}

impl<C> RegisteredComponent<C> {
    pub const fn new(
        id: ComponentId,
        symbol: &'static str,
        pinned: Option<usize>,
        build: fn(C) -> ComponentDefinition,
    ) -> Self {
        Self { id, symbol, pinned, build }
    }
}

#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum RegistryEntry<'a, C> {
    Component(RegisteredComponent<C>),
    Registry(ComponentRegistry<'a, C>),
}

#[derive(Clone, Copy)]
pub struct ComponentRegistry<'a, C> {
    #[doc(hidden)]
    pub entries: &'a [RegistryEntry<'a, C>],
}

enum Conflict {
    OutsideTable(ComponentId, usize),
    DuplicateComponent(ComponentId),
    DuplicatePin(ComponentId, ComponentId, usize),
}

impl<'a, C: Copy> ComponentRegistry<'a, C> {
    pub const fn len(self) -> usize {
        let mut count = 0;
        let mut i = 0;
        while i < self.entries.len() {
            count += match self.entries[i] {
                RegistryEntry::Component(_) => 1,
                RegistryEntry::Registry(registry) => registry.len(),
            };
            i += 1;
        }
        count
    }

    pub const fn is_empty(self) -> bool {
        self.len() == 0
    }

    const fn entry(self, mut index: usize) -> RegisteredComponent<C> {
        let mut i = 0;
        while i < self.entries.len() {
            match self.entries[i] {
                RegistryEntry::Component(component) => {
                    if index == 0 {
                        return component;
                    }
                    index -= 1;
                }
                RegistryEntry::Registry(registry) => {
                    let len = registry.len();
                    if index < len {
                        return registry.entry(index);
                    }
                    index -= len;
                }
            }
            i += 1;
        }
        panic!("component registry index");
    }

    pub const fn validate(self) {
        match self.conflict() {
            None => {}
            Some(Conflict::OutsideTable(..)) => panic!("pinned component ID is outside the dense table"),
            Some(Conflict::DuplicateComponent(..)) => panic!("duplicate component in registry"),
            Some(Conflict::DuplicatePin(..)) => panic!("duplicate pinned component ID"),
        }
    }

    const fn conflict(self) -> Option<Conflict> {
        let len = self.len();
        let mut i = 0;
        while i < len {
            let entry = self.entry(i);
            if let Some(id) = entry.pinned {
                if id >= len {
                    return Some(Conflict::OutsideTable(entry.id, id));
                }
            }
            let mut j = 0;
            while j < i {
                let previous = self.entry(j);
                if previous.id.same(entry.id) {
                    return Some(Conflict::DuplicateComponent(entry.id));
                }
                if let (Some(a), Some(b)) = (previous.pinned, entry.pinned) {
                    if a == b {
                        return Some(Conflict::DuplicatePin(previous.id, entry.id, a));
                    }
                }
                j += 1;
            }
            i += 1;
        }
        None
    }

    const fn pinned(self, id: usize) -> bool {
        let mut i = 0;
        let len = self.len();
        while i < len {
            if let Some(pin) = self.entry(i).pinned {
                if pin == id {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Resolve a named component in the flattened registry.
    pub const fn id(self, symbol: ComponentId) -> usize {
        self.find(symbol).expect("component is not in this registry")
    }

    const fn find(self, symbol: ComponentId) -> Option<usize> {
        let len = self.len();
        let mut i = 0;
        let mut next = 0;
        while i < len {
            let entry = self.entry(i);
            if let Some(pin) = entry.pinned {
                if entry.id.same(symbol) {
                    return Some(pin);
                }
            } else {
                while self.pinned(next) {
                    next += 1;
                }
                if entry.id.same(symbol) {
                    return Some(next);
                }
                next += 1;
            }
            i += 1;
        }
        None
    }

    pub const fn names<const N: usize>(self) -> [&'static str; N] {
        assert!(N == self.len(), "component name table size");
        self.validate();
        let mut names = [""; N];
        let mut i = 0;
        while i < N {
            let entry = self.entry(i);
            names[self.id(entry.id)] = entry.symbol;
            i += 1;
        }
        names
    }

    pub const fn symbols<const N: usize>(self) -> [&'static str; N] {
        assert!(N == self.len(), "component symbol table size");
        self.validate();
        let mut symbols = [""; N];
        let mut i = 0;
        while i < N {
            let component = self.entry(i).id;
            symbols[self.id(component)] = component.0;
            i += 1;
        }
        symbols
    }

    pub fn target(self, root: impl Into<ComponentId>) -> Target<'a, C> {
        Target { registry: self, root: root.into() }
    }
}

pub struct Target<'a, C> {
    registry: ComponentRegistry<'a, C>,
    root: ComponentId,
}

impl<'a, C: Copy> Target<'a, C> {
    pub(crate) fn registry(&self) -> ComponentRegistry<'a, C> {
        self.registry
    }
}

impl<C: Copy> Target<'_, C> {
    pub fn compile(self, config: C, externals: Vec<External>) -> Result<Program> {
        if let Some(conflict) = self.registry.conflict() {
            let description = match conflict {
                Conflict::OutsideTable(component, id) => {
                    format!("component {} pins ID {id} outside the dense table", component.0)
                }
                Conflict::DuplicateComponent(component) => {
                    format!("component {} is listed more than once", component.0)
                }
                Conflict::DuplicatePin(a, b, id) => {
                    format!("components {} and {} both pin ID {id}", a.0, b.0)
                }
            };
            return Err(Error::description_must_not_happen(description));
        }
        let root = self.registry.find(self.root).ok_or_else(|| {
            Error::description_must_not_happen(format!("target {} is not in the component registry", self.root.0))
        })? as u32;
        let mut entries: Vec<_> = (0..self.registry.len())
            .map(|i| self.registry.entry(i))
            .collect();
        entries.sort_unstable_by_key(|entry| self.registry.id(entry.id));
        let _scope = RegistryScope::enter(
            entries.iter().enumerate().map(|(id, entry)| (entry.id.0, id)).collect(),
        );
        let definitions = entries.into_iter()
            .map(|entry| match (entry.build)(config) {
                ComponentDefinition::Dsl(definition) => LinkComponent::Dsl(definition),
                ComponentDefinition::Native(definition) => LinkComponent::Native(definition),
            })
            .chain(externals.into_iter().map(LinkComponent::External))
            .collect();
        if let Some(symbol) = LINK_CONTEXT.with(|context| context.borrow().as_ref().unwrap().missing) {
            return Err(Error::description_must_not_happen(format!("component {symbol} is not in the selected registry")));
        }
        Program::link(root, definitions)
    }
}

/// Resolves a component in the registry selected by `Target::compile` and
/// constructs a constant word for the circuit's word type.
#[macro_export]
macro_rules! id {
    ($($name:ident)::+) => { $crate::dsl::typed::component_word($($name)::+::ID) };
}

/// Selects the program registry in this module.
/// A registry with a config type other than `bool` can use
/// `program_registry!(COMPONENTS, Config)`.
#[macro_export]
macro_rules! program_registry {
    ($registry:expr $(,)?) => {
        $crate::program_registry!($registry, bool);
    };
    ($registry:expr, $config:ty $(,)?) => {
        const PROGRAM_REGISTRY: $crate::dsl::typed::ComponentRegistry<'static, $config> = $registry;
    };
}

/// Resolves a component to a `usize` in the `PROGRAM_REGISTRY` in scope.
/// Use `program_registry!` to select that registry.
/// Use `literal_id!(linked component)` for a numeric lookup during DSL lowering,
/// or `literal_id!(REGISTRY; component)` for a const lookup in an explicit registry.
#[macro_export]
macro_rules! literal_id {
    (linked $($name:ident)::+) => {
        $crate::dsl::typed::linked_component_id($($name)::+::ID)
    };
    ($registry:expr; $($name:ident)::+) => {
        const { $registry.id($crate::dsl::typed::ComponentId::new($($name)::+::ID)) }
    };
    ($($name:ident)::+) => {
        $crate::literal_id!(PROGRAM_REGISTRY; $($name)::+)
    };
}

/// Declares a named registry with `component_registry!(COMPONENTS: [...])`,
/// or returns a registry expression from a list of entries.
#[macro_export]
macro_rules! component_registry {
    ($vis:vis $name:ident : [$($entries:tt)*] $(,)?) => {
        $vis const $name: $crate::dsl::typed::ComponentRegistry<'static, bool> =
            $crate::component_registry!(@entries [] $($entries)* ,);
    };
    (@entries [$($out:expr,)*] ,) => {
        $crate::component_registry!(@entries [$($out,)*])
    };
    (@entries [$($out:expr,)*]) => {
        $crate::dsl::typed::ComponentRegistry { entries: &[$($out,)*] }
    };
    (@entries [$($out:expr,)*] ...$registry:expr, $($rest:tt)*) => {
        $crate::component_registry!(@entries [
            $($out,)* $crate::dsl::typed::RegistryEntry::Registry($registry),
        ] $($rest)*)
    };
    (@entries [$($out:expr,)*] $($name:ident)::+ $(as $symbol:ident)? $(= $pin:expr)?, $($rest:tt)*) => {
        $crate::component_registry!(@entries [
            $($out,)*
            $crate::dsl::typed::RegistryEntry::Component($crate::dsl::typed::RegisteredComponent::new(
                $crate::dsl::typed::ComponentId::new($($name)::+::ID),
                $crate::component_registry!(@symbol $($name)::+; $($symbol)?),
                $crate::component_registry!(@pin $($name)::+; $($pin)?),
                |config| $crate::dsl::typed::ComponentDefinition::from($($name)::+::definition(config)),
            )),
        ] $($rest)*)
    };
    (@symbol $($name:ident)::+; $symbol:ident) => { stringify!($symbol) };
    (@symbol $($name:ident)::+;) => { $($name)::+::SYMBOL };
    (@pin $($name:ident)::+; $pin:expr) => { Some($pin) };
    (@pin $($name:ident)::+;) => { $($name)::+::PINNED_ID };
    (@entries [$($out:expr,)*] $($rest:tt)+) => {
        compile_error!("expected component [as symbol] [= ID] or ...registry, followed by a comma")
    };
    ($($entries:tt)*) => { $crate::component_registry!(@entries [] $($entries)*) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dsl::typed::{ComponentBuilder, Config, component};

    #[component(inputs = 0)]
    fn root<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        b.receive(&[]);
    }

    #[component(inputs = 0)]
    fn first<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        b.receive(&[]);
    }

    #[component(inputs = 0)]
    fn second<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        b.receive(&[]);
    }

    #[test]
    fn nested_pins_take_priority_over_earlier_automatic_ids() {
        let inner = component_registry!(first as first_symbol = 1 - 1,);
        let registry = component_registry!(root as entry_symbol, ...inner, second,);
        assert_eq!(registry.names::<3>(), ["first_symbol", "entry_symbol", "second"]);
        assert_eq!(registry.id(ComponentId::new(first::ID)), 0);
        let linked = registry.target(root::ID).compile((), vec![]).unwrap();
        assert_eq!(linked.source.entry, 1);
        assert_eq!(linked.source.components.len(), 3);
    }

    #[test]
    fn conflicting_pins_across_nested_registries_are_rejected() {
        let inner = component_registry!(first = 0,);
        let registry = component_registry!(...inner, second = 0,);
        let error = registry.target(first::ID).compile((), vec![]).err().unwrap().to_string();
        assert!(error.contains("::first"));
        assert!(error.contains("::second"));
        assert!(error.contains("both pin ID 0"));
    }

    #[component]
    fn permutation((): ()) -> NativeDefinition {
        NativeDefinition::from_relation(
            crate::description::Relation::Keccak,
            25..50,
            0..25,
            crate::native_witness!(zoltraak_witness_runtime::keccak_f_frame),
        )
    }

    #[component(inputs = 25)]
    fn calls_native<'scope>(
        (): (),
        builder: &mut impl crate::dsl::typed::ComponentBuilder<'scope, 64, crate::dsl::typed::Config>,
    ) {
        use self::permutation as renamed;
        let args = builder.input_words::<25>();
        let returns = builder.call::<25>(&id!(renamed), &args);
        builder.return_words(&returns);
    }

    #[test]
    fn native_component_links_before_its_caller_and_runs_without_a_host() {
        let registry = component_registry!(calls_native, permutation = 0,);
        let linked = registry.target(calls_native::ID).compile((), vec![]).unwrap();
        let args = [7; 25];
        let execution = linked.run(1, &args, |_, _, _, _| panic!("unexpected advice")).unwrap();
        let frame = zoltraak_witness_runtime::keccak_f_frame(args);
        assert_eq!(execution.outputs, frame[..25]);
        assert_eq!(execution.frames[0], [frame.to_vec()]);
        let source = linked.rust_witness(0, &registry.names::<2>()).unwrap();
        assert!(source.contains("witness_native_0(h, 1,"));
        assert!(!source.contains("h.external("));

        use self::permutation as renamed;
        const SWAPPED: ComponentRegistry<'static, ()> =
            component_registry!(calls_native = 0, permutation = 1,);
        program_registry!(SWAPPED, ());
        assert_eq!(literal_id!(renamed), 1);
        let linked = PROGRAM_REGISTRY.target(calls_native::ID).compile((), vec![]).unwrap();
        let execution = linked.run(0, &args, |_, _, _, _| panic!("unexpected advice")).unwrap();
        assert_eq!(execution.outputs, frame[..25]);
        assert_eq!(execution.frames[1], [frame.to_vec()]);

        let incomplete = component_registry!(calls_native,);
        let error = incomplete.target(calls_native::ID).compile((), vec![]).err().unwrap();
        assert!(error.to_string().contains(permutation::ID));
    }
}
