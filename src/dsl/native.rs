//! A prebuilt relation with a compiled witness implementation.

use crate::{Component, Error, Result};
use crate::description::{Relation, WordSource};
use std::ops::Range;

/// Associates the native witness function's Rust path with its typed ABI.
#[doc(hidden)]
pub struct NativeWitness<const INPUTS: usize, const FRAME: usize> {
    path: &'static str,
    run: fn(&[u64]) -> Result<Vec<u64>>,
}

impl<const INPUTS: usize, const FRAME: usize> NativeWitness<INPUTS, FRAME> {
    #[doc(hidden)]
    pub const fn new(
        path: &'static str,
        _: fn([u64; INPUTS]) -> [u64; FRAME],
        run: fn(&[u64]) -> Result<Vec<u64>>,
    ) -> Self {
        Self { path, run }
    }
}

#[macro_export]
macro_rules! native_witness {
    ($function:path) => {
        $crate::dsl::typed::NativeWitness::new(stringify!($function), $function, |args| {
            let args = args.try_into()
                .map_err(|_| $crate::Error::new($crate::ErrorPath::Witness, $crate::ErrorType::MustNotHappen, "native witness argument length"))?;
            Ok($function(args).to_vec())
        })
    };
}

/// A callable component with a contiguous input and return projection in its frame.
pub struct NativeDefinition {
    relation: Relation,
    arguments: Range<usize>,
    pub(super) returns: Range<usize>,
    pub(super) words: usize,
    pub(super) witness: &'static str,
    pub(super) origin: &'static std::panic::Location<'static>,
    pub(super) run: fn(&[u64]) -> Result<Vec<u64>>,
}

impl NativeDefinition {
    #[track_caller]
    pub fn from_relation<const I: usize, const W: usize>(
        relation: Relation,
        arguments: Range<usize>,
        returns: Range<usize>,
        witness: NativeWitness<I, W>,
    ) -> Self {
        assert_eq!(arguments.len(), I, "native witness input width");
        Self {
            relation,
            arguments,
            returns,
            words: W,
            witness: witness.path,
            origin: std::panic::Location::caller(),
            run: witness.run,
        }
    }

    pub(super) fn signature(&self) -> (usize, usize) {
        (self.arguments.len(), self.returns.len())
    }

    #[doc(hidden)]
    pub fn with_input_count(self, inputs: usize) -> Self {
        assert_eq!(self.arguments.len(), inputs, "declared native component input width");
        self
    }

    pub(super) fn component(&self, id: u32) -> Result<Component> {
        let words = u32::try_from(self.words).map_err(|_| Error::must_not_happen(crate::ErrorPath::Witness, "native witness width"))?;
        if self.arguments.start > self.arguments.end
            || self.returns.start > self.returns.end
            || self.arguments.end > self.words
            || self.returns.end > self.words
        {
            return Err(Error::must_not_happen(crate::ErrorPath::Witness, "native witness frame projection"));
        }
        let receipt = [WordSource::Constant(0), WordSource::Constant(id.into())]
            .into_iter()
            .chain(self.arguments.clone().chain(self.returns.clone())
                .map(|index| WordSource::Witness(index as u32)))
            .collect();
        Ok(Component {
            witness_words: words,
            relation: self.relation.clone(),
            left: vec![],
            right: vec![receipt],
        })
    }
}
