//! Borrowed witness words, including direct views into the committed stack.
use primitives::field::F64;
use std::ops::Index;

pub trait WordAccess: Sync {
    fn len(&self) -> usize;
    fn word(&self, i: usize) -> F64;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}
impl WordAccess for &[F64] {
    fn len(&self) -> usize {
        <[F64]>::len(self)
    }
    fn word(&self, i: usize) -> F64 {
        self[i]
    }
}
impl WordAccess for &Vec<F64> {
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn word(&self, i: usize) -> F64 {
        self[i]
    }
}
impl WordAccess for Vec<F64> {
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn word(&self, i: usize) -> F64 {
        self[i]
    }
}
impl<const N: usize> WordAccess for &[F64; N] {
    fn len(&self) -> usize {
        N
    }
    fn word(&self, i: usize) -> F64 {
        self[i]
    }
}

#[derive(Clone, Copy)]
pub enum Words<'a> {
    Dense(&'a [F64]),
    Indexed {
        data: &'a [F64],
        columns: &'a [(usize, usize)],
        row: usize,
    },
}
impl<'a> Words<'a> {
    pub fn len(&self) -> usize {
        match self {
            Self::Dense(v) => v.len(),
            Self::Indexed { columns, .. } => columns.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[cfg(feature = "flock")]
    pub(crate) fn flock(self) -> flock_core::checks::WordSlice<'a> {
        match self {
            Self::Dense(v) => flock_core::checks::WordSlice::Dense(primitives::cast_slice(v)),
            Self::Indexed { data, columns, row } => flock_core::checks::WordSlice::Indexed {
                data: primitives::cast_slice(data),
                columns,
                row,
            },
        }
    }
}
impl Index<usize> for Words<'_> {
    type Output = F64;
    fn index(&self, i: usize) -> &F64 {
        match self {
            Self::Dense(v) => &v[i],
            Self::Indexed { data, columns, row } => {
                let (offset, stride) = columns[i];
                &data[offset + row * stride]
            }
        }
    }
}
impl WordAccess for Words<'_> {
    fn len(&self) -> usize {
        self.len()
    }
    fn word(&self, i: usize) -> F64 {
        self[i]
    }
}
