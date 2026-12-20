//! Helpers export whole bags to their parent. The same layout drives native
//! evaluation, checking and emitted Rust. Register addresses never move.

use super::{Builder, Witness, cell_bits};
use bitvec::{order::Lsb0, view::BitView};
use std::{
    cmp::Reverse,
    ops::Range,
    sync::{Arc, OnceLock},
};

/// Mark a helper with a builder as its first argument. The scope exists only
/// while building the graph. Early returns and `?` also close the scope.
#[macro_export]
macro_rules! scoped {
    ($(#[$attr:meta])* $vis:vis fn $name:ident($b:ident: $builder:ty $(, $arg:ident: $ty:ty)* $(,)?) $(-> $out:ty)? $body:block) => {
        $(#[$attr])* $vis fn $name($b: $builder, $($arg: $ty),*) $(-> $out)? {
            $b.scoped(stringify!($name), |$b| $body)
        }
    };
}

/// The three operands of a constraint always occupy the same positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Domain {
    Witness,
    Field,
    And,
    Send,
    Receive,
}

/// A single power of two. Children occupy consecutive aligned subranges.
/// Scope IDs distinguish invocations and link a helper's bags across domains.
#[derive(Clone, Debug)]
pub enum Bag {
    Leaf {
        bits: usize,
        slot: usize,
        first: usize,
    },
    Scope {
        bits: usize,
        id: usize,
        name: &'static str,
        children: Vec<Bag>,
    },
}

impl Bag {
    pub fn bits(&self) -> usize {
        match *self {
            Self::Leaf { bits, .. } | Self::Scope { bits, .. } => bits,
        }
    }

    fn place(&self, offset: usize, slots: &mut [Vec<Part>]) {
        debug_assert!(offset.is_multiple_of(self.bits()));
        match *self {
            Self::Leaf { bits, slot, first } => slots[slot].push(Part {
                first,
                offset,
                bits,
            }),
            Self::Scope { ref children, .. } => {
                let mut next = offset;
                for child in children {
                    child.place(next, slots);
                    next += child.bits();
                }
            }
        }
    }
}

/// Largest first makes each starting offset a multiple of the next size.
/// A boundary between output bags therefore never cuts a child.
fn group(mut items: Vec<Bag>, id: usize, name: &'static str) -> Vec<Bag> {
    items.sort_by_key(|b| Reverse(b.bits()));
    let mut left = items.iter().map(Bag::bits).sum::<usize>();
    let mut iter = items.into_iter();
    let mut roots = Vec::new();
    while left != 0 {
        let bits = 1 << left.ilog2();
        let mut space = bits;
        let mut children = Vec::new();
        while space != 0 {
            let child = iter.next().unwrap();
            space -= child.bits();
            children.push(child);
        }
        roots.push(Bag::Scope {
            bits,
            id,
            name,
            children,
        });
        left -= bits;
    }
    roots
}

#[derive(Default)]
pub(super) struct Allocator {
    pending: [Vec<Bag>; 5],
    slots: usize,
    scopes: usize,
    warned: std::collections::HashSet<&'static str>,
    layout: OnceLock<Arc<Layout>>,
}

impl Builder {
    /// Close over just the allocations made by `build`, including its child bags.
    /// At component build time, warn if their combined output exceeds 32 KiB.
    pub fn scoped<R>(&mut self, name: &'static str, build: impl FnOnce(&mut Self) -> R) -> R {
        let start = self.alloc.pending.each_ref().map(Vec::len);
        let result = build(self);
        let alloc = &mut self.alloc;
        alloc.layout.take();
        alloc.scopes += 1;
        let mut size = 0;
        for ((items, from), copies) in alloc.pending.iter_mut().zip(start).zip([1, 3, 3, 1, 1]) {
            let roots = group(items.split_off(from), alloc.scopes, name);
            size += copies * roots.iter().map(Bag::bits).sum::<usize>();
            items.extend(roots);
        }
        // A heuristic for the output footprint of one invocation.
        if size > 32 * 1024 * 8 && alloc.warned.insert(name) {
            eprintln!(
                "warning: scoped helper {name} writes {} bytes. Scopes above 32 KiB may have poor cache locality.",
                size.div_ceil(8)
            );
        }
        result
    }
}

impl Allocator {
    pub fn add(&mut self, domain: Domain, bits: usize) -> usize {
        self.layout.take();
        let slot = self.slots;
        self.slots += 1;
        let total = cell_bits(bits);
        let mut left = total;
        while left != 0 {
            let bits = 1 << left.ilog2();
            self.pending[domain as usize].push(Bag::Leaf {
                slot,
                first: total - left,
                bits,
            });
            left -= bits;
        }
        slot
    }

    pub fn layout(&self) -> &Arc<Layout> {
        self.layout.get_or_init(|| {
            let mut slots = vec![Vec::new(); self.slots];
            let mut sizes = [0; 5];
            let bags = std::array::from_fn(|i| {
                let roots = group(self.pending[i].clone(), 0, "component");
                for bag in &roots {
                    bag.place(sizes[i], &mut slots);
                    sizes[i] += bag.bits();
                }
                roots
            });
            let [w, f, a, l, r] = sizes;
            Arc::new(Layout {
                bags,
                slots,
                bits: [w, f, f, f, a, a, a, l, r],
            })
        })
    }
}

/// A range of a logical allocation and its physical position, both in bits.
#[derive(Clone, Debug)]
pub struct Part {
    pub first: usize,
    pub offset: usize,
    pub bits: usize,
}

#[derive(Debug)]
pub struct Layout {
    bags: [Vec<Bag>; 5],
    slots: Vec<Vec<Part>>,
    /// Bit lengths in the order of `Witness::into_buffers`.
    pub bits: [usize; 9],
}

impl Layout {
    pub fn bags(&self, domain: Domain) -> &[Bag] {
        &self.bags[domain as usize]
    }

    pub fn parts(&self, slot: usize) -> &[Part] {
        &self.slots[slot]
    }

    pub(super) fn moves(
        &self,
        slot: usize,
        bits: usize,
    ) -> impl Iterator<Item = (Range<usize>, Range<usize>)> {
        self.parts(slot).iter().map(move |part| {
            let n = part.bits.min(bits - part.first);
            (part.first..part.first + n, part.offset..part.offset + n)
        })
    }

    // A short value owns the whole word. Its last byte is already masked.
    pub(super) fn byte_ranges(
        src: &Range<usize>,
        dst: &Range<usize>,
        bits: usize,
    ) -> Option<(Range<usize>, Range<usize>)> {
        (bits < 64 || (src.start | dst.start | src.len()).is_multiple_of(8)).then(|| {
            (
                src.start / 8..src.end.div_ceil(8),
                dst.start / 8..dst.end.div_ceil(8),
            )
        })
    }

    pub(super) fn empty(&self) -> Witness {
        let [w, a, b, c, a_prime, b_prime, c_prime, l, r] =
            self.bits.map(|n| vec![0; n.div_ceil(8)]);
        Witness {
            w,
            a,
            b,
            c,
            a_prime,
            b_prime,
            c_prime,
            l,
            r,
        }
    }

    pub(super) fn write(&self, slot: usize, out: &mut [u8], value: &[u8], bits: usize) {
        for (src, dst) in self.moves(slot, bits) {
            if let Some((from, to)) = Self::byte_ranges(&src, &dst, bits) {
                out[to].copy_from_slice(&value[from]);
            } else {
                out.view_bits_mut::<Lsb0>()[dst]
                    .copy_from_bitslice(&value.view_bits::<Lsb0>()[src]);
            }
        }
    }
}
