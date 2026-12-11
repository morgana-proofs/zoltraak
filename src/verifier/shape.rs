//! Fixed program tensor and bounded integer checks on the execution header.
use crate::{
    Digest, E, Error, Result, Statement,
    transcript::{ONE, ZERO},
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BooleanBackend {
    Ordinary,
    Rmfe16,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Profile {
    pub x_max: u8,
    pub y_max: u8,
    pub z_max: u8,
    pub chunk_bits: u8,
    pub boolean: BooleanBackend,
}
impl Default for Profile {
    fn default() -> Self {
        Self {
            x_max: 24,
            y_max: 24,
            z_max: 16,
            chunk_bits: 8,
            boolean: BooleanBackend::Ordinary,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum View {
    Word,
    Bit,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Component {
    pub view: View,
    /// In a mixed frame, the first N packed words supply bit columns; the rest supply native columns.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boolean_words: Option<u32>,
    /// The unique callable Keccak-f component commits 25 lanes each for input, midpoint and output.
    pub keccak: bool,
    pub slots: [u32; 2],
}
impl Component {
    pub(crate) fn bit_end(&self, width: usize) -> u64 {
        self.boolean_words.map_or_else(
            || {
                if self.view == View::Bit {
                    1u64 << width
                } else {
                    0
                }
            },
            |n| u64::from(n) * 64,
        )
    }
    pub(super) fn view_at(&self, x: u64) -> View {
        self.boolean_words.map_or(self.view, |n| {
            if x < u64::from(n) * 64 {
                View::Bit
            } else {
                View::Word
            }
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum Channel {
    A,
    B,
    C,
    BitA,
    BitB,
    BitC,
    Left,
    Right,
}
pub(super) const CHANNELS: [Channel; 8] = [
    Channel::A,
    Channel::B,
    Channel::C,
    Channel::BitA,
    Channel::BitB,
    Channel::BitC,
    Channel::Left,
    Channel::Right,
];
/// A nonzero entry of T. An absent column is the affine entry (b=1,x=0).
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Entry {
    pub channel: Channel,
    pub row: u32,
    pub column: Option<u32>,
    pub component: u32,
    pub coefficient: [u64; 2],
}
impl Entry {
    pub(super) fn value(&self) -> E {
        E::new(self.coefficient[0], self.coefficient[1])
    }
}
/// Fixed dimensions, component layouts and protocol parameters shared by a key and its compiler.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProgramShape {
    pub profile: Profile,
    pub entry: u32,
    pub input_bits: u8,
    pub output_bits: u8,
    pub tuple_words: u32,
    pub components: Vec<Component>,
}

/// The verification key. The graph defines every matrix coefficient, including the Keccak ports.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    #[serde(flatten)]
    pub shape: ProgramShape,
    pub matrices: super::Matrices,
}

impl std::ops::Deref for Program {
    type Target = ProgramShape;
    fn deref(&self) -> &Self::Target {
        &self.shape
    }
}

/// Compiler input for programs expressed as sparse affine rows and optional DSL boxes.
#[derive(Clone, Debug)]
pub struct SparseProgram {
    pub profile: Profile,
    pub entry: u32,
    pub input_bits: u8,
    pub output_bits: u8,
    pub tuple_words: u32,
    pub components: Vec<Component>,
    pub tensor: Vec<Entry>,
    pub subcircuits: Vec<(u32, crate::description::SubcircuitBlock)>,
}
pub(super) fn log(n: u64) -> usize {
    leanvm_verifier::multilinear::log2_ceil(n)
}
pub(super) fn ensure(ok: bool, msg: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Error::Statement(msg))
    }
}
impl ProgramShape {
    pub(super) fn z(&self) -> usize {
        log(self.components.len() as u64)
    }
    pub(super) fn words(&self) -> usize {
        log(self.tuple_words.into())
    }
    pub(super) fn slots(&self) -> usize {
        log(self
            .components
            .iter()
            .flat_map(|c| c.slots)
            .max()
            .unwrap_or(0)
            .into())
    }
    pub fn tensor_dimension(&self) -> usize {
        4 + usize::from(self.output_bits) + usize::from(self.input_bits) + self.z()
    }
    pub(super) fn validate(&self) -> Result<()> {
        let p = self.profile;
        // Components, input columns, rows and counts have u32 wire encodings.
        ensure(
            p.x_max > 0
                && p.x_max <= 32
                && p.y_max > 0
                && p.y_max <= 32
                && p.z_max > 0
                && p.z_max <= 32
                && p.chunk_bits > 0
                && self.input_bits <= p.x_max
                && self.output_bits <= p.x_max
                && self.z() <= usize::from(p.z_max),
            "tiled profile widths",
        )?;
        ensure(
            (self.entry as usize) < self.components.len() && self.tuple_words >= 2,
            "tiled program entry or tuple width",
        )?;
        ensure(
            self.slots() + self.words() <= usize::from(self.output_bits),
            "tiled tuple layout",
        )?;
        for c in &self.components {
            ensure(
                c.boolean_words.is_none_or(|n| {
                    !c.keccak && c.view == View::Bit && u64::from(n) * 64 <= 1u64 << self.input_bits
                }),
                "mixed component layout",
            )?;
            ensure(
                !c.keccak
                    || (c.view == View::Bit
                        && self.input_bits >= 13
                        && c.slots == [0, 1]
                        && self.tuple_words >= 52),
                "callable Keccak component shape",
            )?;
        }
        ensure(
            self.components.iter().filter(|c| c.keccak).count() <= 1,
            "multiple Keccak components",
        )?;
        Ok(())
    }
    pub(super) fn validate_entries(&self, entries: &[Entry]) -> Result<()> {
        let stride = 1u64 << self.words();
        for e in entries {
            let c = self
                .components
                .get(e.component as usize)
                .ok_or(Error::Statement("tensor component"))?;
            ensure(
                u64::from(e.row) < 1u64 << self.output_bits
                    && e.column
                        .is_none_or(|x| u64::from(x) < 1u64 << self.input_bits),
                "tensor index",
            )?;
            ensure(!c.keccak, "Keccak component has fixed gates and call port")?;
            match e.channel {
                Channel::A | Channel::B | Channel::C => {}
                Channel::BitA | Channel::BitB | Channel::BitC => {
                    ensure(
                        c.view == View::Bit
                            && e.column
                                .is_none_or(|x| c.view_at(u64::from(x)) == View::Bit)
                            && (e.value() == ZERO || e.value() == ONE),
                        "Boolean channel coefficient",
                    )?;
                }
                Channel::Left | Channel::Right => {
                    let side = usize::from(matches!(e.channel, Channel::Right));
                    ensure(
                        u64::from(e.row) / stride < u64::from(c.slots[side])
                            && u64::from(e.row) % stride < u64::from(self.tuple_words),
                        "unused tuple channel entry",
                    )?;
                }
            }
        }
        Ok(())
    }
}
impl Program {
    pub(super) fn validate(&self) -> Result<()> {
        self.matrices.validate(&self.shape)
    }
    pub(super) fn identity(&self) -> Result<Digest> {
        let mut bytes =
            b"Morglir/tiled-RCS/0.2/keccak-12-12/bit-tiling/pruned-whir/matrix-graph/v1\0".to_vec();
        serde_json::to_writer(&mut bytes, self)?;
        Ok(Digest(keccak256::hash(&bytes)))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interval {
    pub offset: u64,
    pub free_bits: u8,
}
impl Interval {
    pub(super) fn validate(self, width: usize) -> Result<()> {
        let h = usize::from(self.free_bits);
        ensure(
            h <= width && self.offset < 1u64 << width && self.offset.is_multiple_of(1u64 << h),
            "misaligned or out-of-range tiled interval",
        )
    }
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Tile {
    pub view: View,
    pub component: u32,
    /// Exponent of a set bit in the component count. Its offset is derived.
    pub instance_bits: u8,
    pub local: Interval,
    pub source_offset: u64,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Header {
    /// Width of the compact word table, before the PCS minimum-size padding.
    pub word_bits: u8,
    pub instance_bits: u8,
    pub tiles: Vec<Tile>,
    pub final_times: Vec<u32>,
}
#[cfg(feature = "prover")]
pub(super) fn blocks(n: u64) -> impl Iterator<Item = (usize, u64)> {
    (0..u64::BITS as usize)
        .rev()
        .filter(move |&h| n >> h & 1 != 0)
        .map(move |h| (h, offset(n, h)))
}
pub(crate) fn offset(n: u64, h: usize) -> u64 {
    n & ((u64::MAX << h) << 1)
}
pub(super) struct Shape<'a> {
    #[cfg(feature = "prover")]
    pub key: &'a super::Verifier,
    pub program: &'a Program,
    pub header: &'a Header,
    pub statement: &'a Statement,
    pub keccak: Option<(usize, usize)>,
    pub stack: usize,
    pub slot_bits: usize,
}
pub(crate) const HEADER_DOMAIN: &[u8] = b"Morglir/tiled-RCS/0.2/keccak-12-12/bit-tiling/header\0";
impl Header {
    pub(crate) fn digest(&self, st: &Statement) -> Digest {
        let mut bytes = st.transcript_bytes();
        bytes.extend(HEADER_DOMAIN);
        bytes.extend([self.word_bits, self.instance_bits]);
        bytes.extend((self.tiles.len() as u64).to_le_bytes());
        for t in &self.tiles {
            bytes.push(u8::from(t.view == View::Bit));
            bytes.extend(t.component.to_le_bytes());
            bytes.push(t.instance_bits);
            bytes.push(t.local.free_bits);
            bytes.extend(t.local.offset.to_le_bytes());
            bytes.extend(t.source_offset.to_le_bytes());
        }
        bytes.extend((self.final_times.len() as u64).to_le_bytes());
        for v in &self.final_times {
            bytes.extend(v.to_le_bytes());
        }
        Digest(keccak256::hash(&bytes))
    }
}
impl<'a> Shape<'a> {
    #[cfg_attr(
        feature = "profile-verifier",
        tracing::instrument(name = "Verify tiled header", skip_all)
    )]
    pub fn new(key: &'a super::Verifier, st: &'a Statement, h: &'a Header) -> Result<Self> {
        let program = key.program();
        let y = usize::from(h.instance_bits);
        let stack = usize::from(h.word_bits).max(leanvm_verifier::MIN_STACKED_LOG);
        leanvm_verifier::derive_config(stack, st.log_inv_rate as usize)?;
        ensure(
            h.instance_bits <= program.profile.y_max
                && (program.profile.boolean != BooleanBackend::Rmfe16 || y >= 4),
            "tiled instance width",
        )?;
        ensure(
            st.counts.len() == program.components.len()
                && st.counts.iter().all(|&n| u64::from(n) <= 1u64 << y),
            "tiled component counts",
        )?;
        ensure(
            st.initial_ram.len() == h.final_times.len()
                && (st.final_ram.is_empty()
                    || st.initial_ram.len() == st.final_ram.len()
                        && st
                            .initial_ram
                            .iter()
                            .zip(&st.final_ram)
                            .all(|(a, b)| a.len() == b.len()))
                && st.initial_ram.len() <= u32::MAX as usize
                && st.read_once.len() <= u32::MAX as usize,
            "tiled memory boundary",
        )?;
        ensure(
            std::iter::once(&st.public_input)
                .chain(&st.initial_ram)
                .chain(&st.read_once)
                .all(|c| c.len() <= program.tuple_words as usize - 2),
            "tiled public tuple width",
        )?;
        for tile in &h.tiles {
            let c = tile.component as usize;
            let component = program
                .components
                .get(c)
                .ok_or(Error::Statement("tiled source component"))?;
            tile.local.validate(usize::from(program.input_bits))?;
            let last = tile.local.offset + ((1u64 << tile.local.free_bits) - 1);
            ensure(
                component.view_at(tile.local.offset) == tile.view
                    && component.view_at(last) == tile.view,
                "tiled source view",
            )?;
            let b = usize::from(tile.instance_bits);
            ensure(
                b <= y && u64::from(st.counts[c]) >> b & 1 != 0,
                "noncanonical tiled instance block",
            )?;
            if program.components[c].keccak {
                let end = tile.local.offset + (1u64 << tile.local.free_bits);
                // The gaps zero-extend each 1600-bit state to its 11-bit wire axis.
                ensure(
                    super::keccak::STATES.iter().any(|&start| {
                        tile.local.offset >= start as u64
                            && end <= (start + super::keccak::BITS) as u64
                    }),
                    "Keccak witness axes",
                )?;
            }
            let width = usize::from(h.word_bits) + 6 * usize::from(tile.view == View::Bit);
            let free_bits = tile
                .local
                .free_bits
                .checked_add(tile.instance_bits)
                .ok_or(Error::Statement("tiled source width"))?;
            Interval {
                offset: tile.source_offset,
                free_bits,
            }
            .validate(width)?;
        }
        let keccak = program
            .components
            .iter()
            .zip(&st.counts)
            .enumerate()
            .find(|(_, (c, n))| c.keccak && **n > 0)
            .map(|(z, (_, n))| (z, *n as usize));
        Ok(Self {
            #[cfg(feature = "prover")]
            key,
            program,
            header: h,
            statement: st,
            keccak,
            stack,
            slot_bits: program.slots(),
        })
    }
    pub fn y(&self) -> usize {
        usize::from(self.header.instance_bits)
    }
    pub fn a(&self) -> usize {
        usize::from(self.program.output_bits)
    }
    pub fn x(&self) -> usize {
        usize::from(self.program.input_bits)
    }
    pub fn z(&self) -> usize {
        self.program.z()
    }
    pub fn chunk(&self) -> usize {
        usize::from(self.program.profile.chunk_bits)
    }
}
