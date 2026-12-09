use std::{borrow::Cow, error::Error as StdError, fmt, sync::Arc};

/// Where the operation stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorPath {
    Description,
    Statement,
    Verification,
    Transcript,
    Proving,
    Witness,
    Aggregation,
    Encoding,
    ComponentBuffer,
    ComponentIndex,
    ComponentTranscript,
    ComponentCall,
    ComponentCheck,
    ComponentExtraction,
}

/// How execution ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorType {
    /// Execution failed outside the Lean model.
    Unmodeled,
    /// A modeled verification check failed.
    ProofRejected,
    /// An invariant required by the model failed.
    MustNotHappen,
}

#[derive(Clone, Debug)]
pub struct Error {
    p: ErrorPath,
    t: ErrorType,
    detail: Cow<'static, str>,
    source: Option<Arc<dyn StdError + Send + Sync>>,
}

pub type Result<T> = std::result::Result<T, Error>;

impl Error {
    pub fn new(path: ErrorPath, error_type: ErrorType, detail: impl Into<Cow<'static, str>>) -> Self {
        Self { p: path, t: error_type, detail: detail.into(), source: None }
    }

    pub fn path(&self) -> ErrorPath {
        self.p
    }

    pub fn error_type(&self) -> ErrorType {
        self.t
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub(crate) fn description_must_not_happen(detail: String) -> Self {
        Self::must_not_happen(ErrorPath::Description, detail)
    }

    pub(crate) fn must_not_happen(path: ErrorPath, detail: impl Into<Cow<'static, str>>) -> Self {
        Self::new(path, ErrorType::MustNotHappen, detail)
    }

    pub(crate) fn with_source(
        path: ErrorPath,
        error_type: ErrorType,
        detail: &'static str,
        source: impl StdError + Send + Sync + 'static,
    ) -> Self {
        let mut error = Self::new(path, error_type, detail);
        error.source = Some(Arc::new(source));
        error
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} ({:?}): {}", self.p, self.t, self.detail)?;
        if let Some(source) = &self.source {
            write!(f, ": {source}")?;
        }
        Ok(())
    }
}

impl StdError for Error {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        self.source.as_deref().map(|err| err as &dyn StdError)
    }
}

fn transcript_error_type(error: &leanvm_verifier::VerifierError) -> ErrorType {
    use leanvm_verifier::VerifierError::*;
    match error {
    MultilinearSize | NotPowerOfTwo | QueryCountLadder | InducedBasisDimensions
    | WhirNoTerminalLevel => ErrorType::MustNotHappen,
    ProofExhausted | GrindingNonce | MerkleRootMismatch | ProofNotConsumed | GkrLayer(_)
    | BusCountZero | BytecodeShare | BytecodeValue | TableSumcheckTerminal
    | AnnouncedTableSizes | WhirShape | WhirFinalQuery | WhirTerminal | KeccakProduct
    | KeccakLayer | KeccakOutputOpening | KeccakInputOpening | AnnouncedHighLimb
    | PcsInverseRate | CommittedSize | StackedClaims | BytecodeShape => ErrorType::ProofRejected,
    }
}

impl From<leanvm_verifier::VerifierError> for Error {
    fn from(error: leanvm_verifier::VerifierError) -> Self {
        Self::with_source(ErrorPath::Transcript, transcript_error_type(&error), "upstream verifier", error)
    }
}

impl From<serde_json::Error> for Error {
    fn from(error: serde_json::Error) -> Self {
        Self::with_source(ErrorPath::Encoding, ErrorType::Unmodeled, "JSON", error)
    }
}

impl From<zoltraak_witness_runtime::NativeError> for Error {
    fn from(error: zoltraak_witness_runtime::NativeError) -> Self {
        let detail = match error {
            zoltraak_witness_runtime::NativeError::InvalidTarget => "DSL component ID exceeds u32",
            zoltraak_witness_runtime::NativeError::InvalidArguments => "DSL component argument length",
            zoltraak_witness_runtime::NativeError::ZeroInverse => "DSL nonzero",
        };
        Self::must_not_happen(ErrorPath::Witness, detail)
    }
}

#[cold]
#[track_caller]
pub(crate) fn must_not_happen(path: ErrorPath, detail: impl fmt::Display) -> ! {
    panic!("MustNotHappen ({path:?}): {detail}")
}

#[cold]
#[track_caller]
pub(crate) fn unmodeled(path: ErrorPath, detail: impl fmt::Display) -> ! {
    panic!("Unmodeled ({path:?}): {detail}")
}

/// Translate the pinned LeanVM API into modeled proof control flow.
pub(crate) fn transcript_control<T>(
    result: std::result::Result<T, leanvm_verifier::VerifierError>,
) -> std::ops::ControlFlow<(), T> {
    use std::ops::ControlFlow::{Break, Continue};
    match result {
        Ok(value) => Continue(value),
        Err(error) => match transcript_error_type(&error) {
            ErrorType::ProofRejected => Break(()),
            ErrorType::MustNotHappen => must_not_happen(ErrorPath::Transcript, error),
            ErrorType::Unmodeled => unmodeled(ErrorPath::Transcript, error),
        },
    }
}

pub(crate) fn require_predicate(ok: bool) -> std::ops::ControlFlow<()> {
    use std::ops::ControlFlow::{Break, Continue};
    if ok { Continue(()) } else { Break(()) }
}

#[cfg(feature = "prover")]
pub(crate) fn rejection_result<T>(
    flow: std::ops::ControlFlow<(), T>,
    detail: &'static str,
) -> Result<T> {
    flow.continue_value()
        .ok_or_else(|| Error::new(ErrorPath::Verification, ErrorType::ProofRejected, detail))
}
