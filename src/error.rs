use std::fmt;

#[derive(Debug)]
pub enum Error {
    Description(String),
    Statement(&'static str),
    Reduction(&'static str),
    Upstream(leanvm_verifier::VerifierError),
    Encoding(serde_json::Error),
}

pub type Result<T> = std::result::Result<T, Error>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Description(s) => write!(f, "invalid RCS description: {s}"),
            Self::Statement(s) => write!(f, "invalid statement: {s}"),
            Self::Reduction(s) => write!(f, "{s} reduction failed"),
            Self::Upstream(e) => e.fmt(f),
            Self::Encoding(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for Error {}
impl From<leanvm_verifier::VerifierError> for Error {
    fn from(e: leanvm_verifier::VerifierError) -> Self {
        Self::Upstream(e)
    }
}
impl From<serde_json::Error> for Error {
    fn from(e: serde_json::Error) -> Self {
        Self::Encoding(e)
    }
}

pub(crate) fn require(ok: bool, name: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Error::Reduction(name))
    }
}

impl From<zoltraak_witness_runtime::NativeError> for Error {
    fn from(error: zoltraak_witness_runtime::NativeError) -> Self {
        match error {
            zoltraak_witness_runtime::NativeError::InvalidTarget => {
                Self::Statement("DSL component ID exceeds u32")
            }
            zoltraak_witness_runtime::NativeError::InvalidArguments => {
                Self::Statement("DSL component argument length")
            }
            zoltraak_witness_runtime::NativeError::ZeroInverse => Self::Reduction("DSL nonzero"),
        }
    }
}
