//! Optional diagnostic spans. Disabled builds have no tracing dependency.

#[cfg(not(feature = "profile-verifier"))]
pub(crate) struct DisabledSpan;

#[cfg(not(feature = "profile-verifier"))]
impl Drop for DisabledSpan {
    fn drop(&mut self) {}
}

macro_rules! span {
    ($($args:tt)*) => {{
        #[cfg(feature = "profile-verifier")]
        { tracing::info_span!($($args)*).entered() }
        #[cfg(not(feature = "profile-verifier"))]
        { $crate::verifier::profile::DisabledSpan }
    }};
}

pub(crate) use span;
