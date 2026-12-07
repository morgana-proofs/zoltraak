#[path = "../xmss/program.rs"]
#[allow(dead_code)]
mod xmss;

pub use xmss::{definition, program};
pub use zoltraak_witness::xmss_batch::COMPONENT_NAMES;
