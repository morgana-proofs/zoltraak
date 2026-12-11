//! Program definitions shared by codegen and integration tests.
#![allow(dead_code)]

#[path = "../aggregate_witness/program.rs"]
pub mod aggregate_reference;
#[allow(unused_imports)]
pub use aggregate_reference::dsl as aggregate_dsl;
pub mod xmss_legacy;
pub mod xmss_legacy_reference;
#[path = "../xmss/program.rs"]
pub mod xmss_single;
