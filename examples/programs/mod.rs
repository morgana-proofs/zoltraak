//! Program definitions shared by codegen and integration tests.
#![allow(dead_code)]

#[path = "../aggregate_scale/program.rs"]
pub mod aggregate_dsl;
#[path = "../xmss/program.rs"]
pub mod xmss_single;
