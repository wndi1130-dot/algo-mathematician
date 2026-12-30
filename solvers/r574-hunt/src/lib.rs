#![forbid(unsafe_code)]
//! R(5,7;4) orbit-colouring hunter on the projective line over F_q.
//!
//! A colouring is a function of the PGL(2,q) or PSL(2,q) orbit ("class") of a
//! 4-subset. Colour 0 must have no monochromatic K_5^(4), colour 1 no
//! monochromatic K_7^(4). A solution on q+1 points proves R(5,7;4) >= q+2.

pub mod hunt;
pub mod mask;
pub mod model;
pub mod oracle;
pub mod rng;
pub mod solver;
pub mod verify;
pub mod witness;
