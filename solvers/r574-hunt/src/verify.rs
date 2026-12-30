//! Exhaustive check that shares nothing with the oracle or the solver beyond
//! `Model::class_of4`: plain clique extension from {inf,0,1}. Both groups are
//! 3-homogeneous, so every 5- or 7-set has an image containing that base.

use crate::mask::Mask;
use crate::model::Model;

#[derive(Debug, PartialEq, Eq)]
pub enum Fault {
    K5Colour0(Vec<usize>),
    K7Colour1(Vec<usize>),
}

/// Extend `set` (monochromatic) to `size` points using `cands`, each of which
/// already extends `set` on its own.
fn extend(
    model: &Model,
    ones: &Mask,
    colour: bool,
    set: &mut Vec<usize>,
    cands: &[usize],
    size: usize,
) -> bool {
    for (i, &p) in cands.iter().enumerate() {
        set.push(p);
        if set.len() == size {
            return true;
        }
        let old = set.len() - 1;
        // Only 4-sets holding both p and r are new.
        let next: Vec<usize> = cands[i + 1..]
            .iter()
            .copied()
            .filter(|&r| {
                (0..old).all(|x| {
                    (x + 1..old).all(|y| ones.has(model.class_of4(set[x], set[y], p, r)) == colour)
                })
            })
            .collect();
        if set.len() + next.len() >= size && extend(model, ones, colour, set, &next, size) {
            return true;
        }
        set.pop();
    }
    false
}

fn find_mono(model: &Model, ones: &Mask, colour: bool, size: usize) -> Option<Vec<usize>> {
    let cands: Vec<usize> = (2..model.q)
        .filter(|&x| ones.has(model.base_class(x)) == colour)
        .collect();
    let mut set = vec![model.q, 0, 1];
    extend(model, ones, colour, &mut set, &cands, size).then_some(set)
}

/// `ones` = classes of colour 1.
pub fn verify(model: &Model, ones: &Mask) -> Result<(), Fault> {
    if let Some(s) = find_mono(model, ones, false, 5) {
        return Err(Fault::K5Colour0(s));
    }
    if let Some(s) = find_mono(model, ones, true, 7) {
        return Err(Fault::K7Colour1(s));
    }
    Ok(())
}
