//! Witness files: the JSON layout of the published q=857 rule file
//! (`q`, `table`), plus `group` and `table_ns` for PSL.

use crate::mask::Mask;
use crate::model::{Group, Model};

/// Value text following `"key":`, or None.
fn value_of<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let tag = format!("\"{key}\"");
    let mut rest = json;
    while let Some(i) = rest.find(&tag) {
        rest = &rest[i + tag.len()..];
        if let Some(v) = rest.trim_start().strip_prefix(':') {
            return Some(v.trim_start());
        }
    }
    None
}

fn string_of<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let v = value_of(json, key)?.strip_prefix('"')?;
    v.split('"').next()
}

fn number_of(json: &str, key: &str) -> Option<usize> {
    let v = value_of(json, key)?;
    v.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

fn apply_table(
    model: &Model,
    half: usize,
    table: &str,
    colour: &mut [Option<bool>],
) -> Result<(), String> {
    if table.len() != model.q {
        return Err(format!("table length {} != q={}", table.len(), model.q));
    }
    for (lam, ch) in table.bytes().enumerate().skip(2) {
        let bit = match ch {
            b'0' => false,
            b'1' => true,
            _ => return Err(format!("table entry {lam} is not 0/1")),
        };
        let c = model.cls[half * model.q + lam] as usize;
        if colour[c].is_some_and(|old| old != bit) {
            return Err(format!("colouring is not orbit invariant at lambda={lam}"));
        }
        colour[c] = Some(bit);
    }
    Ok(())
}

/// Returns the model and the classes of colour 1.
pub fn parse(json: &str) -> Result<(Model, Mask), String> {
    let q = number_of(json, "q").ok_or("missing q")?;
    let group = Group::parse(string_of(json, "group").unwrap_or("pgl"))?;
    let model = Model::new(q, group)?;
    let mut colour = vec![None; model.m];
    let table = string_of(json, "table").ok_or("missing table")?;
    apply_table(&model, 1, table, &mut colour)?;
    if group == Group::Psl {
        let ns = string_of(json, "table_ns").ok_or("missing table_ns")?;
        apply_table(&model, 0, ns, &mut colour)?;
    }
    let mut ones = Mask::default();
    for (c, v) in colour.iter().enumerate() {
        if v.ok_or_else(|| format!("class {c} uncoloured"))? {
            ones.set(c);
        }
    }
    Ok((model, ones))
}

pub fn render(model: &Model, ones: &Mask) -> String {
    let table = |half: usize| -> String {
        (0..model.q)
            .map(|lam| {
                let one = lam >= 2 && ones.has(model.cls[half * model.q + lam] as usize);
                if one {
                    '1'
                } else {
                    '0'
                }
            })
            .collect()
    };
    let ns = match model.group {
        Group::Pgl => String::new(),
        Group::Psl => format!(",\n \"table_ns\": \"{}\"", table(0)),
    };
    format!(
        "{{\n \"q\": {},\n \"group\": \"{}\",\n \"points\": {},\n \"sizes\": [5, 7],\n \"classes\": {},\n \"classes_in_colour_1\": {},\n \"table\": \"{}\"{ns}\n}}\n",
        model.q,
        model.group.name(),
        model.q + 1,
        model.m,
        ones.count(),
        table(1),
    )
}
