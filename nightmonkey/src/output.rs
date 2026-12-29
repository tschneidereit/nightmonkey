//! Fixes and checks on the serialized module.

use anyhow::{Context, Result};
use waffle::wasm_encoder::{ConstExpr, ElementSection, Elements, Section, SectionId};
use waffle::wasmparser::{
    BinaryReader, ElementItems, ElementKind, ElementSectionReader, Operator, Parser, Validator,
};

use crate::strip::uleb;

/// Function indices for the table entries from `offset` on.
struct Segment {
    table: u32,
    offset: u32,
    funcs: Vec<u32>,
}

/// Join element segments that fill adjacent table entries. waffle emits a
/// segment for each entry, and engines reject modules with more than 100,000.
pub fn join_elements(wasm: &mut Vec<u8>) -> Result<()> {
    let mut i = 8;
    while i < wasm.len() {
        let start = i;
        let (size, body) = uleb(wasm, start + 1)?;
        i = body + size;
        if wasm[start] != SectionId::Element as u8 {
            continue;
        }
        let bytes = wasm.get(body..i).context("element section runs past end of module")?;
        if let Some(segments) = joined(bytes)? {
            let mut section = ElementSection::new();
            for s in &segments {
                section.active(
                    Some(s.table),
                    &ConstExpr::i32_const(s.offset as i32),
                    Elements::Functions((&s.funcs).into()),
                );
            }
            let mut new = Vec::new();
            section.append_to(&mut new);
            wasm.splice(start..i, new);
        }
        break;
    }
    Ok(())
}

/// Returns the joined segments of an element section, or `None` if it has a
/// segment that isn't a list of functions at a constant offset.
fn joined(section: &[u8]) -> Result<Option<Vec<Segment>>> {
    let mut out: Vec<Segment> = vec![];
    for element in ElementSectionReader::new(BinaryReader::new(section, 0))? {
        let element = element?;
        let (ElementKind::Active { table_index, offset_expr }, ElementItems::Functions(funcs)) =
            (element.kind, element.items)
        else {
            return Ok(None);
        };
        let mut ops = offset_expr.get_operators_reader();
        let (Operator::I32Const { value }, Operator::End) = (ops.read()?, ops.read()?) else {
            return Ok(None);
        };
        let (table, offset) = (table_index.unwrap_or(0), value as u32);
        let funcs = funcs.into_iter().collect::<Result<Vec<u32>, _>>()?;
        match out.last_mut() {
            Some(s) if s.table == table && s.offset as usize + s.funcs.len() == offset as usize => {
                s.funcs.extend(funcs)
            }
            _ => out.push(Segment { table, offset, funcs }),
        }
    }
    Ok(Some(out))
}

/// Validate everything but the instructions of function bodies. This includes
/// the limits that engines set on the numbers and sizes of a module's parts.
pub fn check(wasm: &[u8]) -> Result<()> {
    let mut validator = Validator::new();
    for payload in Parser::new(0).parse_all(wasm) {
        validator.payload(&payload?)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use waffle::wasm_encoder::{
        CodeSection, Function, FunctionSection, Module, RefType, TableSection, TableType, TypeSection,
    };

    /// A module that sets each of the table `entries` to function 0 or 1 with
    /// a separate segment.
    fn module(entries: impl Iterator<Item = u32>) -> Vec<u8> {
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut funcs = FunctionSection::new();
        let mut code = CodeSection::new();
        for _ in 0..2 {
            funcs.function(0);
            let mut f = Function::new([]);
            f.instructions().end();
            code.function(&f);
        }
        let mut tables = TableSection::new();
        tables.table(TableType {
            element_type: RefType::FUNCREF,
            minimum: 200_000,
            maximum: None,
            table64: false,
            shared: false,
        });
        let mut elems = ElementSection::new();
        for e in entries {
            elems.active(Some(0), &ConstExpr::i32_const(e as i32), Elements::Functions((&[e % 2]).into()));
        }
        let mut m = Module::new();
        m.section(&types).section(&funcs).section(&tables).section(&elems).section(&code);
        m.finish()
    }

    /// The table entries that `wasm` sets, and its number of segments.
    fn entries(wasm: &[u8]) -> (Vec<(u32, u32)>, usize) {
        for payload in Parser::new(0).parse_all(wasm) {
            if let waffle::wasmparser::Payload::ElementSection(r) = payload.unwrap() {
                let segments = joined(&wasm[r.range()]).unwrap().unwrap();
                let set = segments.iter().flat_map(|s| (s.offset..).zip(s.funcs.iter().copied()));
                return (set.collect(), r.count() as usize);
            }
        }
        panic!("no element section");
    }

    #[test]
    fn joins_adjacent_segments_only() {
        let mut wasm = module((1..5).chain(7..9).chain([20]));
        let before = entries(&wasm).0;
        join_elements(&mut wasm).unwrap();
        check(&wasm).unwrap();
        assert_eq!(entries(&wasm), (before, 3));
    }

    #[test]
    fn more_table_entries_than_segments_allowed() {
        let mut wasm = module(1..150_000);
        assert!(check(&wasm).is_err());
        join_elements(&mut wasm).unwrap();
        check(&wasm).unwrap();
        assert_eq!(entries(&wasm).1, 1);
    }
}
