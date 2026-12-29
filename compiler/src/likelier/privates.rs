//! The private names (`#x`) of classes, as names of properties.
//!
//! Evaluating a class makes a symbol for each of its private fields and
//! accessors (`NewPrivateName`), and one for the brand of its private methods. It
//! stores them in environment slots of the class's scope, which nothing else
//! writes. An access gets the symbol from there and uses it as the key.
//!
//! The analysis gives each of these slots a name, so a private field has a place
//! in the layouts and claims like any other. A name stands for one symbol: the one
//! that the snapshot has, or else the one of the class evaluation that compiled
//! code meets first. Compiled code compares the symbol in the environment with it
//! (`check.private`), so a wrong guess can't change what it does.

use super::initializers::{each_op, env_binding, u32_at};
use crate::bytecode::JSOp;
use crate::ids::{NameId, Names};
use crate::source::{Source, SourceObject, SourceObjectId};
use rustc_hash::FxHashMap as HashMap;
use std::collections::BTreeMap;

/// A private name.
#[derive(Clone, Copy, Debug)]
pub struct PrivateName {
    /// The environment slot that holds the symbol.
    pub slot: u32,
    /// The first name of the scope. One class evaluation makes the symbols of a
    /// scope, so if the slot of this name holds its symbol, so do the others.
    pub leader: NameId,
    /// The position among all private names.
    pub index: u32,
    /// The address of the symbol, if the snapshot has it.
    pub symbol: Option<u32>,
}

#[derive(Clone, Default)]
pub struct PrivateNames {
    bindings: HashMap<(SourceObjectId, u32), NameId>,
    names: BTreeMap<NameId, PrivateName>,
    symbols: HashMap<u32, NameId>,
}

impl PrivateNames {
    /// The private name in environment slot `slot` of `scope`.
    pub fn of_binding(&self, scope: SourceObjectId, slot: u32) -> Option<NameId> {
        self.bindings.get(&(scope, slot)).copied()
    }

    pub fn get(&self, name: NameId) -> Option<&PrivateName> {
        self.names.get(&name)
    }

    pub fn iter(&self) -> impl Iterator<Item = (NameId, &PrivateName)> {
        self.names.iter().map(|(&n, p)| (n, p))
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// The name that stands for the symbol at `addr` in the snapshot.
    pub fn of_symbol(&self, addr: u32) -> Option<NameId> {
        self.symbols.get(&addr).copied()
    }
}

/// Finds the private names of every class in `source`. Leaves out the scopes of
/// classes that the snapshot has more than one evaluation of.
pub fn collect(source: &Source, names: &mut Names) -> PrivateNames {
    let mut scopes: BTreeMap<SourceObjectId, BTreeMap<u32, String>> = BTreeMap::new();
    for (_, obj) in source.objects() {
        let SourceObject::Script(script) = obj else { continue };
        let mut made = None;
        each_op(script, |pc, op, bytes| match op {
            JSOp::NewPrivateName => made = Some(u32_at(bytes, 1)),
            JSOp::InitAliasedLexical => {
                let Some(name) = made.take() else { return };
                let Some((scope, slot)) = env_binding(source, script, pc, bytes) else { return };
                let text = match script.gcthings.get(name as usize) {
                    Some(&g) if !g.is_other() => match source.object(g) {
                        SourceObject::String(s) => s.to_string(),
                        _ => String::new(),
                    },
                    _ => String::new(),
                };
                scopes.entry(scope).or_default().insert(slot, text);
            }
            _ => made = None,
        });
    }
    let mut out = PrivateNames::default();
    let prefix = unused_prefix(source);
    for (scope, slots) in scopes {
        let SourceObject::Scope(data) = source.object(scope) else { continue };
        let symbols: Option<Vec<Option<u32>>> = slots
            .keys()
            .map(|&slot| match data.env_slot_values.iter().find(|&&(s, _)| s == slot) {
                None => (!data.has_live_env).then_some(None),
                Some(&(_, v)) => match source.object(v) {
                    SourceObject::Symbol(addr) => Some(Some(*addr)),
                    _ => None,
                },
            })
            .collect();
        let Some(symbols) = symbols else { continue };
        let known = symbols.iter().all(Option::is_some);
        let mut leader = None;
        for ((slot, text), symbol) in slots.into_iter().zip(symbols) {
            let index = u32::try_from(out.names.len()).unwrap();
            let name = names.intern_str(&format!("{prefix}{index}{text}"));
            let leader = *leader.get_or_insert(name);
            let symbol = symbol.filter(|_| known);
            out.bindings.insert((scope, slot), name);
            out.symbols.extend(symbol.map(|addr| (addr, name)));
            out.names.insert(
                name,
                PrivateName {
                    slot,
                    leader,
                    index,
                    symbol,
                },
            );
        }
    }
    out
}

/// A prefix that no string of `source` starts with, so that the name of a private
/// name is never that of a property.
fn unused_prefix(source: &Source) -> String {
    (0u32..)
        .map(|i| format!("\0private{i}:"))
        .find(|p| {
            let p: Vec<u16> = p.encode_utf16().collect();
            !source.objects().any(|(_, o)| matches!(o, SourceObject::String(s) if s.chars().starts_with(&p)))
        })
        .unwrap()
}
