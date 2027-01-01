import Lean
open Lean
/-- `lean --run ImportsOf.lean LIST OUT`: for every .olean path in LIST (one a line), one line `<module>\t<import>` per
import in its header, written to OUT. Reads the header only (`readModuleData`); used by ra_check.sh to find what the
staged oleans import from outside the staged set. -/
def main (args : List String) : IO UInt32 := do
  let [lst, out] := args | IO.eprintln "usage: ImportsOf LIST OUT"; return 2
  let h ← IO.FS.Handle.mk out .write
  let mut n := 0
  for p in (← IO.FS.lines lst) do
    if p.isEmpty then continue
    let (md, r) ← readModuleData p
    for i in md.imports do h.putStrLn s!"{p}\t{i.module}\t{if i.importAll then "all" else "-"}\t{if i.isMeta then "meta" else "-"}"
    let _ := r
    n := n + 1
  IO.println s!"IMPORTS_READ {n}"
  return 0
