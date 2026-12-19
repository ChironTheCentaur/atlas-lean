import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Data.F27_25
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx

/-! Probe (not part of the library): writes, for every triple chart of 27-25, the 13 pieces
`(rowPieces tab ubar t L hA b w F J).map (QE.toEx P)` and the chart cosines `chartX` as `Ex`, in
prefix form, to the file named by `DUMP_OUT`. The generator reads this, so the expressions it binds
are exactly Lean's. Line: `cid<TAB>kind<TAB>index<TAB>prefix`; tokens `C n k1,k2,..` `V i` `A` `M`. -/

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.Ordinary.F27_25 PackedBernstein.Hom

instance : Inhabited Ex := ⟨.v 0⟩

def P : List ℕ := [(ubar 0).num.natAbs, (ubar 1).num.natAbs, 2, 3, 5, 7, 11, 13]
def E : ℚ := 1000000

partial def pre : Ex → List String → List String
  | .c n ks, acc => s!"C {n} {",".intercalate (ks.map toString)}" :: acc
  | .v i, acc => s!"V {i}" :: acc
  | .add a b, acc => "A" :: pre a (pre b acc)
  | .mul a b, acc => "M" :: pre a (pre b acc)

def ex (e : Ex) : String := " ".intercalate (pre e [])

def fz (f : Option Bool) : String := match f with | some false => "0" | some true => "h" | none => "m"

def opts : List (Option Bool) := [some false, some true, none]

def main : IO Unit := do
  let out ← IO.getEnv "DUMP_OUT"
  let only ← IO.getEnv "DUMP_ONLY"
  let h ← IO.FS.Handle.mk (out.getD "/tmp/dump.tsv") .write
  h.putStrLn s!"P\t{P}"
  let ts := tab.ts
  for i in List.range ts.length do
    let t := ts[i]!
    let (t0, t1, t2) := t
    let L : ℚ := (upT[i]! : ℚ)
    let hv (r : Fin 2) : ℚ := hF[r.val]! / E
    let bv (r s : Fin 2) : ℚ := (bF[r.val]!)[s.val]! / E
    let wv (r s : Fin 2) : ℚ := (wF[r.val]!)[s.val]! / E
    let hA : Fin 3 → ℚ := ![hv t0, hv t1, hv t2]
    let b : Fin 3 → ℚ := ![bv t0 t1, bv t0 t2, bv t1 t2]
    let w := wrow (wv t0 t1) (wv t1 t0) (wv t0 t2) (wv t2 t0) (wv t1 t2) (wv t2 t1)
    for f0 in opts do for f1 in opts do for f2 in opts do
      let F : Fin 3 → Option Bool := ![f0, f1, f2]
      let k := [f0, f1, f2].countP (· == none)
      for Jl in (List.range 3).sublists.filter (·.length == k) do
        let J : Finset (Fin 3) := (Jl.map fun (j : ℕ) => (Fin.ofNat 3 j)).toFinset
        let cid := s!"T{t0.val}{t1.val}{t2.val}_{fz f0}{fz f1}{fz f2}_j{if Jl.isEmpty then "n" else String.join (Jl.map toString)}"
        if only.isNone || only == some cid then
          h.putStrLn s!"{cid}\tL\t0\t{L}"
          let ps := (rowPieces tab ubar t L hA b w F J).map (QE.toEx P)
          for (j, pe) in (List.range ps.length).zip ps do
            h.putStrLn s!"{cid}\tpiece\t{j}\t{ex pe}"
          for e in [0, 1, 2] do
            h.putStrLn s!"{cid}\tX\t{e}\t{ex ((chartX hA b w F J (e : Fin 3)).toEx P)}"
  h.flush
