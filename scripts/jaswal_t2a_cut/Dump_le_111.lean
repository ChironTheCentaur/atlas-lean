/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_20_le.CutTab
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Cut.L111

/-! Dump (not part of the library; F27_20_le / MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Cut.L111 / D4Packing.CasePairs.T2aCut.L111 / 3 substituted by the driver):
for every cut chart (F, J) and every cell of it, for one triple type of a T2a file, the 13 pieces
`rowPiecesC tab ubar t L b w J cell` as `QE` in prefix form (tokens `Q num den`, `V i`, `A`, `M`),
the shape data of `evalFEx1 P 0 (qeFEx P piece)` (ks, d0, d1, d2, abs value), the cosines
`chartXC b w J cell` as `QE`, and whether every constant encodes along `P` (`qeOKF`). -/

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.F27_20_le PackedBernstein.Hom
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FExCut D4Packing.CasePairs.T2a.FastHom

open D4Packing.CasePairs.T2a.Triples.F27_20_le
def PP : List ℕ := CutTab.P
def I2 : ℕ := 2

partial def pre : QE → List String → List String
  | .q r, acc => s!"Q {r.num} {r.den}" :: acc
  | .v i, acc => s!"V {i}" :: acc
  | .add a b, acc => "A" :: pre a (pre b acc)
  | .mul a b, acc => "M" :: pre a (pre b acc)

def ex (e : QE) : String := " ".intercalate (pre e [])

def fz (f : Option Bool) : String := match f with | some false => "0" | some true => "h" | none => "m"

def main : IO Unit := do
  let out ← IO.getEnv "DUMP_OUT"
  let only ← IO.getEnv "DUMP_ONLY"
  let lo := ((← IO.getEnv "DUMP_LO").bind String.toNat?).getD 0
  let hi := ((← IO.getEnv "DUMP_HI").bind String.toNat?).getD 1000000
  let gi ← IO.mkRef 0
  let skipM := (← IO.getEnv "DUMP_SKIPMMM").isSome || (← System.FilePath.pathExists "/home/user/w/SKIPMMM")
  let h ← IO.FS.Handle.mk (out.getD "/tmp/dump.tsv") .write
  h.putStrLn s!"P\t{PP}"
  let ts := tab.ts
  let i := 3
  let t := ts[i]!
  let (t0, t1, t2) := t
  let L : ℚ := CutTab.L t
  let b := CutTab.bq t
  let w := CutTab.wq t
  h.putStrLn s!"T\t{t0.val}{t1.val}{t2.val}\t{L}"
  for q in D4Packing.CasePairs.T2aCut.L111.tab do
    let (F, J, cs) := q
    let Jl := (List.range 4).filter fun j => (Fin.ofNat 4 j) ∈ J
    let base := s!"T{t0.val}{t1.val}{t2.val}_{fz (F 0)}{fz (F 1)}{fz (F 2)}_j{if Jl.isEmpty then "n" else String.join (Jl.map toString)}"
    for (cl, k) in cs.zipIdx do
      let cid := s!"{base}_c{k}"
      let g ← gi.get
      gi.set (g + 1)
      if ((only.isNone && lo ≤ g && g < hi) || only == some cid) && !(skipM && (cid.splitOn "_mmm_").length > 1) then
        let ps := CutTab.fpieces t F J cl
        h.putStrLn s!"{cid}\tOK\t0\t{CutTab.fOK t F J cl}"
        for (j, e) in (List.range ps.length).zip ps do
          let A := evalFEx1 PP I2 e
          let (ks, d0, d1, d2) := (A.ks, A.d0, A.d1, A.d2)
          let lf := lift1 PP A ks d0 d1 d2
          let Fb := lf.toNat.log2 + 2
          let fm1 := Fb - 1
          let N := (d0 + 1) * (d1 + 1) * (d2 + 1)
          let s2 := Fb
          let s1 := Fb * (d2 + 1)
          let s0 := Fb * ((d1 + 1) * (d2 + 1))
          let R := evalFExS PP I2 s0 s1 s2 e
          let V := liftS PP s0 s1 s2 R ks d0 d1 d2
          let Q := (V + intShl (repFast N Fb : ℤ) fm1).toNat
          let ds := digsFast Fb 16 N Q
          let fs := fac3Fast d0 d1 d2
          let vs := (ds.zip fs).map fun (d, f) => toString ((f : ℤ) * (d : ℤ) - (f : ℤ) * ((2 ^ fm1 : ℕ) : ℤ))
          h.putStrLn s!"{cid}\tshape\t{j}\t{ks} {d0} {d1} {d2} {Fb} {kf PP ks} {N} {ds.length}"
          h.putStrLn s!"{cid}\tbern\t{j}\t{" ".intercalate vs}"
        for e in [0, 1, 2] do
          h.putStrLn s!"{cid}\tX\t{e}\t{ex (chartXC b w J cl (e : Fin 3))}"
        h.flush
  h.putStrLn s!"END\t{← gi.get}"
  h.flush
