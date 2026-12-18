/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Cert.Lo
public import MathlibExt.Geometry.JaswalSlices.Cert.Hi
public import MathlibExt.Geometry.JaswalSlices.Cert.Top
public import MathlibExt.Geometry.JaswalSlices.Cert.ProgWeights

/-!
# Statement pins of the BB4-R3 results

Each `example` restates a result in the form of the corresponding field of Jaswal's
`SliceCoeffCheck` (or the lemma it rests on) and is closed by the theorem itself, so a change of
statement fails to compile here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Geometry.JaswalSlices.Pins

open MathlibExt.Geometry.JaswalSlices D4Packing.Capture.Files D4Packing.SlicePolynomials

example {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : (M.map (Rat.cast : ℚ → ℝ)).PosDef) :
    DomTest M := domTest_of_posDef M hM

example {allowed xs : List (MvPolynomial (Fin 6) ℚ)} {w E : SPoly} {g : MvPolynomial (Fin 6) ℚ}
    {c : ℚ} (hc : 0 ≤ c) (hE : pev E xs = g) (hg : g ∈ allowed)
    (hn : normS w = normS (scaleS c E)) : WeightOK allowed (pev w xs) :=
  weightOK_of_normS hc hE hg hn

example : refS4.map (pev · xs4) = allowed4 := map_refS4
example : refS3.map (pev · xs3) = allowed3 := map_refS3

example (p : Prog) (hp : p.mults.map (fun m => (m.fam, m.parts.map Prod.fst)) = progWeights) :
    ∀ m ∈ p.mults, m.fam = 1 → ∀ wv ∈ m.parts, WeightOK allowed1 (pevP1 wv.1) := w1_of p hp
example (p : Prog) (hp : p.mults.map (fun m => (m.fam, m.parts.map Prod.fst)) = progWeights) :
    ∀ m ∈ p.mults, m.fam = 3 → ∀ wv ∈ m.parts, WeightOK allowed3 (pevP3 wv.1) := w3_of p hp
example (p : Prog) (hp : p.mults.map (fun m => (m.fam, m.parts.map Prod.fst)) = progWeights) :
    ∀ m ∈ p.mults, m.fam = 4 → ∀ wv ∈ m.parts, WeightOK allowed4 (pevP4 wv.1) := w4_of p hp

example : Lo.cert.cells = cellsStd := Lo.cert_cells
example : 0 ≤ Lo.cert.lamW := Lo.cert_lam
example : 0 ≤ Hi.cert.lamW := Hi.cert_lam
example : 0 ≤ Top.cert.lamW := Top.cert_lam
example : Lo.cert.lo + Lo.cert.hi = 17 / 5 := Lo.cert_phi
example : Hi.cert.vcert ≤ 25 / 2 := Hi.cert_vcert
example : Top.cert.vcert ≤ 150 := Top.cert_vcert
example : Hi.cert.cells = cellsStd := Hi.cert_cells
example : Top.cert.cells = cellsStd := Top.cert_cells
example : BlockPD (Lo.cert.block "irrep 0 0") 10 := Lo.cert_trivPD
example : ∀ ci, 1 ≤ ci → ci ≤ 4 → BlockPD (Top.cert.block s!"pair {ci} 1") 9 ∧
    BlockPD (Top.cert.block s!"pair {ci} 2") 8 := Top.cert_pairPD
example : ∀ l ∈ lamS, BlockPD (Hi.cert.block s!"irrep {l.1} {l.2}") (lenL l) := Hi.cert_kerPD
example (p : Prog) (hp : multShape p = progShape) : ∀ m ∈ p.mults, ∀ wv ∈ m.parts,
    wv.2.length = (Lo.cert.block m.name).size ∧
      BlockPD (Lo.cert.block m.name) (Lo.cert.block m.name).size := Lo.cert_multPD p hp

end MathlibExtTest.Geometry.JaswalSlices.Pins
