/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilChart
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.PairBind
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.TabScalars

/-!
# Triple rows under the cosine ceilings

The rows of the ladder files with `upper_cos` are at most their bounds only where every cosine is
also at most its ceiling `κ_rs`; on the whole linear cap `b + w u + w' u'` some exceed them. The caps
of the statement are at most `capK b w κ = min (capA b w) κ`, so the ceilings are free:

* `TripleBoundK`: a triple row at most `L` on the statement's domain (`a + b + d ≤ 1`) under the
  ceilings;
* `TriplesK`: the named input of a file, every triple row bounded in this sense, for every system
  with the file's mark bounds and class sizes; `triplesK_of_charts`: from the box charts
  `CeilChart.TripleChartsK`;
* `rowsBoundedM_ofBK`: `RowsBounded` on the caps `capK` from the pair charts and `TripleBoundK`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder.TripleK

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ladder.PairBind D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.T2a
open scoped Classical

/-- **The bound of a triple row on the statement's domain under the ceilings.** -/
def TripleBoundK (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X Y Z a b d, 0 ≤ a → a ≤ h0 → 0 ≤ b → b ≤ h1 → 0 ≤ d → d ≤ h2 → a + b + d ≤ 1 →
    -1 ≤ X → X ≤ b01 + w01 * a + w10 * b → -1 ≤ Y → Y ≤ b02 + w02 * a + w20 * d →
    -1 ≤ Z → Z ≤ b12 + w12 * b + w21 * d →
    0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2 → X ≤ κ01 → Y ≤ κ02 → Z ≤ κ12 →
    R X Y Z a b d ≤ L

/-- The bound without ceilings is stronger. -/
theorem TripleBoundK.of_tripleBound
    {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) :
    TripleBoundK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L R :=
  fun X Y Z a b d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg _ _ _ =>
    H X Y Z a b d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg

/-- **Named input: the triple rows of a file with ceilings `κ`.** -/
def TriplesK (T : FileTab 2) (ubar : Fin 2 → ℚ) (upT : List ℤ) (b w κ : Fin 2 → Fin 2 → ℚ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), (∀ r, S.h r = ubar r) →
    (∀ r, ncl S.cls r = (T.n.getD r 0 : ℝ)) → ∀ t ∈ T.md.ts,
      TripleBoundK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
        (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
        (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (κ t.1 t.2.1 : ℝ) (κ t.1 t.2.2 : ℝ)
        (κ t.2.1 t.2.2 : ℝ) (FileTab.boundOf T.ts upT t) (rowT S T.fd T.md t)

/-- `TriplesK` from the box charts under the ceilings, in the form in which `gen_triples.py` states
them (`Tri.triples`). -/
theorem triplesK_of_charts {T : FileTab 2} {ubar : Fin 2 → ℚ} {upT : List ℤ}
    {b w κ : Fin 2 → Fin 2 → ℚ}
    (H : ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), (∀ r, S.h r = (ubar r : ℝ)) →
      (∀ r, ncl S.cls r = (T.n.getD r 0 : ℝ)) → ∀ t ∈ T.md.ts,
      CeilChart.TripleChartsK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
        (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ)
        (w t.2.2 t.1 : ℝ) (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (κ t.1 t.2.1 : ℝ)
        (κ t.1 t.2.2 : ℝ) (κ t.2.1 t.2.2 : ℝ)
        (((((T.ts.zip upT).lookup t).getD 0 : ℤ) : ℚ) : ℝ) (rowT S T.fd T.md t)) :
    TriplesK T ubar upT b w κ := fun S hh hn t ht => by
  have h := H S hh hn t ht
  rw [Rat.cast_intCast] at h
  intro X Y Z a b' d a0 a1 b0 b1 d0 d1 _ X0 X1 Y0 Y1 Z0 Z1 hg Xκ Yκ Zκ
  refine CeilChart.tripleBoundK_rowT T S t h a0 a1 b0 b1 d0 d1 X0 X1 Xκ Y0 Y1 Yκ Z0 Z1 Zκ ?_
  simpa [Charts.gram] using hg

/-- **`RowsBounded` on the caps `capK`**: the pair rows from their `u v` charts, the triple rows
bounded under the ceilings `κ`. -/
theorem rowsBoundedM_ofBK {C ι : Type} [Fintype C] [Fintype ι] (S : System C ι) (D : FormDataM C)
    (M : MoveData C) (b w κ : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hfl : ∀ t p, AffP (M.flow t p))
    (hP : ∀ p ∈ M.ps, PairChartsUVK (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (κ p.1 p.2) (Lp p) (rowPM S D M p))
    (hT : ∀ t ∈ M.ts, TripleBoundK (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1) (b t.1 t.2.2)
      (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2)
      (w t.2.2 t.2.1) (κ t.1 t.2.1) (κ t.1 t.2.2) (κ t.2.1 t.2.2) (Lt t) (rowT S D.fd M t)) :
    RowsBounded (pairRowsG S (D.G2M S) M (pairD S.h (capK b w κ)) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h (capK b w κ)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B1, B2, W, hR⟩ := BilP.add (mainP_bilP S (D.G2M S) (D.G2M_bilP S) p.1 p.2)
      (BilP.of_affP (movP_affP M hfl p))
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -, hy0, hy1⟩ := hd
    exact pair_le_uvK _ _ _ _ _ _ _ (rowPM S D M p) A B1 B2 W hR (hP p hp) _ _ _ ha0 ha1 hb0
      hb1 hy0 (hy1.trans (min_le_left _ _)) (hy1.trans (min_le_right _ _))
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨d0, d1⟩, hs, ⟨X0, X1⟩, ⟨Y0, Y1⟩, ⟨Z0, Z1⟩, hg⟩ := hd
    exact hT t ht _ _ _ _ _ _ a0 a1 b0 b1 d0 d1 hs X0 (X1.trans (min_le_left _ _)) Y0
      (Y1.trans (min_le_left _ _)) Z0 (Z1.trans (min_le_left _ _)) hg (X1.trans (min_le_right _ _))
      (Y1.trans (min_le_right _ _)) (Z1.trans (min_le_right _ _))

end D4Packing.CasePairs.Ladder.TripleK
