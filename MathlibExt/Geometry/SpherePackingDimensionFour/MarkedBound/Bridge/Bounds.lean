/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Domains
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Affine
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Charts

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the row bounds from the charts

With the affine caps `capA b w r s u u' = b_rs + w_rs u + w_sr u'` (the middle term of `capGen`),
`RowsBounded` for the rows of a certificate given by data follows from the chart conditions
`PairCharts` of every pair row and `TripleCharts` of every triple row.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit Charts
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The affine caps `b_rs + w_rs u + w_sr u'`. -/
def capA (b w : C → C → ℝ) (r s : C) (u u' : ℝ) : ℝ := b r s + w r s * u + w s r * u'

/-- The pair row of type `p`. -/
noncomputable def rowP (S : System C ι) (fd : FormData C) (M : MoveData C) (p : C × C) :
    ℝ → ℝ → ℝ → ℝ := fun y a b => mainP S (fd.G2 S) p.1 p.2 y a b + M.movP p y a b

/-- The triple row of type `t`. -/
noncomputable def rowT (S : System C ι) (fd : FormData C) (M : MoveData C) (t : C × C × C) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y Z A B D =>
  mainT S (fd.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D

omit [Fintype C] in
/-- **The row bounds from the charts.** -/
theorem rowsBounded_of (S : System C ι) (fd : FormData C) (M : MoveData C) (b w : C → C → ℝ)
    (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (hfl : ∀ t p, AffP (M.flow t p))
    (hP : ∀ p ∈ M.ps, PairCharts (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1) (Lp p)
      (rowP S fd M p))
    (hT : ∀ t ∈ M.ts, TripleCharts (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1) (b t.1 t.2.2)
      (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2)
      (w t.2.2 t.2.1) (Lt t) (rowT S fd M t)) :
    RowsBounded (pairRows S fd M (pairD S.h (capA b w)) Lp)
      (tripleRows S fd M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B1, B2, hR⟩ := AffP.add (mainP_affP S (fd.G2 S) (fd.G2_affP S) p.1 p.2)
      (movP_affP M hfl p)
    obtain ⟨hV, hA, hB⟩ := hP p hp
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -, hy0, hy1⟩ := hd
    exact pair_le _ _ _ _ _ _ (rowP S fd M p) A B1 B2 hR hV hA hB _ _ _ ha0 ha1 hb0 hb1 hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B0, B1, B2, hR⟩ := AffT.add (mainT_affT S (fd.G3 S) (fd.G3_aff S) t.1 t.2.1 t.2.2)
      (movT_affT M S hfl t)
    obtain ⟨ha, hb, hd', -, hX, hY, hZ, hg⟩ := hd
    exact triple_le _ _ _ _ _ _ _ _ _ _ _ _ _ (rowT S fd M t) A B0 B1 B2 hR (hT t ht) _ _ _ _ _ _
      ha hb hd' hX hY hZ hg

end D4Packing.MarkedBridge
