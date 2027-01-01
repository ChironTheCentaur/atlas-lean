/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Cancel

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the identity (4.3)

The rows of a certificate given by data (`FormData`, `MoveData`) are `mainP + movP` and
`mainT + movT`; `rowIdentity_of` proves `RowIdentity` for them from conditions that do not
mention the points: the weight conditions of the types, the side and edge conditions of the moved
terms, and the one-point conditions `c + λ = Σ_q n_q G1(q, 0)` and
`(ν_q − μ_q)/n_q = G1(q, 1) − G1(q, 0) + λ`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The pair rows of a certificate given by data, with sets `Dp` and bounds `Lp`. -/
noncomputable def pairRows (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ) : List (PairRow C) :=
  M.ps.map fun p => ⟨p.1, p.2, fun y a b => mainP S (fd.G2 S) p.1 p.2 y a b + M.movP p y a b,
    Dp p, Lp p⟩

/-- The triple rows of a certificate given by data, with sets `Dt` and bounds `Lt`. -/
noncomputable def tripleRows (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) :
    List (TripleRow C) :=
  M.ts.map fun t => ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
    mainT S (fd.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩

omit [Fintype C] in
theorem ucl_eq_zero (cls : ι → C) (u : ι → ℝ) (q : C) (h : ncl cls q = 0) : ucl cls u q = 0 := by
  unfold ncl at h
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> norm_num).mp h
  unfold ucl
  refine sum_eq_zero fun i hi => ?_
  have := hz i hi
  split_ifs at this ⊢ with hc
  · norm_num at this
  · rfl

/-- **The identity (4.3)** for a certificate given by data. -/
theorem rowIdentity_of (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fd.G1 S q 0)
    (hS : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fd.G1 S q 1 - fd.G1 S q 0 + M.lam) :
    D4Packing.MarkedExplicit.RowIdentity S (fd.ups S) c (pairRows S fd M Dp Lp)
      (tripleRows S fd M Dt Lt) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun x u hx hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    exact hP p hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    exact hT t ht
  obtain ⟨_, hu1⟩ := hu
  rw [fd.ups_eq S hpos x hx u hu1]
  unfold pairRows tripleRows
  rw [List.map_map, List.map_map]
  have eP : ∀ p : C × C, S.pairMean ⟨p.1, p.2, fun y a b => mainP S (fd.G2 S) p.1 p.2 y a b
      + M.movP p y a b, Dp p, Lp p⟩ x u = meanP S (mainP S (fd.G2 S) p.1 p.2) p.1 p.2 x u
        + meanP S (M.movP p) p.1 p.2 x u := fun p => meanP_add S _ _ _ _ x u
  have eT : ∀ t : C × C × C, S.tripleMean ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
      mainT S (fd.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩ x u =
        meanT S (mainT S (fd.G3 S) t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 x u
        + meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u := fun t => meanT_add S _ _ _ _ _ x u
  simp only [Function.comp_def]
  rw [List.map_congr_left fun p _ => eP p, List.map_congr_left fun t _ => eT t, list_sum_add,
    list_sum_add, sum_meanP_main S (fd.G2 S) M.ps hWP x u, sum_meanT_main S (fd.G3 S) M.ts hWT x u]
  have hmov := moved_total M S x u hP hT hside hW hu1
  have hG1 : ∑ i, fd.G1 S (S.cls i) (u i) = ∑ q, ncl S.cls q * fd.G1 S q 0
      + ∑ q, ucl S.cls u q * (fd.G1 S q 1 - fd.G1 S q 0) := by
    simp_rw [fd.G1_affine S _ (u _)]
    rw [sum_add_distrib, sum_cls S.cls (fun q => fd.G1 S q 0),
      sum_cls_u S.cls u (fun q => fd.G1 S q 1 - fd.G1 S q 0)]
  have hq : ∀ q, (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
      ucl S.cls u q * (fd.G1 S q 1 - fd.G1 S q 0) + M.lam * ucl S.cls u q := by
    intro q
    by_cases hn : ncl S.cls q = 0
    · rw [ucl_eq_zero S.cls u q hn]; simp
    · have e : (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
          (shC M q - mgC M q) / ncl S.cls q * ucl S.cls u q := by ring
      rw [e, hS q hn]
      ring
  rw [sum_congr rfl fun q _ => hq q, sum_add_distrib, ← mul_sum, sum_ucl, hu1] at hmov
  linear_combination hG1 - hmov - hc

end D4Packing.MarkedBridge
