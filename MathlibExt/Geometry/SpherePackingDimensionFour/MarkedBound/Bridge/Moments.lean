/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.MeanData

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

/-!
# The marked-certificate bridge: the mark moments of the deposit and their signs

The mark moments of Lemma 4.6 (lem:moments) as `ClassPoly2`, each with its value in the deposit's
terms and its sign on `𝒰`. `U_r` is the sum of the marks of class `r` (`ucl`), `S_r` the sum of
their squares.

* `classForm c0 β M γ = c0 + Σ_r β_r U_r + Σ_{r,s} M_rs U_r U_s + Σ_r γ_r S_r` (`eval_classForm`):
  every moment below is one.
* `square r c a = c Σ_{r_i = r} (u_i − a)²` (`squares`), nonnegative for `c ≥ 0`.
* `clip r c h = c Σ_{r_i = r} u_i (h − u_i)` (`clips`; `spread` with `k = 0`), nonnegative for
  `c ≥ 0`, `ū_r ≤ h` on a system with `MarksOK`.
* `classSq r c a = c (U_r − a)²` (prices `(1000 U − j)²`, `U²`), nonnegative for `c ≥ 0`.
* `mass M = Σ_{r,s} M_rs U_r U_s`, nonnegative for `M` positive semidefinite.
* `spreadVar r c n = c (n S_r − U_r²)` (`spread` with `k = −1`), nonnegative for `c ≥ 0` when
  class `r` has `n` points (Cauchy–Schwarz).
* `spreadVert r c h k = c ((U_r − k h)² + k h² − S_r)` (`spread` with `k ≥ 1`), nonnegative for
  `c ≥ 0`, `ū_r ≤ h` and any integer `k` (`sum_sq_le_vert`: the sum of squares of marks in `[0, h]`
  with sum `U` is at most `(U − k h)² + k h²`).
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `Σ_r f_r U_r = Σ_i f_{r_i} u_i`. -/
theorem sum_mul_ucl (cls : ι → C) (u : ι → ℝ) (f : C → ℝ) :
    ∑ r, f r * ucl cls u r = ∑ i, f (cls i) * u i := by
  calc ∑ r, f r * ucl cls u r = ∑ r, ucl cls u r * f r := sum_congr rfl fun r _ => mul_comm _ _
    _ = ∑ i, u i * f (cls i) := (sum_cls_u cls u f).symm
    _ = ∑ i, f (cls i) * u i := sum_congr rfl fun i _ => mul_comm _ _

namespace ClassPoly2

variable (S : System C ι)

/-- `c0 + Σ_r β_r U_r + Σ_{r,s} M_rs U_r U_s + Σ_r γ_r S_r`. -/
def classForm (c0 : ℚ) (β : C → ℚ) (M : C → C → ℚ) (γ : C → ℚ) : ClassPoly2 C :=
  ⟨c0, fun _ => 0, β, fun q => M q q + γ q, M⟩

theorem eval_classForm (c0 : ℚ) (β : C → ℚ) (M : C → C → ℚ) (γ : C → ℚ) (u : ι → ℝ) :
    (classForm c0 β M γ).eval S u = (c0 : ℝ) + ∑ r, (β r : ℝ) * ucl S.cls u r
      + ∑ r, ∑ s, (M r s : ℝ) * ucl S.cls u r * ucl S.cls u s
      + ∑ r, (γ r : ℝ) * ucl S.cls (fun i => u i ^ 2) r := by
  unfold classForm eval
  simp only [Rat.cast_zero, zero_add, Rat.cast_add]
  rw [sum_mul_ucl, sum_mul_ucl]
  have hM : ∑ r, ∑ s, (M r s : ℝ) * ucl S.cls u r * ucl S.cls u s =
      ∑ i, ∑ j, (M (S.cls i) (S.cls j) : ℝ) * u i * u j := by
    have e1 : ∀ r, ∑ s, (M r s : ℝ) * ucl S.cls u r * ucl S.cls u s =
        (∑ j, (M r (S.cls j) : ℝ) * u j) * ucl S.cls u r := fun r => by
      have h := sum_mul_ucl S.cls u (fun s => (M r s : ℝ))
      rw [← h, sum_mul]
      exact sum_congr rfl fun s _ => by ring
    have h2 := sum_mul_ucl S.cls u (fun r => ∑ j, (M r (S.cls j) : ℝ) * u j)
    rw [sum_congr rfl fun r _ => e1 r, h2]
    exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [hM, sum_sum_eq_diag_add]
  have e2 : ∀ i, (M (S.cls i) (S.cls i) : ℝ) * u i * u i = (M (S.cls i) (S.cls i) : ℝ) * u i ^ 2 :=
    fun i => by ring
  simp only [e2, add_mul, sum_add_distrib]
  ring

theorem sum_ite_one (r : C) (x : ℚ) (f : C → ℝ) :
    ∑ q, ((if q = r then x else 0 : ℚ) : ℝ) * f q = x * f r := by
  rw [Fintype.sum_eq_single r (fun q hq => by simp [hq])]; simp

theorem sum_ite_two (r : C) (x : ℚ) (f : C → ℝ) :
    ∑ q, ∑ q', ((if q = r ∧ q' = r then x else 0 : ℚ) : ℝ) * f q * f q' = x * f r * f r := by
  rw [Fintype.sum_eq_single r (fun q hq => sum_eq_zero fun q' _ => by simp [hq])]
  rw [Fintype.sum_eq_single r (fun q' hq => by simp [hq])]; simp

/-- `c Σ_{r_i = r} (u_i − a)²`. -/
noncomputable def square (r : C) (c a : ℚ) : ClassPoly2 C :=
  ⟨0, fun q => if q = r then c * a ^ 2 else 0, fun q => if q = r then -2 * c * a else 0,
    fun q => if q = r then c else 0, fun _ _ => 0⟩

theorem eval_square (r : C) (c a : ℚ) (u : ι → ℝ) :
    (square r c a).eval S u = ∑ i, if S.cls i = r then (c : ℝ) * (u i - a) ^ 2 else 0 := by
  unfold square eval sum2
  simp only [Rat.cast_zero, zero_mul, sum_const_zero, add_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> push_cast <;> ring

theorem square_nonneg (r : C) {c : ℚ} (hc : 0 ≤ c) (a : ℚ) (u : ι → ℝ) :
    0 ≤ (square r c a).eval S u := by
  rw [eval_square]
  exact sum_nonneg fun i _ => by
    split_ifs
    · exact mul_nonneg (by exact_mod_cast hc) (sq_nonneg _)
    · exact le_rfl

/-- `c Σ_{r_i = r} u_i (h − u_i)`. -/
noncomputable def clip (r : C) (c h : ℚ) : ClassPoly2 C :=
  ⟨0, fun _ => 0, fun q => if q = r then c * h else 0, fun q => if q = r then -c else 0,
    fun _ _ => 0⟩

theorem eval_clip (r : C) (c h : ℚ) (u : ι → ℝ) :
    (clip r c h).eval S u = ∑ i, if S.cls i = r then (c : ℝ) * (u i * (h - u i)) else 0 := by
  unfold clip eval sum2
  simp only [Rat.cast_zero, zero_mul, sum_const_zero, add_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> push_cast <;> ring

theorem clip_nonneg (hS : S.MarksOK) (r : C) {c h : ℚ} (hc : 0 ≤ c) (hh : S.h r ≤ h) :
    ∀ u ∈ S.U, 0 ≤ (clip r c h).eval S u := by
  intro u hu
  rw [eval_clip]
  refine sum_nonneg fun i _ => ?_
  split_ifs with hi
  · have := (hS u hu).1 i
    rw [hi] at this
    exact mul_nonneg (by exact_mod_cast hc) (mul_nonneg this.1 (by linarith [this.2]))
  · exact le_rfl

/-- `c (U_r − a)²`. -/
noncomputable def classSq (r : C) (c a : ℚ) : ClassPoly2 C :=
  classForm (c * a ^ 2) (fun q => if q = r then -2 * c * a else 0)
    (fun q q' => if q = r ∧ q' = r then c else 0) (fun _ => 0)

theorem eval_classSq (r : C) (c a : ℚ) (u : ι → ℝ) :
    (classSq r c a).eval S u = (c : ℝ) * (ucl S.cls u r - a) ^ 2 := by
  unfold classSq
  rw [eval_classForm]
  rw [sum_ite_one, sum_ite_two]
  simp only [Rat.cast_zero, zero_mul, sum_const_zero, add_zero]
  push_cast; ring

theorem classSq_nonneg (r : C) {c : ℚ} (hc : 0 ≤ c) (a : ℚ) (u : ι → ℝ) :
    0 ≤ (classSq r c a).eval S u := by
  rw [eval_classSq]; exact mul_nonneg (by exact_mod_cast hc) (sq_nonneg _)

/-- `Σ_{r,s} M_rs U_r U_s`. -/
def mass (M : C → C → ℚ) : ClassPoly2 C := classForm 0 (fun _ => 0) M (fun _ => 0)

theorem eval_mass (M : C → C → ℚ) (u : ι → ℝ) :
    (mass M).eval S u = ∑ r, ∑ s, (M r s : ℝ) * ucl S.cls u r * ucl S.cls u s := by
  unfold mass; rw [eval_classForm]; simp

theorem mass_nonneg (M : C → C → ℚ) (hM : (Matrix.of fun r s => (M r s : ℝ)).PosSemidef)
    (u : ι → ℝ) : 0 ≤ (mass M).eval S u := by
  rw [eval_mass]
  have := hM.dotProduct_mulVec_nonneg (fun r => ucl S.cls u r)
  simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, mul_sum] at this
  convert this using 2 with r _
  exact sum_congr rfl fun s _ => by ring

/-- `c (n S_r − U_r²)`. -/
noncomputable def spreadVar (r : C) (c n : ℚ) : ClassPoly2 C :=
  classForm 0 (fun _ => 0) (fun q q' => if q = r ∧ q' = r then -c else 0)
    (fun q => if q = r then c * n else 0)

theorem eval_spreadVar (r : C) (c n : ℚ) (u : ι → ℝ) :
    (spreadVar r c n).eval S u =
      (c : ℝ) * (n * ucl S.cls (fun i => u i ^ 2) r - ucl S.cls u r ^ 2) := by
  unfold spreadVar
  rw [eval_classForm]
  rw [sum_ite_two, sum_ite_one]
  simp only [Rat.cast_zero, zero_mul, sum_const_zero, add_zero]
  push_cast; ring

theorem spreadVar_nonneg (r : C) {c n : ℚ} (hc : 0 ≤ c) (hn : (n : ℝ) = ncl S.cls r)
    (u : ι → ℝ) : 0 ≤ (spreadVar r c n).eval S u := by
  rw [eval_spreadVar, hn]
  refine mul_nonneg (by exact_mod_cast hc) (sub_nonneg.mpr ?_)
  have e1 : ucl S.cls u r = ∑ i ∈ univ.filter (fun i => S.cls i = r), u i := by
    unfold ucl; rw [sum_filter]
  have e2 : ucl S.cls (fun i => u i ^ 2) r = ∑ i ∈ univ.filter (fun i => S.cls i = r), u i ^ 2 := by
    unfold ucl; rw [sum_filter]
  have e3 : ncl S.cls r = ((univ.filter (fun i => S.cls i = r)).card : ℝ) := by
    unfold ncl; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [e1, e2, e3]
  exact sq_sum_le_card_mul_sum_sq

/-- Marks in `[0, h]` with sum `U`: `Σ u_i (h − u_i) ≥ (U − k h)((k + 1) h − U)` for every integer
`k`. -/
theorem vert_le_sum (h : ℝ) (u : ι → ℝ) (t : Finset ι) :
    (∀ i ∈ t, 0 ≤ u i ∧ u i ≤ h) → ∀ k : ℤ,
      ((∑ i ∈ t, u i) - k * h) * ((k + 1) * h - ∑ i ∈ t, u i) ≤ ∑ i ∈ t, u i * (h - u i) := by
  induction t using Finset.induction_on with
  | empty =>
    intro _ k
    have hk : (0 : ℤ) ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with hk | hk
      · positivity
      · nlinarith
    have hk' : (0 : ℝ) ≤ k * (k + 1) := by exact_mod_cast hk
    simp only [sum_empty, zero_sub, sub_zero]
    nlinarith [mul_nonneg hk' (sq_nonneg h)]
  | insert a t ha ih =>
    intro hu k
    have hu' : ∀ i ∈ t, 0 ≤ u i ∧ u i ≤ h := fun i hi => hu i (mem_insert_of_mem hi)
    have ha' := hu a (mem_insert_self a t)
    have h1 := ih hu' k
    have h2 := ih hu' (k - 1)
    push_cast at h2
    rw [sum_insert ha, sum_insert ha]
    rcases le_total 0 ((∑ i ∈ t, u i) - k * h) with hθ | hθ
    · nlinarith [mul_nonneg hθ ha'.1]
    · nlinarith [mul_nonneg (neg_nonneg.mpr hθ) (sub_nonneg.mpr ha'.2)]

/-- Marks in `[0, h]` with sum `U`: `Σ u_i² ≤ (U − k h)² + k h²` for every integer `k`. -/
theorem sum_sq_le_vert (h : ℝ) (u : ι → ℝ) (t : Finset ι) (hu : ∀ i ∈ t, 0 ≤ u i ∧ u i ≤ h)
    (k : ℤ) : ∑ i ∈ t, u i ^ 2 ≤ ((∑ i ∈ t, u i) - k * h) ^ 2 + k * h ^ 2 := by
  have := vert_le_sum h u t hu k
  have e : ∑ i ∈ t, u i * (h - u i) = h * ∑ i ∈ t, u i - ∑ i ∈ t, u i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e] at this
  nlinarith

/-- `c ((U_r − k h)² + k h² − S_r)`. -/
noncomputable def spreadVert (r : C) (c h : ℚ) (k : ℤ) : ClassPoly2 C :=
  classForm (c * (k ^ 2 * h ^ 2 + k * h ^ 2)) (fun q => if q = r then -2 * c * k * h else 0)
    (fun q q' => if q = r ∧ q' = r then c else 0) (fun q => if q = r then -c else 0)

theorem eval_spreadVert (r : C) (c h : ℚ) (k : ℤ) (u : ι → ℝ) :
    (spreadVert r c h k).eval S u = (c : ℝ) * ((ucl S.cls u r - k * h) ^ 2 + k * h ^ 2
      - ucl S.cls (fun i => u i ^ 2) r) := by
  unfold spreadVert
  rw [eval_classForm, sum_ite_one, sum_ite_two, sum_ite_one]
  push_cast; ring

theorem spreadVert_nonneg (hS : S.MarksOK) (r : C) {c h : ℚ} (hc : 0 ≤ c) (hh : S.h r ≤ h)
    (k : ℤ) : ∀ u ∈ S.U, 0 ≤ (spreadVert r c h k).eval S u := by
  intro u hu
  rw [eval_spreadVert]
  refine mul_nonneg (by exact_mod_cast hc) (sub_nonneg.mpr ?_)
  have e1 : ucl S.cls u r = ∑ i ∈ univ.filter (fun i => S.cls i = r), u i := by
    unfold ucl; rw [sum_filter]
  have e2 : ucl S.cls (fun i => u i ^ 2) r = ∑ i ∈ univ.filter (fun i => S.cls i = r), u i ^ 2 := by
    unfold ucl; rw [sum_filter]
  rw [e1, e2]
  refine sum_sq_le_vert _ u _ (fun i hi => ?_) k
  have := (hS u hu).1 i
  rw [(mem_filter.mp hi).2] at this
  exact ⟨this.1, this.2.trans (by exact_mod_cast hh)⟩

end ClassPoly2

end D4Packing.MarkedBridge
