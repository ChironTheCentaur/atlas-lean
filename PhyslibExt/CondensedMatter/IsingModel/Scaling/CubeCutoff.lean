/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.ScalePairing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF

/-!
# Cutoff functions near the surface of a cube

`cubeCut R s` is a function on `ℤ^d` equal to `1` on the surface `‖x‖_∞ = 4 R` and equal to `0`
at distance more than `s` from it, with first and second lattice differences of order `1 / (s + 1)`
and `1 / (s + 1)²`. It is the difference of two products `∏ prof (x i)`, one equal to `1` in the
cube and one equal to `0` on its surface, where `prof` is a piecewise quadratic profile.

`abs_scaleOp_mul_le` is the product rule: if `ψ` has size `A` and first and second differences of
size `A / R` and `2 A / R²` at `x`, then `(1 - s² Δ) (cubeCut R s · ψ)` has size `(1 + 66 d) A` at
`x`, for all `s ≤ R`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open Finset
open StatMech.Ising.Scaling StatMech.Ising.Infrared.SlidingScale

variable {d : ℕ}

/-! ### The profile -/

/-- `(u₊)²`. -/
noncomputable def posSq (u : ℝ) : ℝ := max 0 u ^ 2

lemma posSq_of_nonpos {u : ℝ} (h : u ≤ 0) : posSq u = 0 := by simp [posSq, max_eq_left h]

lemma posSq_of_nonneg {u : ℝ} (h : 0 ≤ u) : posSq u = u ^ 2 := by rw [posSq, max_eq_right h]

/-- The second difference of `(u₊)²` lies between `0` and `2 h²`. -/
lemma posSq_second_diff (u h : ℝ) (hh : 0 ≤ h) :
    0 ≤ posSq (u + h) + posSq (u - h) - 2 * posSq u ∧
      posSq (u + h) + posSq (u - h) - 2 * posSq u ≤ 2 * h ^ 2 := by
  rcases le_total 0 u with h1 | h1 <;> rcases le_total 0 (u + h) with h2 | h2 <;>
    rcases le_total 0 (u - h) with h3 | h3 <;>
    simp only [posSq_of_nonneg, posSq_of_nonpos, h1, h2, h3] <;> constructor <;> nlinarith

/-- A piecewise quadratic function falling from `1` at `0` to `0` at `1`. -/
noncomputable def bump (u : ℝ) : ℝ :=
  1 - 2 * posSq u + 4 * posSq (u - 1 / 2) - 2 * posSq (u - 1)

lemma bump_of_nonpos {u : ℝ} (h : u ≤ 0) : bump u = 1 := by
  rw [bump, posSq_of_nonpos h, posSq_of_nonpos (by linarith), posSq_of_nonpos (by linarith)]; ring

lemma bump_of_one_le {u : ℝ} (h : 1 ≤ u) : bump u = 0 := by
  rw [bump, posSq_of_nonneg (by linarith), posSq_of_nonneg (by linarith),
    posSq_of_nonneg (by linarith)]; ring

lemma bump_eq_clamp (u : ℝ) :
    bump u = 1 - 2 * min 1 (max 0 u) ^ 2 + 4 * max 0 (min 1 (max 0 u) - 1 / 2) ^ 2 := by
  rcases le_total u 0 with h | h
  · rw [bump_of_nonpos h, max_eq_left h, min_eq_right zero_le_one, max_eq_left (by norm_num)]
    norm_num
  rcases le_total 1 u with h1 | h1
  · rw [bump_of_one_le h1, max_eq_right h, min_eq_left h1, max_eq_right (by norm_num)]
    norm_num
  · rw [bump, posSq_of_nonneg h, posSq_of_nonpos (by linarith : u - 1 ≤ 0), max_eq_right h,
      min_eq_right h1, posSq]
    ring

lemma bump_mem (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 1 := by
  rw [bump_eq_clamp]
  set c := min 1 (max 0 u)
  have h0 : 0 ≤ c := le_min zero_le_one (le_max_left _ _)
  have h1 : c ≤ 1 := min_le_left _ _
  rcases le_total c (1 / 2) with h | h
  · rw [max_eq_left (by linarith)]; constructor <;> nlinarith
  · rw [max_eq_right (by linarith)]; constructor <;> nlinarith

lemma abs_bump_sub_le (u v : ℝ) : |bump u - bump v| ≤ 8 * |u - v| := by
  rw [bump_eq_clamp u, bump_eq_clamp v]
  have hc : |min 1 (max 0 u) - min 1 (max 0 v)| ≤ |u - v| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have hu0 : 0 ≤ min 1 (max 0 u) := le_min zero_le_one (le_max_left _ _)
  have hv0 : 0 ≤ min 1 (max 0 v) := le_min zero_le_one (le_max_left _ _)
  have hu1 : min 1 (max 0 u) ≤ 1 := min_le_left _ _
  have hv1 : min 1 (max 0 v) ≤ 1 := min_le_left _ _
  set c := min 1 (max 0 u)
  set c' := min 1 (max 0 v)
  have ha : |max 0 (c - 1 / 2) - max 0 (c' - 1 / 2)| ≤ |c - c'| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact le_of_eq (by congr 1; ring)
  have a0 : 0 ≤ max 0 (c - 1 / 2) := le_max_left _ _
  have a0' : 0 ≤ max 0 (c' - 1 / 2) := le_max_left _ _
  have a1 : max 0 (c - 1 / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
  have a1' : max 0 (c' - 1 / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
  set a := max 0 (c - 1 / 2)
  set a' := max 0 (c' - 1 / 2)
  have e1 : |c + c'| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have e2 : |a + a'| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have e3 : |c + c'| * |c - c'| ≤ 2 * |u - v| := by gcongr
  have e4 : |a + a'| * |a - a'| ≤ 1 * |u - v| :=
    mul_le_mul e2 (ha.trans hc) (abs_nonneg _) zero_le_one
  calc |1 - 2 * c ^ 2 + 4 * a ^ 2 - (1 - 2 * c' ^ 2 + 4 * a' ^ 2)|
      = |-(2 * ((c + c') * (c - c'))) + 4 * ((a + a') * (a - a'))| := by congr 1; ring
    _ ≤ |-(2 * ((c + c') * (c - c')))| + |4 * ((a + a') * (a - a'))| := abs_add_le _ _
    _ = 2 * (|c + c'| * |c - c'|) + 4 * (|a + a'| * |a - a'|) := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul]; norm_num
    _ ≤ _ := by linarith

lemma abs_bump_second_diff_le (u h : ℝ) (hh : 0 ≤ h) :
    |bump (u + h) + bump (u - h) - 2 * bump u| ≤ 16 * h ^ 2 := by
  obtain ⟨a, b⟩ := posSq_second_diff u h hh
  obtain ⟨a', b'⟩ := posSq_second_diff (u - 1 / 2) h hh
  obtain ⟨a'', b''⟩ := posSq_second_diff (u - 1) h hh
  have e1 : u + h - 1 / 2 = u - 1 / 2 + h := by ring
  have e2 : u - h - 1 / 2 = u - 1 / 2 - h := by ring
  have e3 : u + h - 1 = u - 1 + h := by ring
  have e4 : u - h - 1 = u - 1 - h := by ring
  simp only [bump, e1, e2, e3, e4]
  rw [abs_le]
  constructor <;> nlinarith

/-- The profile on `ℤ`: `1` for `|t| ≤ a` and `0` for `|t| ≥ a + m`. -/
noncomputable def prof (a m : ℕ) (t : ℤ) : ℝ := bump ((|(t : ℝ)| - a) / m)

lemma prof_mem (a m : ℕ) (t : ℤ) : 0 ≤ prof a m t ∧ prof a m t ≤ 1 := bump_mem _

lemma prof_eq_one {a m : ℕ} {t : ℤ} (h : |t| ≤ a) : prof a m t = 1 := by
  refine bump_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ m.cast_nonneg)
  have : ((|t| : ℤ) : ℝ) ≤ a := by exact_mod_cast h
  rw [Int.cast_abs] at this
  linarith

lemma prof_eq_zero {a m : ℕ} (hm : 0 < m) {t : ℤ} (h : (a : ℤ) + m ≤ |t|) : prof a m t = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine bump_of_one_le ((one_le_div hm').mpr ?_)
  have : ((a : ℤ) + m : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at this
  push_cast at this
  linarith

lemma abs_prof_sub_le {a m : ℕ} (hm : 0 < m) (t : ℤ) {δ : ℤ} (hδ : |δ| ≤ 1) :
    |prof a m (t + δ) - prof a m t| ≤ 8 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (abs_bump_sub_le _ _).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hm', mul_div_assoc']
  have h1 : |(|((t + δ : ℤ) : ℝ)| - |(t : ℝ)|)| ≤ 1 := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have : ((t + δ : ℤ) : ℝ) - t = ((δ : ℤ) : ℝ) := by push_cast; ring
    rw [this, ← Int.cast_abs]
    exact_mod_cast hδ
  gcongr
  linarith

lemma abs_prof_second_diff_le {a m : ℕ} (ha : 1 ≤ a) (hm : 0 < m) (t : ℤ) :
    |prof a m (t + 1) + prof a m (t - 1) - 2 * prof a m t| ≤ 16 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ u : ℝ, |bump (u + 1 / m) + bump (u - 1 / m) - 2 * bump u| ≤ 16 / (m : ℝ) ^ 2 :=
    fun u => (abs_bump_second_diff_le u (1 / m) (by positivity)).trans_eq (by field_simp)
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : (t : ℝ) + 1 ≤ 0 := by exact_mod_cast h
    have e1 : prof a m (t + 1) = bump ((|(t : ℝ)| - a) / m - 1 / m) := by
      rw [prof, Int.cast_add, Int.cast_one, abs_of_nonpos h1, abs_of_nonpos (by linarith)]
      congr 1; ring
    have e2 : prof a m (t - 1) = bump ((|(t : ℝ)| - a) / m + 1 / m) := by
      rw [prof, Int.cast_sub, Int.cast_one, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      congr 1; ring
    rw [e1, e2, add_comm (bump _)]
    exact key _
  · rw [prof_eq_one (t := 0 + 1) (by simpa using ha), prof_eq_one (t := 0 - 1) (by simpa using ha),
      prof_eq_one (t := 0) (by simp)]
    norm_num
    positivity
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h
    have e1 : prof a m (t + 1) = bump ((|(t : ℝ)| - a) / m + 1 / m) := by
      rw [prof, Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      congr 1; ring
    have e2 : prof a m (t - 1) = bump ((|(t : ℝ)| - a) / m - 1 / m) := by
      rw [prof, Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      congr 1; ring
    rw [e1, e2]
    exact key _

/-! ### Products over the coordinates -/

/-- `∏ prof (x i)`. -/
noncomputable def cubeProf (a m : ℕ) (x : Fin d → ℤ) : ℝ := ∏ i, prof a m (x i)

lemma prod_add_single (φ : ℤ → ℝ) (x : Fin d → ℤ) (i : Fin d) (δ : ℤ) :
    ∏ j, φ ((x + Pi.single i δ : Fin d → ℤ) j) = φ (x i + δ) * ∏ j ∈ univ.erase i, φ (x j) := by
  rw [← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · refine prod_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]

lemma prod_eq_mul_erase (φ : ℤ → ℝ) (x : Fin d → ℤ) (i : Fin d) :
    ∏ j, φ (x j) = φ (x i) * ∏ j ∈ univ.erase i, φ (x j) :=
  (mul_prod_erase univ _ (mem_univ i)).symm

lemma cubeProf_mem (a m : ℕ) (x : Fin d → ℤ) : 0 ≤ cubeProf a m x ∧ cubeProf a m x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (prof_mem a m _).1,
    prod_le_one₀ (fun _ _ => (prof_mem a m _).1) fun _ _ => (prof_mem a m _).2⟩

lemma prod_erase_mem (a m : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    |∏ j ∈ univ.erase i, prof a m (x j)| ≤ 1 := by
  rw [abs_of_nonneg (prod_nonneg fun _ _ => (prof_mem a m _).1)]
  exact prod_le_one₀ (fun _ _ => (prof_mem a m _).1) fun _ _ => (prof_mem a m _).2

lemma cubeProf_eq_one {a m : ℕ} {x : Fin d → ℤ} (h : ∀ i, |x i| ≤ a) : cubeProf a m x = 1 :=
  prod_eq_one fun i _ => prof_eq_one (h i)

lemma cubeProf_eq_zero {a m : ℕ} (hm : 0 < m) {x : Fin d → ℤ} {i : Fin d}
    (h : (a : ℤ) + m ≤ |x i|) : cubeProf a m x = 0 :=
  prod_eq_zero (mem_univ i) (prof_eq_zero hm h)

lemma abs_cubeProf_sub_le {a m : ℕ} (hm : 0 < m) (x : Fin d → ℤ) (i : Fin d) {δ : ℤ}
    (hδ : |δ| ≤ 1) : |cubeProf a m (x + Pi.single i δ) - cubeProf a m x| ≤ 8 / m := by
  rw [cubeProf, cubeProf, prod_add_single, prod_eq_mul_erase _ x i, ← sub_mul, abs_mul]
  calc _ ≤ 8 / (m : ℝ) * 1 := by
        gcongr
        · exact abs_prof_sub_le hm _ hδ
        · exact prod_erase_mem a m x i
    _ = _ := mul_one _

lemma abs_cubeProf_second_diff_le {a m : ℕ} (ha : 1 ≤ a) (hm : 0 < m) (x : Fin d → ℤ)
    (i : Fin d) : |cubeProf a m (x + Pi.single i 1) + cubeProf a m (x + Pi.single i (-1)) -
      2 * cubeProf a m x| ≤ 16 / (m : ℝ) ^ 2 := by
  rw [cubeProf, cubeProf, cubeProf, prod_add_single, prod_add_single, prod_eq_mul_erase _ x i,
    ← mul_assoc, ← add_mul, ← sub_mul, abs_mul]
  calc _ ≤ 16 / (m : ℝ) ^ 2 * 1 := by
        gcongr
        · exact abs_prof_second_diff_le ha hm _
        · exact prod_erase_mem a m x i
    _ = _ := mul_one _

/-! ### The cutoff -/

/-- `1` on the surface `‖x‖_∞ = 4 R`, `0` at distance more than `s` from it. -/
noncomputable def cubeCut (R s : ℕ) (x : Fin d → ℤ) : ℝ :=
  cubeProf (4 * R) (s + 1) x - cubeProf (4 * R - s - 1) (s + 1) x

lemma cubeCut_eq_one {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ R) {x : Fin d → ℤ}
    (hx : ∀ i, |x i| ≤ 4 * (R : ℤ)) {i : Fin d} (hi : |x i| = 4 * (R : ℤ)) :
    cubeCut R s x = 1 := by
  rw [cubeCut, cubeProf_eq_one fun i => by push_cast; exact hx i,
    cubeProf_eq_zero (Nat.succ_pos s) (i := i) (by rw [hi]; omega), sub_zero]

lemma cubeCut_eq_zero_of_mem {R s : ℕ} {x : Fin d → ℤ} (hx : x ∈ symBox d (4 * R - s - 1)) :
    cubeCut R s x = 0 := by
  rw [mem_symBox] at hx
  rw [cubeCut, cubeProf_eq_one hx, cubeProf_eq_one fun i => (hx i).trans (by omega), sub_self]

lemma cubeCut_eq_zero_of_notMem {R s : ℕ} {x : Fin d → ℤ} (hx : x ∉ symBox d (4 * R + s)) :
    cubeCut R s x = 0 := by
  simp only [mem_symBox, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  rw [cubeCut, cubeProf_eq_zero (Nat.succ_pos s) (i := i) (by push_cast at hi ⊢; omega),
    cubeProf_eq_zero (Nat.succ_pos s) (i := i) (by push_cast at hi ⊢; omega), sub_self]

lemma abs_cubeCut_le (R s : ℕ) (x : Fin d → ℤ) : |cubeCut R s x| ≤ 1 := by
  have h1 := cubeProf_mem (4 * R) (s + 1) x
  have h2 := cubeProf_mem (4 * R - s - 1) (s + 1) x
  rw [cubeCut, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma abs_cubeCut_sub_le (R s : ℕ) (x : Fin d → ℤ) (i : Fin d) {δ : ℤ} (hδ : |δ| ≤ 1) :
    |cubeCut R s (x + Pi.single i δ) - cubeCut R s x| ≤ 16 / ((s : ℝ) + 1) := by
  have h1 := abs_cubeProf_sub_le (a := 4 * R) (Nat.succ_pos s) x i hδ
  have h2 := abs_cubeProf_sub_le (a := 4 * R - s - 1) (Nat.succ_pos s) x i hδ
  rw [cubeCut, cubeCut, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  push_cast; ring

lemma abs_cubeCut_second_diff_le {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ R) (x : Fin d → ℤ)
    (i : Fin d) : |cubeCut R s (x + Pi.single i 1) + cubeCut R s (x + Pi.single i (-1)) -
      2 * cubeCut R s x| ≤ 32 / ((s : ℝ) + 1) ^ 2 := by
  have h1 := abs_cubeProf_second_diff_le (a := 4 * R) (by omega) (Nat.succ_pos s) x i
  have h2 := abs_cubeProf_second_diff_le (a := 4 * R - s - 1) (by omega) (Nat.succ_pos s) x i
  have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
  calc _ = _ := by simp only [cubeCut]; congr 1; ring
    _ ≤ _ := h3
    _ = _ := by push_cast; ring

/-- **The product rule bound** for `(1 - s² Δ) (θ ψ)`. -/
lemma abs_scaleOp_mul_le {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ R) {ψ : (Fin d → ℤ) → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (x : Fin d → ℤ) (h0 : |ψ x| ≤ A)
    (h1 : ∀ i, ∀ δ : ℤ, |δ| ≤ 1 → |ψ (x + Pi.single i δ) - ψ x| ≤ A / R)
    (h2 : ∀ i, |ψ (x + Pi.single i 1) + ψ (x + Pi.single i (-1)) - 2 * ψ x| ≤ 2 * A / R ^ 2) :
    |scaleOp s (fun x => cubeCut R s x * ψ x) x| ≤ (1 + 66 * d) * A := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs' : (s : ℝ) ≤ R := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have key : ∀ i, |(s : ℝ) ^ 2 * (cubeCut R s (x + Pi.single i 1) * ψ (x + Pi.single i 1) +
      cubeCut R s (x - Pi.single i 1) * ψ (x - Pi.single i 1) -
      2 * (cubeCut R s x * ψ x))| ≤ 66 * A := fun i => by
    have e : x - Pi.single i 1 = x + Pi.single i (-1) := by rw [Pi.single_neg, sub_eq_add_neg]
    have a1 := h1 i 1 (by norm_num)
    have a2 := h1 i (-1) (by norm_num)
    have a3 := h2 i
    have b0 := abs_cubeCut_le R s x
    have b1 := abs_cubeCut_sub_le R s x i (δ := 1) (by norm_num)
    have b2 := abs_cubeCut_sub_le R s x i (δ := -1) (by norm_num)
    have b3 := abs_cubeCut_second_diff_le hR hs x i
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 2)]
    set θ := cubeCut R s x
    set θ₁ := cubeCut R s (x + Pi.single i 1)
    set θ₂ := cubeCut R s (x + Pi.single i (-1))
    set p := ψ x
    set p₁ := ψ (x + Pi.single i 1)
    set p₂ := ψ (x + Pi.single i (-1))
    have h3 : |θ₁ * p₁ + θ₂ * p₂ - 2 * (θ * p)| ≤ 1 * (2 * A / R ^ 2) +
        32 / ((s : ℝ) + 1) ^ 2 * A + 16 / ((s : ℝ) + 1) * (A / R) +
        16 / ((s : ℝ) + 1) * (A / R) := by
      calc _ = |θ * (p₁ + p₂ - 2 * p) + (θ₁ + θ₂ - 2 * θ) * p + (θ₁ - θ) * (p₁ - p) +
            (θ₂ - θ) * (p₂ - p)| := by congr 1; ring
        _ ≤ |θ * (p₁ + p₂ - 2 * p)| + |(θ₁ + θ₂ - 2 * θ) * p| + |(θ₁ - θ) * (p₁ - p)| +
            |(θ₂ - θ) * (p₂ - p)| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ _ := by
          simp only [abs_mul]
          gcongr
    have c1 : (s : ℝ) / R ≤ 1 := (div_le_one (by linarith)).mpr hs'
    have c2 : (s : ℝ) / ((s : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have c1' : 0 ≤ (s : ℝ) / R := by positivity
    have c2' : 0 ≤ (s : ℝ) / ((s : ℝ) + 1) := by positivity
    calc _ ≤ (s : ℝ) ^ 2 * (1 * (2 * A / R ^ 2) + 32 / ((s : ℝ) + 1) ^ 2 * A +
          16 / ((s : ℝ) + 1) * (A / R) + 16 / ((s : ℝ) + 1) * (A / R)) := by gcongr
      _ = 2 * A * ((s : ℝ) / R * (s / R)) + 32 * A * (s / ((s : ℝ) + 1) * (s / ((s : ℝ) + 1))) +
          32 * A * (s / R * (s / ((s : ℝ) + 1))) := by field_simp; ring
      _ ≤ 2 * A * 1 + 32 * A * 1 + 32 * A * 1 := by
          gcongr
          · exact (mul_le_mul c1 c1 c1' zero_le_one).trans_eq (one_mul 1)
          · exact (mul_le_mul c2 c2 c2' zero_le_one).trans_eq (one_mul 1)
          · exact (mul_le_mul c1 c2 c2' zero_le_one).trans_eq (one_mul 1)
      _ = _ := by ring
  rw [scaleOp, latLap, mul_sum]
  refine (abs_sub _ _).trans ?_
  have h3 : |cubeCut R s x * ψ x| ≤ A := by
    rw [abs_mul]
    exact (mul_le_mul (abs_cubeCut_le R s x) h0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4 := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => key i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  calc _ ≤ A + d * (66 * A) := add_le_add h3 h4
    _ = _ := by ring

end StatMech.Ising.Scaling.Field
