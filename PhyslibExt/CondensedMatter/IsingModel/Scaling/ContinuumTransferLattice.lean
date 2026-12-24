/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedBlockBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeReflectionCritical

/-!
# The Rescaled Lattice Field of the Critical Ising Model

First rung (T1) of the continuum transfer in Qiu's Proposition `prop:transfer`
(arXiv:2612.26587, `transfer.tex`). For a test function `f : ℝ^d → ℝ`, the rescaled field of the
critical infinite-volume free state `critFree d` (`β = β_c`, `h = 0`) is

`Φ_n(f) = (n^d χ_n)^{-1/2} ∑_x f(x/n) σ_x`,  `χ_n = ∑_{‖x‖_∞ ≤ n} G(x)`

(Qiu, eq. (norm)). The sum is taken over the box `Q_{A n}`, which loses nothing once `f` vanishes
outside the cube `[-A, A]^d` (`rescaledSum_eq_of_le`).

* `latticeField_add`, `latticeField_smul`, `latticeField_sub`: `Φ_n` is linear in `f`.
* `latticeField_moment_le`: for `d ≥ 3`, `n ≥ 2`, `|f| ≤ M`, every `p > 0`,
  `⟨|Φ_n(f)|^p⟩ ≤ 2 (√(8 (8A+2)^d (2A+1)^d p) M)^p`, uniformly in `n`. This is Qiu's
  hypothesis (blockbound) transported to tests, in the stronger `√p` form.
* `latticeField_sub_moment_le`: the same bound for `Φ_n(f) - Φ_n(g)` with `M ≥ |f - g|`
  (sup-norm Lipschitz control, used for tightness and passage of symmetries).
* `latticeField_sq_ge`: for `0 ≤ f`, `f = 1` on `[-2, 2]^d` and `A ≥ 2`,
  `⟨Φ_n(f)^2⟩ ≥ 2^d`. Every subsequential limit is therefore nonzero.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The rescaled position `x / n ∈ ℝ^d` of a site `x ∈ ℤ^d`. -/
noncomputable def scalePt (n : ℕ) (x : Site d) : Fin d → ℝ := fun i => (x i : ℝ) / n

/-- `f` vanishes outside the cube `[-A, A]^d`. -/
def SupportedIn (A : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ A

/-- The weights `c_x = f(x / n)`. -/
noncomputable def testWeights (n : ℕ) (f : (Fin d → ℝ) → ℝ) : Site d → ℝ :=
  fun x => f (scalePt n x)

/-- The unnormalized rescaled sum `∑_{x ∈ Q_{A n}} f(x / n) σ_x`. -/
noncomputable def rescaledSum (d A n : ℕ) (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) : ℝ :=
  latticeWeighted (symBox d (A * n)) (testWeights n f) ω

/-- The normalization `√(n^d χ_n)`. -/
noncomputable def fieldNorm (d n : ℕ) : ℝ := Real.sqrt ((n : ℝ) ^ d * boxSum (critG d) n)

/-- **The rescaled critical lattice field**
`Φ_n(f) = (n^d χ_n)^{-1/2} ∑_{x ∈ Q_{An}} f(x/n) σ_x`. -/
noncomputable def latticeField (d A n : ℕ) (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) : ℝ :=
  rescaledSum d A n f ω / fieldNorm d n

/-! ## Linearity and basic properties -/

lemma rescaledSum_add (A n : ℕ) (f g : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    rescaledSum d A n (f + g) ω = rescaledSum d A n f ω + rescaledSum d A n g ω := by
  simp only [rescaledSum, latticeWeighted, testWeights, Pi.add_apply, add_mul, sum_add_distrib]

lemma rescaledSum_smul (A n : ℕ) (a : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    rescaledSum d A n (a • f) ω = a * rescaledSum d A n f ω := by
  simp only [rescaledSum, latticeWeighted, testWeights, Pi.smul_apply, smul_eq_mul, mul_sum,
    mul_assoc]

lemma rescaledSum_sub (A n : ℕ) (f g : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    rescaledSum d A n (f - g) ω = rescaledSum d A n f ω - rescaledSum d A n g ω := by
  simp only [rescaledSum, latticeWeighted, testWeights, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem latticeField_add (A n : ℕ) (f g : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (f + g) ω = latticeField d A n f ω + latticeField d A n g ω := by
  simp only [latticeField, rescaledSum_add, add_div]

theorem latticeField_smul (A n : ℕ) (a : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (a • f) ω = a * latticeField d A n f ω := by
  simp only [latticeField, rescaledSum_smul, mul_div_assoc]

theorem latticeField_sub (A n : ℕ) (f g : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (f - g) ω = latticeField d A n f ω - latticeField d A n g ω := by
  simp only [latticeField, rescaledSum_sub, sub_div]

lemma continuous_latticeField (A n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Continuous (latticeField d A n f) :=
  (continuous_latticeWeighted _ _).div_const _

lemma fieldNorm_pos (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) : 0 < fieldNorm d n := by
  unfold fieldNorm
  have : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  exact Real.sqrt_pos.mpr (mul_pos this (critical_boxSum_pos hd n))

/-- The box radius is irrelevant once `f` is supported in `[-A, A]^d`. -/
theorem rescaledSum_eq_of_le {A B n : ℕ} (hAB : A ≤ B) (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : SupportedIn (A : ℝ) f) (ω : ConfigSpace (Site d)) :
    rescaledSum d A n f ω = rescaledSum d B n f ω := by
  unfold rescaledSum latticeWeighted
  refine sum_subset (symBox_mono (Nat.mul_le_mul_right n hAB)) fun x _ hx => ?_
  rw [mem_symBox] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  by_contra hne
  have hfx : f (scalePt n x) ≠ 0 := fun h0 => hne (by simp [testWeights, h0])
  have h1 := hf _ hfx i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [scalePt, abs_div, Nat.abs_cast] at h1
  rw [div_le_iff₀ hnpos] at h1
  have : ((A * n : ℕ) : ℝ) < |(x i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hi
  push_cast at this
  linarith

theorem latticeField_eq_of_le {A B n : ℕ} (hAB : A ≤ B) (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : SupportedIn (A : ℝ) f) (ω : ConfigSpace (Site d)) :
    latticeField d A n f ω = latticeField d B n f ω := by
  simp only [latticeField, rescaledSum_eq_of_le hAB hn hf]

/-! ## The uniform `L^p` bound -/

lemma sum_testWeights_sq_le {A n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) :
    ∑ x ∈ symBox d (A * n), testWeights n f x ^ 2 ≤
      ((2 * A + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  calc ∑ x ∈ symBox d (A * n), testWeights n f x ^ 2
      ≤ ∑ _x ∈ symBox d (A * n), M ^ 2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    _ = ((2 * (A * n) + 1 : ℕ) : ℝ) ^ d * M ^ 2 := by
        rw [sum_const, card_symBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((2 * A + 1 : ℕ) : ℝ) ^ d * (n : ℝ) ^ d * M ^ 2 := by
        rw [← mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) (sq_nonneg _)
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; nlinarith

/-- **Uniform `L^p` bound for the rescaled critical field** (Qiu, eq. (blockbound) for tests).
For `d ≥ 3`, `n ≥ 2`, `|f| ≤ M` and every `p > 0`,
`⟨|Φ_n(f)|^p⟩_{β_c} ≤ 2 (√(8 (8A+2)^d (2A+1)^d p) M)^p`. The constant does not depend on `n`. -/
theorem latticeField_moment_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |latticeField d A n f ω| ^ p ∂(critFree d) ≤
      2 * (Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p) * M)
        ^ p := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set D := fieldNorm d n with hD
  have hDpos : 0 < D := fieldNorm_pos (by omega) (by omega)
  set C : ℝ := ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d
  set E : ℝ := ((2 * A + 1 : ℕ) : ℝ) ^ d
  set χ := boxSum (critG d) n
  have hχ : 0 < χ := critical_boxSum_pos (by omega) n
  have hmom := critical_weighted_moment_le_doubling hd hn (le_refl (A * n))
    (subset_refl (symBox d (A * n))) (testWeights n f) hp
  have hsq := sum_testWeights_sq_le (A := A) (by omega : 1 ≤ n) hM
  -- `√(8 C p χ ∑ c²) ≤ (√(8 C E p) M) D`
  have hkey : Real.sqrt (8 * C * p * χ * ∑ x ∈ symBox d (A * n), testWeights n f x ^ 2) ≤
      Real.sqrt (8 * C * E * p) * M * D := by
    have hY : 0 ≤ Real.sqrt (8 * C * E * p) * M * D := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hY, ?_⟩
    have hD2 : D ^ 2 = (n : ℝ) ^ d * χ := Real.sq_sqrt (by positivity)
    have hS2 : Real.sqrt (8 * C * E * p) ^ 2 = 8 * C * E * p := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, hD2, hS2]
    calc 8 * C * p * χ * ∑ x ∈ symBox d (A * n), testWeights n f x ^ 2
        ≤ 8 * C * p * χ * (E * (n : ℝ) ^ d * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * C * E * p * M ^ 2 * ((n : ℝ) ^ d * χ) := by ring
  have hpow : ∀ ω, |latticeField d A n f ω| ^ p = |rescaledSum d A n f ω| ^ p / D ^ p := by
    intro ω
    rw [latticeField, abs_div, abs_of_pos hDpos, Real.div_rpow (abs_nonneg _) hDpos.le]
  simp_rw [hpow]
  rw [integral_div, div_le_iff₀ (Real.rpow_pos_of_pos hDpos p)]
  calc ∫ ω, |rescaledSum d A n f ω| ^ p ∂(critFree d)
      ≤ 2 * Real.sqrt (8 * C * p * χ * ∑ x ∈ symBox d (A * n), testWeights n f x ^ 2) ^ p :=
        hmom
    _ ≤ 2 * (Real.sqrt (8 * C * E * p) * M * D) ^ p := by
        gcongr
    _ = 2 * (Real.sqrt (8 * C * E * p) * M) ^ p * D ^ p := by
        rw [Real.mul_rpow (by positivity) hDpos.le]; ring

/-- **Sup-norm Lipschitz control.** `⟨|Φ_n(f) - Φ_n(g)|^p⟩ ≤ 2 (√(8 (8A+2)^d (2A+1)^d p) M)^p`
whenever `|f - g| ≤ M`, uniformly in `n ≥ 2`. -/
theorem latticeField_sub_moment_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {f g : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : ∀ y, |f y - g y| ≤ M) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |latticeField d A n f ω - latticeField d A n g ω| ^ p ∂(critFree d) ≤
      2 * (Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p) * M)
        ^ p := by
  simp_rw [← latticeField_sub]
  exact latticeField_moment_le hd A hn (f := f - g) (fun y => hM y) hp

/-! ## The second moment is bounded below: limits are nonzero -/

/-- `∑_{x, y ∈ Q_{2n}} G (x - y) ≥ |Q_n| χ_n`. -/
lemma critical_doubleSum_ge (hd : 2 < d) (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) ^ d * boxSum (critG d) n ≤
      ∑ x ∈ symBox d (2 * n), ∑ y ∈ symBox d (2 * n), critG d (x - y) := by
  have hG := critG_nonneg (d := d) (by omega)
  calc ((2 * n + 1 : ℕ) : ℝ) ^ d * boxSum (critG d) n
      = ∑ _x ∈ symBox d n, boxSum (critG d) n := by
        rw [sum_const, card_symBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ x ∈ symBox d n, ∑ y ∈ symBox d (2 * n), critG d (x - y) := by
        refine sum_le_sum fun x hx => ?_
        have hinj : Set.InjOn (fun z => x - z) (symBox d n) := fun a _ b _ h => by
          simpa using h
        have himg : (symBox d n).image (fun z => x - z) ⊆ symBox d (2 * n) := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
          rw [mem_symBox] at hx hz ⊢
          intro i
          have := abs_sub (x i) (z i)
          simp only [Pi.sub_apply]
          push_cast
          linarith [hx i, hz i]
        calc boxSum (critG d) n = ∑ z ∈ symBox d n, critG d (x - (x - z)) := by
              simp [boxSum]
          _ = ∑ y ∈ (symBox d n).image (fun z => x - z), critG d (x - y) :=
              (sum_image (f := fun y => critG d (x - y)) hinj).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg fun y _ _ => hG _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (symBox_mono (by omega)) fun x _ _ =>
        sum_nonneg fun y _ => hG _

/-- **Nonzero limits.** For `d ≥ 3`, `n ≥ 1`, `A ≥ 2`, `0 ≤ f` and `f = 1` on `[-2, 2]^d`,
`⟨Φ_n(f)^2⟩_{β_c} ≥ 2^d`. -/
theorem latticeField_sq_ge (hd : 2 < d) {A n : ℕ} (hA : 2 ≤ A) (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) :
    (2 : ℝ) ^ d ≤ ∫ ω, latticeField d A n f ω ^ 2 ∂(critFree d) := by
  have hG := critG_nonneg (d := d) (by omega)
  set D := fieldNorm d n
  have hDpos : 0 < D := fieldNorm_pos (by omega) hn
  set χ := boxSum (critG d) n
  have hχ : 0 < χ := critical_boxSum_pos (by omega) n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD2 : D ^ 2 = (n : ℝ) ^ d * χ := Real.sq_sqrt (by positivity)
  have hc : ∀ x ∈ symBox d (2 * n), testWeights n f x = 1 := fun x hx => by
    refine hf1 _ fun i => ?_
    rw [mem_symBox] at hx
    simp only [scalePt, abs_div, Nat.abs_cast]
    rw [div_le_iff₀ hnpos]
    have := hx i
    have : ((|x i| : ℤ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hsq : ∫ ω, latticeField d A n f ω ^ 2 ∂(critFree d) =
      (∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n),
        testWeights n f x * testWeights n f y * critG d (x - y)) / D ^ 2 := by
    simp_rw [latticeField, div_pow]
    rw [integral_div]
    congr 1
    exact critical_weighted_sq_eq hd _ _
  rw [hsq, le_div_iff₀ (by positivity), hD2]
  have hlow : ∑ x ∈ symBox d (2 * n), ∑ y ∈ symBox d (2 * n), critG d (x - y) ≤
      ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n),
        testWeights n f x * testWeights n f y * critG d (x - y) := by
    have hsub : symBox d (2 * n) ⊆ symBox d (A * n) := symBox_mono (Nat.mul_le_mul_right n hA)
    have hnn : ∀ x y, 0 ≤ testWeights n f x * testWeights n f y * critG d (x - y) :=
      fun x y => mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (hG _)
    calc ∑ x ∈ symBox d (2 * n), ∑ y ∈ symBox d (2 * n), critG d (x - y)
        = ∑ x ∈ symBox d (2 * n), ∑ y ∈ symBox d (2 * n),
            testWeights n f x * testWeights n f y * critG d (x - y) :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [hc x hx, hc y hy]; ring
      _ ≤ ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (2 * n),
            testWeights n f x * testWeights n f y * critG d (x - y) :=
          sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sum_nonneg fun y _ => hnn x y
      _ ≤ _ := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn x y
  have h2 : (2 : ℝ) ^ d * ((n : ℝ) ^ d * χ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d * χ := by
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) hχ.le
    push_cast; linarith
  linarith [critical_doubleSum_ge hd n]

end StatMech.Ising.Scaling.Transfer
