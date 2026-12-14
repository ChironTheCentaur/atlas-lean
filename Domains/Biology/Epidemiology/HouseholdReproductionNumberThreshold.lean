/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HouseholdReproductionNumber
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# The basic reproduction number of epidemics with households

This file proves the dominant-eigenvalue, characteristic-equation, threshold-equivalence, and
Galton–Watson survival theorems for the household epidemic branching process of Pellis, Ball and
Trapman (2012) when the mean global contact rate `μ_G` is strictly positive.

## Proof outline

1. **Characteristic equation (`existsUnique_charFun_eq_one`):**
   `charFun μG μ λ = ∑_{i < n_H} μ_G μ_i / λ^(i+1)` is continuous and strictly decreasing on
   `(0, ∞)` (since `μ_G > 0`, `μ_0 = 1`, `μ_i ≥ 0`), takes a value `≥ 2` at `μ_G / 2`, and a value
   `< 1` at `max 1 (1 + μ_G ∑ μ_i)`, yielding a unique positive root `λ*`.
2. **Spectral radius identification (`existsUnique_root_eq_spectralRadius`):**
   Solving `(Aℂ *ᵥ x) i = z * x i` backwards from `i = n_H - 1` down to `0` yields the closed-form
   eigenvector formula `x i = (∑_{j ≥ i} μ_G μ_j / z^(j - i + 1)) * x 0` for any nonzero eigenvalue
   `z`. In particular, `λ* ∈ spectrum ℂ Aℂ`, and every nonzero `z ∈ spectrum ℂ Aℂ` satisfies
   `1 = ∑ μ_G μ_j / z^(j+1)`, hence `1 ≤ charFun μG μ ‖z‖` by the triangle inequality, so
   `‖z‖ ≤ λ*`. Thus `ρ(A) = λ*` without invoking Perron–Frobenius or Gelfand's formula.
3. **Threshold equivalence and survival (`spectralRadius_threshold`, `extinctionProb_lt_one_iff`):**
   Evaluating `charFun` at `1` gives `R* = μ_G ∑ μ_i`, so strict antitonicity places `ρ(A) = λ*`
   and `R*` on the same side of `1`; combining with `GaltonWatson.extinctionProb_eq_one_iff`
   characterizes survival.
4. **Per-generation growth (`tendsto_expectedCases_rpow`):**
   The `(0, 0)` entry `u_n = (A^n)_{0, 0}` satisfies `u_{n+1} = μ_G x_n`, and the normalized
   sequence `y_n = u_n / (λ*)^n` satisfies `y_0 = 1`, `y_{n+1} = ∑_{k ≤ n} w_k y_{n - k}` with
   `w_k = μ_G μ_k / (λ*)^(k+1) ≥ 0`, `w_0 > 0`, `∑ w_k = 1`. Strong induction gives uniform bounds
   `c ≤ y_n ≤ 1` (`c = min_{k < n_H} y_k > 0`), and squeezing gives `x_n^(1/n) → λ* = ρ(A)`.

## References

* L. Pellis, F. Ball and P. Trapman, *Reproduction numbers for epidemic models with households and
  other social structures. I. Definition and calculation of R₀*, Math. Biosci. 235 (2012) 85–97,
  Eqs. (3.1)–(3.3), Lemmas 1–3, Theorem 1 and Corollary 1.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal
open MathlibExt.Probability
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

namespace Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold

variable {nH : ℕ}

/-- The characteristic function `f(λ) = ∑_{i < n_H} μ_G μ_i / λ^(i + 1)` of the household
matrix `A_{n_H}` on `(0, ∞)`. -/
noncomputable def charFun (μG : ℝ) (μ : Fin nH → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : Fin nH, μG * μ i / lam ^ ((i : ℕ) + 1)

/-! ### Section 1: Existence and uniqueness of the positive root `λ*` -/

private lemma charFun_strictAntiOn (hnH : 0 < nH) {μG : ℝ} {μ : Fin nH → ℝ}
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    StrictAntiOn (charFun μG μ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold charFun
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hnH⟩, Finset.mem_univ _, ?_⟩
  · have hnum : 0 ≤ μG * μ i := mul_nonneg hμG.le (hμ i)
    have hpow : x ^ ((i : ℕ) + 1) ≤ y ^ ((i : ℕ) + 1) :=
      pow_le_pow_left₀ hx.le hxy.le _
    exact div_le_div_of_nonneg_left hnum (pow_pos hx _) hpow
  · simp only [hμ0, mul_one, zero_add, pow_one]
    exact div_lt_div_of_pos_left hμG hx hxy

private lemma charFun_continuousOn (μG : ℝ) (μ : Fin nH → ℝ) :
    ContinuousOn (charFun μG μ) (Set.Ioi 0) := by
  unfold charFun
  refine Finset.induction_on (Finset.univ : Finset (Fin nH)) ?_ ?_
  · simp [continuousOn_const]
  · intro i s hi ih
    simp_rw [Finset.sum_insert hi]
    exact (continuousOn_const.div (continuousOn_pow _) fun x hx =>
      pow_ne_zero _ (ne_of_gt hx)).add ih

private lemma existsUnique_charFun_eq_one (hnH : 0 < nH) {μG : ℝ} {μ : Fin nH → ℝ}
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    ∃! lam : ℝ, 0 < lam ∧ charFun μG μ lam = 1 := by
  let i₀ : Fin nH := ⟨0, hnH⟩
  have hsum_ge : 1 ≤ ∑ i : Fin nH, μ i := by
    calc (1 : ℝ) = μ i₀ := hμ0.symm
      _ ≤ ∑ i : Fin nH, μ i := Finset.single_le_sum (fun i _ => hμ i) (Finset.mem_univ i₀)
  let a : ℝ := μG / 2
  let b : ℝ := max 1 (1 + μG * ∑ i : Fin nH, μ i)
  have ha_pos : 0 < a := half_pos hμG
  have hb_ge_one : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  have hab : a ≤ b := by
    have h1 : μG ≤ μG * ∑ i : Fin nH, μ i := by nlinarith
    have h2 : a < 1 + μG * ∑ i : Fin nH, μ i := by dsimp [a]; linarith
    exact le_trans h2.le (le_max_right _ _)
  have hfa : 1 ≤ charFun μG μ a := by
    have hterm : μG * μ i₀ / a ^ ((i₀ : ℕ) + 1) ≤ charFun μG μ a := by
      unfold charFun
      exact Finset.single_le_sum (f := fun i : Fin nH => μG * μ i / a ^ ((i : ℕ) + 1))
        (fun i _ => div_nonneg (mul_nonneg hμG.le (hμ i)) (pow_nonneg ha_pos.le _))
        (Finset.mem_univ i₀)
    have heq : μG * μ i₀ / a ^ ((i₀ : ℕ) + 1) = 2 := by
      simp only [i₀, hμ0, mul_one, zero_add, pow_one, a]
      field_simp [hμG.ne']
    linarith
  have hfb : charFun μG μ b ≤ 1 := by
    have hle : charFun μG μ b ≤ ∑ i : Fin nH, μG * μ i / b := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hpow : b ≤ b ^ ((i : ℕ) + 1) := by
        simpa using pow_le_pow_right₀ hb_ge_one (Nat.succ_le_succ (Nat.zero_le (i : ℕ)))
      exact div_le_div_of_nonneg_left (mul_nonneg hμG.le (hμ i)) hb_pos hpow
    have hsum : ∑ i : Fin nH, μG * μ i / b = (μG * ∑ i : Fin nH, μ i) / b := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    have hlt : (μG * ∑ i : Fin nH, μ i) / b ≤ 1 := by
      rw [div_le_one hb_pos]
      have : μG * ∑ i : Fin nH, μ i ≤ 1 + μG * ∑ i : Fin nH, μ i := by linarith
      exact this.trans (le_max_right _ _)
    linarith
  have hcont : ContinuousOn (charFun μG μ) (Set.Icc a b) :=
    (charFun_continuousOn μG μ).mono fun x hx => lt_of_lt_of_le ha_pos hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlam_mem.1
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun y ⟨hy_pos, hy_eq⟩ => ?_⟩
  have hanti := charFun_strictAntiOn hnH hμG hμ0 hμ
  exact hanti.injOn hy_pos hlam_pos (hy_eq.trans hlam_eq.symm)

/-! ### Section 2: Exact spectrum and spectral radius of `householdMatrix` -/

private lemma householdMatrix_mulVec_apply (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (x : Fin nH → ℂ) (i : Fin nH) :
    ((householdMatrix μG μ).map (algebraMap ℝ ℂ) *ᵥ x) i =
      ((μG * μ i : ℝ) : ℂ) * x ⟨0, hnH⟩ +
        if h : (i : ℕ) + 1 < nH then x ⟨(i : ℕ) + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, householdMatrix]
  have hsplit :
      (∑ j : Fin nH,
        (((if (j : ℕ) = 0 then μG * μ i else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) : ℝ) : ℂ) * x j) =
      (∑ j : Fin nH, (if (j : ℕ) = 0 then ((μG * μ i : ℝ) : ℂ) * x j else 0)) +
      (∑ j : Fin nH, (if (j : ℕ) = (i : ℕ) + 1 then x j else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [add_mul]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_eq_single ⟨0, hnH⟩]
    · simp
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · simp
  · by_cases h : (i : ℕ) + 1 < nH
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · simp
      · intro j _ hj
        have hji : (j : ℕ) ≠ (i : ℕ) + 1 := fun he => hj (Fin.ext he)
        simp [hji]
      · simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hji : (j : ℕ) ≠ (i : ℕ) + 1 := fun he => h (he ▸ j.isLt)
      simp [hji]

/-- Tail sum `S(i, z) = ∑_{j ≥ i} μ_G μ_j / z^(j - i + 1)` giving the explicit eigenvector
coordinates of `householdMatrix μG μ` at eigenvalue `z ≠ 0`. -/
private noncomputable def tailSum (μG : ℝ) (μ : Fin nH → ℝ) (z : ℂ) (i : Fin nH) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin nH => i ≤ j),
    ((μG * μ j : ℝ) : ℂ) / z ^ ((j : ℕ) - (i : ℕ) + 1)

private lemma tailSum_zero (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ) (z : ℂ) :
    tailSum μG μ z ⟨0, hnH⟩ = ∑ j : Fin nH, ((μG * μ j : ℝ) : ℂ) / z ^ ((j : ℕ) + 1) := by
  unfold tailSum
  have hfilt : Finset.univ.filter (fun j : Fin nH => (⟨0, hnH⟩ : Fin nH) ≤ j) = Finset.univ := by
    ext j
    simp [Fin.le_def]
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma tailSum_recurrence (μG : ℝ) (μ : Fin nH → ℝ) {z : ℂ} (hz : z ≠ 0) (i : Fin nH) :
    z * tailSum μG μ z i =
      ((μG * μ i : ℝ) : ℂ) +
        if h : (i : ℕ) + 1 < nH then tailSum μG μ z ⟨(i : ℕ) + 1, h⟩ else 0 := by
  unfold tailSum
  rw [Finset.mul_sum]
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin nH => i ≤ j) := by simp
  rw [← Finset.add_sum_erase _ _ hi_mem]
  have hhead : z * (((μG * μ i : ℝ) : ℂ) / z ^ ((i : ℕ) - (i : ℕ) + 1)) =
      ((μG * μ i : ℝ) : ℂ) := by
    simp [mul_div_cancel₀ _ hz]
  rw [hhead]
  congr 1
  by_cases h : (i : ℕ) + 1 < nH
  · rw [dite_eq_left h]
    have hset : (Finset.univ.filter (fun j : Fin nH => i ≤ j)).erase i =
        Finset.univ.filter (fun j : Fin nH => (⟨(i : ℕ) + 1, h⟩ : Fin nH) ≤ j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
    have hexp : (j : ℕ) - (i : ℕ) + 1 = ((j : ℕ) - ((i : ℕ) + 1) + 1) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [hz]
  · rw [dite_eq_right h]
    have hempty : (Finset.univ.filter (fun j : Fin nH => i ≤ j)).erase i = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]

private lemma eigenvector_eq_tailSum_mul (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    {z : ℂ} (hz : z ≠ 0) {x : Fin nH → ℂ}
    (hx : (householdMatrix μG μ).map (algebraMap ℝ ℂ) *ᵥ x = z • x) :
    ∀ i : Fin nH, x i = tailSum μG μ z i * x ⟨0, hnH⟩ := by
  suffices h : ∀ k : ℕ, ∀ i : Fin nH, nH - 1 - (i : ℕ) = k →
      x i = tailSum μG μ z i * x ⟨0, hnH⟩ by
    intro i
    exact h (nH - 1 - (i : ℕ)) i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    have hnot : ¬ (i : ℕ) + 1 < nH := by omega
    have hrow := congr_fun hx i
    rw [householdMatrix_mulVec_apply hnH, dite_eq_right hnot, add_zero] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    have hrec := tailSum_recurrence μG μ hz i
    rw [dite_eq_right hnot, add_zero] at hrec
    have hmul : z * x i = z * (tailSum μG μ z i * x ⟨0, hnH⟩) := by
      calc z * x i = ((μG * μ i : ℝ) : ℂ) * x ⟨0, hnH⟩ := hrow.symm
        _ = (z * tailSum μG μ z i) * x ⟨0, hnH⟩ := by rw [hrec]
        _ = z * (tailSum μG μ z i * x ⟨0, hnH⟩) := by ring
    exact mul_left_cancel₀ hz hmul
  | succ k ih =>
    intro i hi
    have hlt : (i : ℕ) + 1 < nH := by omega
    let i' : Fin nH := ⟨(i : ℕ) + 1, hlt⟩
    have hi' : x i' = tailSum μG μ z i' * x ⟨0, hnH⟩ := ih i' (by simp [i']; omega)
    have hrow := congr_fun hx i
    rw [householdMatrix_mulVec_apply hnH, dite_eq_left hlt] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    have hrec := tailSum_recurrence μG μ hz i
    rw [dite_eq_left hlt] at hrec
    have hmul : z * x i = z * (tailSum μG μ z i * x ⟨0, hnH⟩) := by
      calc z * x i = ((μG * μ i : ℝ) : ℂ) * x ⟨0, hnH⟩ + x i' := hrow.symm
        _ = ((μG * μ i : ℝ) : ℂ) * x ⟨0, hnH⟩ + tailSum μG μ z i' * x ⟨0, hnH⟩ := by rw [hi']
        _ = (((μG * μ i : ℝ) : ℂ) + tailSum μG μ z i') * x ⟨0, hnH⟩ := by ring
        _ = (z * tailSum μG μ z i) * x ⟨0, hnH⟩ := by rw [← hrec]
        _ = z * (tailSum μG μ z i * x ⟨0, hnH⟩) := by ring
    exact mul_left_cancel₀ hz hmul

private lemma charRoot_mem_spectrum (hnH : 0 < nH) {μG : ℝ} {μ : Fin nH → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hroot : charFun μG μ lam = 1) :
    (lam : ℂ) ∈ spectrum ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ)) := by
  let Aℂ := (householdMatrix μG μ).map (algebraMap ℝ ℂ)
  let v : Fin nH → ℂ := tailSum μG μ (lam : ℂ)
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hv0 : v ⟨0, hnH⟩ = 1 := by
    dsimp [v]
    rw [tailSum_zero hnH]
    have hcast :
        (∑ j : Fin nH, ((μG * μ j : ℝ) : ℂ) / (lam : ℂ) ^ ((j : ℕ) + 1)) =
          ((charFun μG μ lam : ℝ) : ℂ) := by
      unfold charFun
      push_cast
      rfl
    rw [hcast, hroot, Complex.ofReal_one]
  have hv_ne : v ≠ 0 := fun h => (one_ne_zero (α := ℂ)) (by simpa [h] using hv0.symm)
  have heig : Aℂ *ᵥ v = (lam : ℂ) • v := by
    ext i
    rw [householdMatrix_mulVec_apply hnH, hv0, mul_one]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (tailSum_recurrence μG μ hlamC i).symm
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  intro hbot
  have hmem : v ∈ Module.End.eigenspace Aℂ.toLin' (lam : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using heig)
  change v ∈ Module.End.genEigenspace
    (Matrix.toLin' ((householdMatrix μG μ).map (algebraMap ℝ ℂ))) (lam : ℂ) 1 at hmem
  rw [hbot, Submodule.mem_bot] at hmem
  exact hv_ne hmem

private lemma norm_le_charRoot_of_mem_spectrum (hnH : 0 < nH) {μG : ℝ} {μ : Fin nH → ℝ}
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i)
    {lam : ℝ} (hlam : 0 < lam) (hroot : charFun μG μ lam = 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ lam := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hlam.le]
  let Aℂ := (householdMatrix μG μ).map (algebraMap ℝ ℂ)
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hx_eq : Aℂ *ᵥ x = z • x := by
    simpa [Aℂ, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hx.1
  have hform := eigenvector_eq_tailSum_mul hnH μG μ hz0 hx_eq
  have hx0_ne : x ⟨0, hnH⟩ ≠ 0 := by
    intro h0
    apply hx.2
    ext i
    simp [hform i, h0]
  have hsum_one : tailSum μG μ z ⟨0, hnH⟩ = 1 := by
    have h0 := hform ⟨0, hnH⟩
    exact mul_right_cancel₀ hx0_ne (by simpa using h0.symm)
  rw [tailSum_zero hnH] at hsum_one
  have htri : 1 ≤ charFun μG μ ‖z‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ j : Fin nH, ((μG * μ j : ℝ) : ℂ) / z ^ ((j : ℕ) + 1)‖ := by rw [← hsum_one]
      _ ≤ ∑ j : Fin nH, ‖((μG * μ j : ℝ) : ℂ) / z ^ ((j : ℕ) + 1)‖ := norm_sum_le _ _
      _ = charFun μG μ ‖z‖ := by
        unfold charFun
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hμG.le (hμ j))]
  by_contra hgt
  push Not at hgt
  have hanti := charFun_strictAntiOn hnH hμG hμ0 hμ
  have hlt : charFun μG μ ‖z‖ < charFun μG μ lam := hanti hlam (norm_pos_iff.mpr hz0) hgt
  linarith

private lemma spectralRadius_eq_ofReal_charRoot (hnH : 0 < nH) {μG : ℝ} {μ : Fin nH → ℝ}
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i)
    {lam : ℝ} (hlam : 0 < lam) (hroot : charFun μG μ lam = 1) :
    spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ)) = ENNReal.ofReal lam := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hle := norm_le_charRoot_of_mem_spectrum hnH hμG hμ0 hμ hlam hroot hz
    rw [ENNReal.ofReal_eq_coe_nnreal hlam.le]
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hle)
  · have hmem := charRoot_mem_spectrum hnH hlam hroot
    refine le_iSup₂_of_le (lam : ℂ) hmem ?_
    rw [ENNReal.ofReal_eq_coe_nnreal hlam.le]
    refine ENNReal.coe_le_coe.mpr ?_
    change lam ≤ ‖(lam : ℂ)‖
    simp [Complex.norm_real, abs_of_pos hlam]

/-- **`R₀` as the root of the characteristic equation** (Pellis, Ball and Trapman 2012,
Corollary 1, Eq. (3.3)). -/
theorem existsUnique_root_eq_spectralRadius (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    (∃! lam : ℝ, 0 < lam ∧ ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) = 1) ∧
      ∀ lam : ℝ, 0 < lam → ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) = 1 →
        lam = (spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal := by
  refine ⟨existsUnique_charFun_eq_one hnH hμG hμ0 hμ, fun lam hlam hroot => ?_⟩
  rw [spectralRadius_eq_ofReal_charRoot hnH hμG hμ0 hμ hlam hroot,
    ENNReal.toReal_ofReal hlam.le]

/-! ### Section 3: Threshold equivalence and Galton–Watson survival -/

/-- **`R₀` and `R*` have the same threshold** (Pellis, Ball and Trapman 2012, Section 2.3). -/
theorem spectralRadius_threshold (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    ((spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal < 1 ↔
        μG * ∑ i, μ i < 1) ∧
      ((spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal = 1 ↔
        μG * ∑ i, μ i = 1) ∧
      (1 < (spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal ↔
        1 < μG * ∑ i, μ i) := by
  obtain ⟨⟨lam, ⟨hlam, hroot⟩, _⟩, heq⟩ :=
    existsUnique_root_eq_spectralRadius hnH μG μ hμG hμ0 hμ
  rw [← heq lam hlam hroot]
  have hroot' : charFun μG μ lam = 1 := hroot
  have h1 : charFun μG μ 1 = μG * ∑ i, μ i := by
    simp [charFun, Finset.mul_sum]
  have hanti := charFun_strictAntiOn hnH hμG hμ0 hμ
  have hlt_imp : lam < 1 → μG * ∑ i, μ i < 1 := fun h => by
    have := hanti hlam zero_lt_one h
    linarith [hroot', h1]
  have heq_imp : lam = 1 → μG * ∑ i, μ i = 1 := fun h => by
    subst h; linarith [hroot', h1]
  have hgt_imp : 1 < lam → 1 < μG * ∑ i, μ i := fun h => by
    have := hanti zero_lt_one hlam h
    linarith [hroot', h1]
  refine ⟨⟨hlt_imp, fun h => ?_⟩, ⟨heq_imp, fun h => ?_⟩, ⟨hgt_imp, fun h => ?_⟩⟩
  · rcases lt_trichotomy lam 1 with hlt | heq | hgt
    · exact hlt
    · linarith [heq_imp heq]
    · linarith [hgt_imp hgt]
  · rcases lt_trichotomy lam 1 with hlt | heq | hgt
    · linarith [hlt_imp hlt]
    · exact heq
    · linarith [hgt_imp hgt]
  · rcases lt_trichotomy lam 1 with hlt | heq | hgt
    · linarith [hlt_imp hlt]
    · linarith [heq_imp heq]
    · exact hgt

/-- **Survival of the household process iff `R₀ > 1`** (Pellis, Ball and Trapman 2012,
Sections 2.1 and 2.3). -/
theorem extinctionProb_lt_one_iff (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hmean : GaltonWatson.mean ν = ENNReal.ofReal (μG * ∑ i, μ i))
    (h1 : ν {1} ≠ 1) :
    GaltonWatson.extinctionProb ν < 1 ↔
      1 < (spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal := by
  have hle : GaltonWatson.extinctionProb ν ≤ 1 := (GaltonWatson.isLeast_extinctionProb ν).1.1.2
  have hlt_iff_ne : GaltonWatson.extinctionProb ν < 1 ↔ GaltonWatson.extinctionProb ν ≠ 1 :=
    ⟨ne_of_lt, fun hne => lt_of_le_of_ne hle hne⟩
  rw [hlt_iff_ne, ne_eq, GaltonWatson.extinctionProb_eq_one_iff ν h1, hmean]
  have hle_iff : ENNReal.ofReal (μG * ∑ i, μ i) ≤ 1 ↔ μG * ∑ i, μ i ≤ 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  rw [hle_iff, not_le, (spectralRadius_threshold hnH μG μ hμG hμ0 hμ).2.2]

/-! ### Section 4: Per-generation growth rate `x_n^(1/n) → ρ(A_{n_H})` -/

private lemma householdMatrix_pow_zero_col_succ (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (n : ℕ) :
    (householdMatrix μG μ ^ (n + 1)) ⟨0, hnH⟩ ⟨0, hnH⟩ = μG * expectedCases μG μ n := by
  rw [pow_succ, Matrix.mul_apply, expectedCases, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hvec : Matrix.vecMul (Pi.single ⟨0, Fin.pos k⟩ (1 : ℝ)) (householdMatrix μG μ ^ n) k =
      (householdMatrix μG μ ^ n) ⟨0, hnH⟩ k := by
    rw [Matrix.single_one_vecMul, Matrix.row_apply]
  have hentry : householdMatrix μG μ k ⟨0, hnH⟩ = μG * μ k := by
    simp [householdMatrix]
  rw [hvec, hentry]
  ring

private lemma householdMatrix_pow_zero_apply (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ) :
    ∀ (j : Fin nH) (n : ℕ),
      (householdMatrix μG μ ^ n) ⟨0, hnH⟩ j =
        if (j : ℕ) ≤ n then
          (householdMatrix μG μ ^ (n - (j : ℕ))) ⟨0, hnH⟩ ⟨0, hnH⟩
        else 0 := by
  suffices h : ∀ (m : ℕ) (hm : m < nH) (n : ℕ),
      (householdMatrix μG μ ^ n) ⟨0, hnH⟩ ⟨m, hm⟩ =
        if m ≤ n then (householdMatrix μG μ ^ (n - m)) ⟨0, hnH⟩ ⟨0, hnH⟩ else 0 by
    intro j n
    exact h (j : ℕ) j.isLt n
  intro m
  induction m with
  | zero =>
    intro hm n
    simp
  | succ m ih =>
    intro hm n
    cases n with
    | zero =>
      simp [Fin.ext_iff]
    | succ n =>
      rw [pow_succ, Matrix.mul_apply]
      have hm' : m < nH := Nat.lt_of_succ_lt hm
      rw [Finset.sum_eq_single ⟨m, hm'⟩]
      · have hentry : householdMatrix μG μ ⟨m, hm'⟩ ⟨m + 1, hm⟩ = 1 := by
          simp [householdMatrix]
        rw [hentry, mul_one, ih hm' n]
        simp [Nat.succ_sub_succ_eq_sub]
      · intro k _ hk
        have hkm : (k : ℕ) ≠ m := fun he => hk (Fin.ext he)
        simp [householdMatrix, hkm.symm]
      · simp

private lemma householdMatrix_pow_zero_recurrence (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (n : ℕ) :
    (householdMatrix μG μ ^ (n + 1)) ⟨0, hnH⟩ ⟨0, hnH⟩ =
      ∑ k : Fin nH,
        if (k : ℕ) ≤ n then
          μG * μ k * (householdMatrix μG μ ^ (n - (k : ℕ))) ⟨0, hnH⟩ ⟨0, hnH⟩
        else 0 := by
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [householdMatrix_pow_zero_apply hnH μG μ k n]
  have hentry : householdMatrix μG μ k ⟨0, hnH⟩ = μG * μ k := by
    simp [householdMatrix]
  rw [hentry]
  split_ifs <;> ring

/-- **The household `R₀` is the dominant eigenvalue** (Pellis, Ball and Trapman 2012,
Theorem 1, with Lemmas 1–3). -/
theorem tendsto_expectedCases_rpow (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    Tendsto (fun n : ℕ => expectedCases μG μ n ^ ((1 : ℝ) / n)) atTop
      (𝓝 (spectralRadius ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ))).toReal) := by
  obtain ⟨⟨lam, ⟨hlam, hroot⟩, _⟩, heq⟩ :=
    existsUnique_root_eq_spectralRadius hnH μG μ hμG hμ0 hμ
  rw [← heq lam hlam hroot]
  let i₀ : Fin nH := ⟨0, hnH⟩
  let u : ℕ → ℝ := fun n => (householdMatrix μG μ ^ n) i₀ i₀
  let y : ℕ → ℝ := fun n => u n / lam ^ n
  let w : Fin nH → ℝ := fun k => μG * μ k / lam ^ ((k : ℕ) + 1)
  have hw_nonneg : ∀ k : Fin nH, 0 ≤ w k := fun k =>
    div_nonneg (mul_nonneg hμG.le (hμ k)) (pow_nonneg hlam.le _)
  have hw_sum : ∑ k : Fin nH, w k = 1 := hroot
  have hw0_pos : 0 < w i₀ := by
    simp only [w, i₀, hμ0, mul_one, zero_add, pow_one]
    exact div_pos hμG hlam
  have hy0 : y 0 = 1 := by simp [y, u]
  have hy_rec : ∀ n : ℕ,
      y (n + 1) = ∑ k : Fin nH, if (k : ℕ) ≤ n then w k * y (n - (k : ℕ)) else 0 :=
    fun n => by
      dsimp only [y, u, w]
      rw [householdMatrix_pow_zero_recurrence hnH μG μ n, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · have hexp : lam ^ (n + 1) = lam ^ ((k : ℕ) + 1) * lam ^ (n - (k : ℕ)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp]
        ring
      · simp
  have hy_le_one : ∀ n : ℕ, y n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [hy0]
      | succ n =>
        rw [hy_rec n, ← hw_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · have hlt : n - (k : ℕ) < n + 1 := by omega
          simpa using mul_le_mul_of_nonneg_left (ih _ hlt) (hw_nonneg k)
        · exact hw_nonneg k
  have hy_pos : ∀ n : ℕ, 0 < y n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [hy0]
      | succ n =>
        rw [hy_rec n]
        have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin nH)),
            0 ≤ if (k : ℕ) ≤ n then w k * y (n - (k : ℕ)) else 0 := fun k _ => by
          split_ifs with hk
          · exact mul_nonneg (hw_nonneg k) (ih _ (by omega)).le
          · exact le_rfl
        have hterm : w i₀ * y n ≤
            ∑ k : Fin nH, if (k : ℕ) ≤ n then w k * y (n - (k : ℕ)) else 0 := by
          have h0 : (if (i₀ : ℕ) ≤ n then w i₀ * y (n - (i₀ : ℕ)) else 0) = w i₀ * y n := by
            simp [i₀]
          rw [← h0]
          exact Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
        exact lt_of_lt_of_le (mul_pos hw0_pos (ih n (Nat.lt_succ_self n))) hterm
  have huniv : (Finset.univ : Finset (Fin nH)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let c : ℝ := (Finset.univ : Finset (Fin nH)).inf' huniv (fun k => y (k : ℕ))
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [Finset.lt_inf'_iff]
    intro k _
    exact hy_pos (k : ℕ)
  have hy_ge_c : ∀ n : ℕ, c ≤ y n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < nH
      · exact Finset.inf'_le (fun k : Fin nH => y (k : ℕ)) (Finset.mem_univ ⟨n, hn⟩)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [hy_rec m]
        have hall : ∀ k : Fin nH, (k : ℕ) ≤ m := fun k => by omega
        calc c = (∑ k : Fin nH, w k) * c := by rw [hw_sum, one_mul]
          _ = ∑ k : Fin nH, w k * c := Finset.sum_mul ..
          _ ≤ ∑ k : Fin nH, if (k : ℕ) ≤ m then w k * y (m - (k : ℕ)) else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [ite_eq_left (hall k)]
            exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hw_nonneg k)
  let C₁ : ℝ := c * lam / μG
  let C₂ : ℝ := lam / μG
  have hC₁_pos : 0 < C₁ := div_pos (mul_pos hc_pos hlam) hμG
  have hC₂_pos : 0 < C₂ := div_pos hlam hμG
  have hx_bounds : ∀ n : ℕ, C₁ * lam ^ n ≤ expectedCases μG μ n ∧
      expectedCases μG μ n ≤ C₂ * lam ^ n := by
    intro n
    have hu_eq : u (n + 1) = μG * expectedCases μG μ n :=
      householdMatrix_pow_zero_col_succ hnH μG μ n
    have hpow_pos : 0 < lam ^ (n + 1) := pow_pos hlam _
    have hlo : c * lam ^ (n + 1) ≤ u (n + 1) := by
      have := hy_ge_c (n + 1)
      rwa [le_div_iff₀ hpow_pos] at this
    have hhi : u (n + 1) ≤ 1 * lam ^ (n + 1) := by
      have := hy_le_one (n + 1)
      rwa [div_le_iff₀ hpow_pos] at this
    constructor
    · rw [hu_eq] at hlo
      dsimp only [C₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ hμG]
      rw [pow_succ'] at hlo
      linarith
    · rw [hu_eq] at hhi
      dsimp only [C₂]
      rw [div_mul_eq_mul_div, le_div_iff₀ hμG]
      rw [pow_succ'] at hhi
      linarith
  have htend_const : ∀ {C : ℝ}, 0 < C →
      Tendsto (fun n : ℕ => C ^ ((1 : ℝ) / n) * lam) atTop (𝓝 lam) := by
    intro C hC
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => C ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp h1
    simpa [Real.rpow_zero] using h2.mul_const lam
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      C₁ ^ ((1 : ℝ) / n) * lam ≤ expectedCases μG μ n ^ ((1 : ℝ) / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrew : (C₁ * lam ^ n) ^ ((1 : ℝ) / n) = C₁ ^ ((1 : ℝ) / n) * lam := by
      rw [Real.mul_rpow hC₁_pos.le (pow_nonneg hlam.le n), ← Real.rpow_natCast lam n,
        ← Real.rpow_mul hlam.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [← hrew]
    exact Real.rpow_le_rpow (mul_nonneg hC₁_pos.le (pow_nonneg hlam.le n)) (hx_bounds n).1
      (by positivity)
  have hge_ev : ∀ᶠ n : ℕ in atTop,
      expectedCases μG μ n ^ ((1 : ℝ) / n) ≤ C₂ ^ ((1 : ℝ) / n) * lam := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrew : (C₂ * lam ^ n) ^ ((1 : ℝ) / n) = C₂ ^ ((1 : ℝ) / n) * lam := by
      rw [Real.mul_rpow hC₂_pos.le (pow_nonneg hlam.le n), ← Real.rpow_natCast lam n,
        ← Real.rpow_mul hlam.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [← hrew]
    have hx_nonneg : 0 ≤ expectedCases μG μ n :=
      le_trans (mul_nonneg hC₁_pos.le (pow_nonneg hlam.le n)) (hx_bounds n).1
    exact Real.rpow_le_rpow hx_nonneg (hx_bounds n).2 (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend_const hC₁_pos) (htend_const hC₂_pos)
    hle_ev hge_ev

end Domains.Biology.Epidemiology.HouseholdReproductionNumberThreshold
