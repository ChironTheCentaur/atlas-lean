/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.InitialTerm

/-!
# Averaging over the cube size: a subsolution lies below the heat convolution of its initial datum

Rung V3e. Let `z ≥ 0` be a pointwise subsolution of the heat equation on `ℝᵈ × (0, T]`
(`d = n + 1`), measurable, continuous on `ℝᵈ × [0, T]`, with `∫₀ᵀ ∫ z < ∞` and bounded initial
datum. Then `z(x, t) ≤ (Γ_t * z(·, 0))(x)` (`le_initTerm`).

Proof. `le_heat_add_faces` gives `z ≤ Γ_t * z₀ + ∑_{faces} H_R` on the cube of half-side `R`, for
every `R` at which the `2d` face integrals are finite.

* Kernel decay (`kerD_le_decay`): `Kᵢ(z, τ) ≤ (n+2)! 4^{n+2} (√τ)^{n+1} / b^{2n+3}`, `b = -zᵢ > 0`,
  uniformly in `τ > 0`; so a face potential at distance `≥ a` from its face is at most
  `C(n, T) a^{-(2n+3)}` times the face integral of `z` (`hypPot_le_decay`, `hypPotNeg_le_decay`).
* Averaging (`exists_good_radius`): by Tonelli the face integrals at `R`, integrated over all `R`,
  give `∫₀ᵀ ∫ z`; so on `[R₀, 2R₀]` some `R` has all `2d` face integrals finite and their sum at
  most `2d ∫₀ᵀ∫ z / R₀`.
* For `|x| < R₀/2` the faces are at distance `≥ R₀/2`, so the face sum is `O(R₀^{-(2n+3)})`;
  let `R₀ → ∞`.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {n : ℕ}

/-! ### Kernel decay away from the face -/

lemma heat1_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) (a : ℝ) : heat1 a τ ≤ (√τ)⁻¹ := by
  unfold heat1
  have hπ : 1 ≤ 2 * √π := by
    have : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    linarith
  have h1 : (2 * √π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hπ
  have h2 : exp (-a ^ 2 / (4 * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ a ^ 2 / (4 * τ) := by positivity
    rw [neg_div]; linarith)
  have hs : 0 ≤ (√τ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc (2 * √π)⁻¹ * (√τ)⁻¹ * exp (-a ^ 2 / (4 * τ)) ≤ 1 * (√τ)⁻¹ * 1 := by
        gcongr
    _ = (√τ)⁻¹ := by ring

lemma decay_algebra (n : ℕ) {s b : ℝ} (hs : s ≠ 0) (hb : b ≠ 0) (F : ℝ) :
    b * (s ^ 2)⁻¹ * (s⁻¹ * (F / (b ^ 2 / (4 * s ^ 2)) ^ (n + 2))) * s⁻¹ ^ n =
      F * 4 ^ (n + 2) * s ^ (n + 1) / b ^ (2 * n + 3) := by
  rw [inv_pow, div_pow, div_div_eq_mul_div]
  field_simp
  ring

/-- **Decay of the face kernel**, uniformly in time: with `b = -zᵢ > 0`,
`Kᵢ(z, τ) ≤ (n+2)! 4^{n+2} (√τ)^{n+1} / b^{2n+3}`. -/
theorem kerD_le_decay (i : Fin (n + 1)) {z : Fin (n + 1) → ℝ} {τ b : ℝ} (hτ : 0 < τ)
    (hb : 0 < b) (hzb : -z i = b) :
    kerD i z τ ≤ (n + 2).factorial * 4 ^ (n + 2) * (√τ) ^ (n + 1) / b ^ (2 * n + 3) := by
  classical
  set s := √τ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hτ
  have hτs : τ = s ^ 2 := (Real.sq_sqrt hτ.le).symm
  rw [kerD_eq, hzb]
  have hP : ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ ≤ (s⁻¹) ^ n := by
    calc ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ ≤ ∏ _j ∈ Finset.univ.erase i, s⁻¹ :=
          Finset.prod_le_prod₀ (fun j _ => heat1_nonneg _ _) fun j _ => heat1_le_inv_sqrt hτ _
      _ = (s⁻¹) ^ n := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          simp
  set v := b ^ 2 / (4 * τ) with hv
  have hv0 : 0 < v := by positivity
  have hE : exp (-(b ^ 2) / (4 * τ)) ≤ (n + 2).factorial / v ^ (n + 2) := by
    have h := Real.pow_div_factorial_le_exp v hv0.le (n + 2)
    have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h
  have hB : bdryK b τ ≤ b * τ⁻¹ * (s⁻¹ * ((n + 2).factorial / v ^ (n + 2))) := by
    unfold bdryK heat1
    have h1 : (2 * √π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : 1 ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
      linarith)
    have hbt : 0 ≤ b * τ⁻¹ := by positivity
    have hE0 : 0 ≤ exp (-b ^ 2 / (4 * τ)) := (Real.exp_pos _).le
    calc b * τ⁻¹ * ((2 * √π)⁻¹ * (√τ)⁻¹ * exp (-b ^ 2 / (4 * τ)))
        ≤ b * τ⁻¹ * (1 * s⁻¹ * ((n + 2).factorial / v ^ (n + 2))) := by
          gcongr
      _ = _ := by ring
  have hBn : 0 ≤ bdryK b τ := bdryK_nonneg hb.le hτ.le
  calc bdryK b τ * ∏ j ∈ Finset.univ.erase i, heat1 (z j) τ
      ≤ (b * τ⁻¹ * (s⁻¹ * ((n + 2).factorial / v ^ (n + 2)))) * (s⁻¹) ^ n :=
        mul_le_mul hB hP (Finset.prod_nonneg fun j _ => heat1_nonneg _ _) (by positivity)
    _ = (n + 2).factorial * 4 ^ (n + 2) * s ^ (n + 1) / b ^ (2 * n + 3) := by
        rw [hv, hτs]
        exact decay_algebra n hs0.ne' hb.ne' _

/-! ### Face potentials far from their face -/

/-- The decay constant `C(n, T) = (n+2)! 4^{n+2} (√T)^{n+1}`. -/
noncomputable def decayC (n : ℕ) (T : ℝ) : ℝ := (n + 2).factorial * 4 ^ (n + 2) * (√T) ^ (n + 1)

lemma decayC_nonneg (n : ℕ) (T : ℝ) : 0 ≤ decayC n T := by unfold decayC; positivity

/-- A face potential at distance `≥ a` from its face, at a time `t ≤ T`, is at most
`C(n, T) a^{-(2n+3)}` times the face integral. -/
theorem hypPot_le_decay {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrable i R T z) (hz0 : ∀ y s, 0 ≤ z y s) {x : Fin (n + 1) → ℝ} {a t : ℝ}
    (ha : 0 < a) (hxa : x i ≤ R - a) (htT : t ≤ T) :
    hypPot i R T z x t ≤
      decayC n T / a ^ (2 * n + 3) * ∫ p, z (faceY i R p) p.2 ∂(faceMeasure T) := by
  rw [← integral_const_mul]
  unfold hypPot pot
  refine integral_mono_of_nonneg ?_ (hz.const_mul _) ?_
  · refine Eventually.of_forall fun p => mul_nonneg (extP_zero_nonneg i ?_ _) (hz0 _ _)
    rw [Pi.sub_apply, faceY_apply_self]; linarith
  · have hm : ∀ᵐ p ∂(faceMeasure T : Measure ((Fin n → ℝ) × ℝ)), p ∈ univ ×ˢ Icc 0 T :=
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
    filter_upwards [hm] with p hp
    have hg := hz0 (faceY i R p) p.2
    rcases le_or_gt (t - p.2) 0 with hτ | hτ
    · rw [extP_of_nonpos _ _ _ hτ, zero_mul]
      exact mul_nonneg (div_nonneg (decayC_nonneg _ _) (by positivity)) hg
    · refine mul_le_mul_of_nonneg_right ?_ hg
      rw [extP_zero_eq _ _ hτ]
      have hb : -(x - faceY i R p) i = R - x i := by
        rw [Pi.sub_apply, faceY_apply_self]; ring
      have hRx : a ≤ R - x i := by linarith
      refine (kerD_le_decay i hτ (by linarith) hb).trans ?_
      unfold decayC
      have hτT : √(t - p.2) ≤ √T := Real.sqrt_le_sqrt (by linarith [hp.2.1])
      calc (n + 2).factorial * 4 ^ (n + 2) * √(t - p.2) ^ (n + 1) / (R - x i) ^ (2 * n + 3)
          ≤ (n + 2).factorial * 4 ^ (n + 2) * √T ^ (n + 1) / (R - x i) ^ (2 * n + 3) := by
            gcongr
            exact pow_nonneg (by linarith) _
        _ ≤ (n + 2).factorial * 4 ^ (n + 2) * √T ^ (n + 1) / a ^ (2 * n + 3) := by
            gcongr

/-- The `-R` face version. -/
theorem hypPotNeg_le_decay {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hz : FaceIntegrableNeg i R T z) (hz0 : ∀ y s, 0 ≤ z y s) {x : Fin (n + 1) → ℝ} {a t : ℝ}
    (ha : 0 < a) (hxa : a - R ≤ x i) (htT : t ≤ T) :
    hypPotNeg i R T z x t ≤
      decayC n T / a ^ (2 * n + 3) * ∫ p, z (faceY i (-R) p) p.2 ∂(faceMeasure T) := by
  have h := hypPot_le_decay (z := fun y s => z (reflL i y) s) hz (fun y s => hz0 _ _)
    (x := reflL i x) ha (by rw [reflL_apply_self]; linarith) htT
  simp only [reflL_faceY] at h
  exact h

end MathlibExt.GameTheory.MFGUniqueness
