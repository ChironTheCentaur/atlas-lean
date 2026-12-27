/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradFreq3D

/-!
# Parseval split: low frequencies, high-frequency tail, zero frequency

Rung R7b of `quadgrad-stab-3d`. For `g ∈ C²` supported in `K = [a, π − a]³`:
if `|ĝ_k| ≤ B` for `|k| < T`, then `∫g² ≤ (2π)³(2T+3)³B² + T⁻⁴∫(Δg)²`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- The integer box `[−N, N]³`. -/
def boxF (N : ℕ) : Finset Z3 := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

lemma card_boxF (N : ℕ) : ((boxF N).card : ℝ) = (2 * N + 1) ^ 3 := by
  rw [boxF, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  push_cast
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]; push_cast; ring

lemma mem_boxF_of_kn_lt {k : Z3} {T : ℝ} (hk : kn k < T) : k ∈ boxF ⌈T⌉₊ := by
  rw [boxF, Fintype.mem_piFinset]
  intro i
  have h := (abs_le_kn k i).trans_lt hk
  have hT : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  rw [Finset.mem_Icc]
  constructor
  · have : -(⌈T⌉₊ : ℝ) < (k i : ℝ) := by linarith [neg_abs_le (k i : ℝ)]
    exact_mod_cast this.le
  · have : (k i : ℝ) < ⌈T⌉₊ := by linarith [le_abs_self (k i : ℝ)]
    exact_mod_cast this.le

/-- **Parseval split.** If `|ĝ_k| ≤ B` for `|k| < T`, then
`(2π)⁻³∫g² ≤ (2⌈T⌉+1)³B² + T⁻⁴(2π)⁻³∫(Δg)²`. -/
theorem parseval_split {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : tsupport g ⊆ cubeK a) {T B : ℝ} (hT : 0 < T)
    (hB : ∀ k, kn k < T → ‖cf g k‖ ≤ B) :
    ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤
      (2 * ⌈T⌉₊ + 1) ^ 3 * B ^ 2 + (T ^ 4)⁻¹ * (((2 * π) ^ 3)⁻¹ * ∫ x, (lap g x) ^ 2) := by
  have hgc : HasCompactSupport g := hasCompactSupport_of_cubeK hs
  have h1 := hasSum_norm_cf_sq ha hg.continuous (nearFace_of_tsupport ha.le hs)
  have h2 := hasSum_norm_cf_sq ha (continuous_lap_of_contDiff hg)
    (nearFace_of_tsupport ha.le ((tsupport_lap_subset g).trans hs))
  have hlap : ∀ k, ‖cf (lap g) k‖ ^ 2 = kn k ^ 4 * ‖cf g k‖ ^ 2 := fun k => by
    rw [cf_lap hg hgc, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kn_nonneg' k)]
    ring
  set N := ⌈T⌉₊
  have hB0 : ∀ k, kn k < T → ‖cf g k‖ ^ 2 ≤ B ^ 2 := fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (hB k hk) 2
  have hpt : ∀ k, ‖cf g k‖ ^ 2 ≤ (if k ∈ boxF N then B ^ 2 else 0) +
      (T ^ 4)⁻¹ * ‖cf (lap g) k‖ ^ 2 := fun k => by
    rw [hlap]
    by_cases hk : kn k < T
    · have : 0 ≤ (T ^ 4)⁻¹ * (kn k ^ 4 * ‖cf g k‖ ^ 2) := by positivity
      split_ifs with hm
      · linarith [hB0 k hk]
      · exact absurd (mem_boxF_of_kn_lt hk) hm
    · push Not at hk
      have h4 : T ^ 4 ≤ kn k ^ 4 := pow_le_pow_left₀ hT.le hk 4
      have : ‖cf g k‖ ^ 2 ≤ (T ^ 4)⁻¹ * (kn k ^ 4 * ‖cf g k‖ ^ 2) := by
        have hT4 : 0 < T ^ 4 := by positivity
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [inv_mul_eq_div, one_le_div hT4]; exact h4
      split_ifs <;> [have : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _; skip] <;> linarith
  have hF : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0) (∑ k ∈ boxF N, B ^ 2) := by
    have : HasSum (fun k => if k ∈ boxF N then B ^ 2 else 0)
        (∑ k ∈ boxF N, if k ∈ boxF N then B ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by simp [hk]
    convert this using 1
    exact (Finset.sum_congr rfl fun k hk => by simp [hk]).symm
  have := hasSum_le hpt h1 (hF.add (h2.mul_left (T ^ 4)⁻¹))
  rw [Finset.sum_const, nsmul_eq_mul, card_boxF] at this
  exact this

/-- `ℤ³ ⊂ ℝ³`. -/
def zR (k : Z3) : R3 := fun i => (k i : ℝ)

lemma cubeK_subset_cubeQ {a : ℝ} (ha : 0 < a) : cubeK a ⊆ cubeQ := by
  intro x hx i _
  have := hx i (mem_univ i)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma eZ_phase (ξ x : R3) :
    eZ (phase ξ) x = Complex.exp (Complex.I * ((-∑ i, ξ i * x i : ℝ) : ℂ)) := by
  rw [eZ, Lz_apply]
  congr 1
  simp only [phase]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

open MeasureTheory in
lemma cf_eq_FQz {a : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hs : tsupport g ⊆ cubeK a) (k : Z3) :
    cf g k = (1 / (2 * π) ^ 3 : ℂ) * FQz g (phase (zR k)) := by
  rw [cf, FQz]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (cubeK_subset_cubeQ ha (hs h))]; simp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  rw [eZ_phase, ex, Lk_apply]
  congr 1
  simp only [zR, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

open MeasureTheory in
/-- Zero frequency through a nearby one: `|ĝ(0) − ĝ(ξ)| ≤ π(Σ|ξᵢ|) B |Q|` when `|g| ≤ B` on `Q`. -/
lemma norm_FQz_sub_le {g : R3 → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ x ∈ cubeQ, |g x| ≤ B)
    (ξ : R3) :
    ‖FQz g (phase 0) - FQz g (phase ξ)‖ ≤ π * (∑ i, |ξ i|) * B * volume.real cubeQ := by
  have hi : ∀ ζ, IntegrableOn (fun x => (g x : ℂ) * eZ ζ x) cubeQ := fun ζ =>
    integrableOn_cubeQ_of_continuousOnC
      (((Complex.continuous_ofReal.comp hg).mul (continuous_eZ ζ)).continuousOn)
  rw [FQz, FQz, ← integral_sub (hi _) (hi _)]
  refine norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top fun x hx => ?_
  have hx' := cubeQ_subset_cubeQc hx
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (π * _)]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  refine mul_le_mul (hB x hx) ?_ (norm_nonneg _) hB0
  have h0 : eZ (phase 0) x = 1 := by
    rw [eZ_phase]; simp
  rw [h0, eZ_phase, norm_sub_rev]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := hx' i (mem_univ i)
  rw [abs_mul, abs_of_nonneg this.1]
  nlinarith [abs_nonneg (ξ i), this.2]

open MeasureTheory in
lemma volume_real_cubeQ : volume.real cubeQ = π ^ 3 := by
  rw [measureReal_def, cubeQ, Real.volume_pi_Ioo]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
