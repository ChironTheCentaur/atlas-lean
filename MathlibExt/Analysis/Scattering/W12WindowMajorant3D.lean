/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12WindowLemma3D
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The window lemma for a kernel under a Fourier majorant (RC1 rung 2a, part 3)

Interface with rung 1 (#1276, `W12PairingOps3D.freeQ`): the kernel of the free response is
`K(θ', θ) = Σ_j P_j(τ, θ, θ') ĉ_j(k(θ) - k(-θ'))` (the second solution lives in the frame
`F.neg`, and `circleFreq τ F.neg e3 θ' = -circleFreq τ F e3 (-θ')`), with polynomial factors
`|P_j| ≤ M_j (1 + |τ|)^{m_j}`. Under the pointwise majorant

  `‖K(θ', θ)‖ ≤ Σ_j M_j (1 + |τ|)^{m_j} ‖ĉ_j(k(θ) - k(-θ'))‖`

for every rotated frame, `window_majorant` gives

  `𝔸_T 𝔼_a ‖K‖²_{𝔖₂} ≤ 3N/(4πT) Σ_j M_j² (1 + 2T)^{2 m_j} ∫ ‖ξ‖⁻² |ĉ_j(ξ)|² dξ`

(`N` terms, `ĉ = planeFT c`). Route: Cauchy–Schwarz over `j`, `τ ≤ 2T`, the reflection
`θ' ↦ 2π - θ'` of `circleMeasure` (`lintegral_circleMeasure_reflect`, `k(-θ') = k(2π - θ')`),
then `window_abstract`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12WindowMajorant3D

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `circleMeasure` is invariant under the reflection `θ ↦ 2π - θ`. -/
theorem lintegral_circleMeasure_reflect (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ, f (2 * π - θ) ∂circleMeasure = ∫⁻ θ, f θ ∂circleMeasure := by
  unfold circleMeasure
  rw [lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  rw [setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 2 * π)),
    setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 2 * π))]
  have hmp : MeasurePreserving (fun x : ℝ => 2 * π - x) volume volume :=
    Measure.measurePreserving_sub_left volume (2 * π)
  have hpre : (fun x : ℝ => 2 * π - x) ⁻¹' Icc 0 (2 * π) = Icc 0 (2 * π) := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding
    f (Icc 0 (2 * π))
  rw [hpre] at this
  exact this

theorem circleFreq_neg_eq (τ : ℝ) (F : HabFrame) (e3 : R3) (θ : ℝ) :
    circleFreq τ F e3 (-θ) = circleFreq τ F e3 (2 * π - θ) := by
  unfold circleFreq
  rw [show 2 * π - θ = -θ + 2 * π by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The Hilbert–Schmidt integral of a frame-dependent kernel `K(θ', θ)`. -/
def hsKer (K : ℝ → HabFrame → R3 → ℝ → ℝ → ℂ) (τ : ℝ) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  ∫⁻ θ', ∫⁻ θ, ‖K τ F e3 θ' θ‖ₑ ^ 2 ∂circleMeasure ∂circleMeasure

/-- **Window lemma under a Fourier majorant** (interface for `freeQ`, #1276). -/
theorem window_majorant {N : ℕ} {c : Fin N → R3 → ℂ} (hc : ∀ j, Integrable (c j))
    (M : Fin N → ℝ) (m : Fin N → ℕ) {K : ℝ → HabFrame → R3 → ℝ → ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : ⟪F.e2, e3⟫_ℝ = 0)
    (hK : ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, ∀ θ' θ : ℝ,
      ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ ≤
        ∑ j, M j * (1 + |τ|) ^ m j * ‖planeFT (c j)
          (circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ -
            circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) (-θ'))‖) :
    avgT T (fun τ => dirAvg (hsKer K τ) F e3) ≤
      ENNReal.ofReal (3 / (4 * π * T)) * ∑ j, ENNReal.ofReal
        (N * (M j ^ 2 * (1 + 2 * T) ^ (2 * m j))) * hdotNegOneSq (c j) := by
  set w : Fin N → ℝ := fun j => N * (M j ^ 2 * (1 + 2 * T) ^ (2 * m j)) with hw
  set H : R3 → ℝ≥0∞ := fun ξ => ∑ j, ENNReal.ofReal (w j) * ‖planeFT (c j) ξ‖ₑ ^ 2 with hH
  have hHm : Measurable H := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (((continuous_planeFT (hc j)).eNorm.measurable).pow_const 2)
  -- pointwise: `‖K‖² ≤ H(k(θ) - k(-θ'))`
  have hpt : ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, ∀ θ' θ : ℝ,
      ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ₑ ^ 2 ≤
        H (circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ -
          circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) (-θ')) := by
    intro τ hτ U θ' θ
    set ξ := circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ -
      circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) (-θ')
    have hτ0 : 0 ≤ τ := hT.le.trans hτ.1
    set a : Fin N → ℝ := fun j => M j * (1 + |τ|) ^ m j * ‖planeFT (c j) ξ‖
    have h1 : ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ ^ 2 ≤ (∑ j, a j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ U θ' θ) 2
    have h2 : (∑ j, a j) ^ 2 ≤ N * ∑ j, a j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
      simpa using this
    have h3 : ∀ j, a j ^ 2 ≤ M j ^ 2 * (1 + 2 * T) ^ (2 * m j) * ‖planeFT (c j) ξ‖ ^ 2 := by
      intro j
      have hb : (1 + |τ|) ^ (2 * m j) ≤ (1 + 2 * T) ^ (2 * m j) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [abs_of_nonneg hτ0]; linarith [hτ.2]
      have : a j ^ 2 = M j ^ 2 * (1 + |τ|) ^ (2 * m j) * ‖planeFT (c j) ξ‖ ^ 2 := by
        simp only [a]; ring
      rw [this]
      gcongr
    have h4 : ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ ^ 2 ≤
        ∑ j, w j * ‖planeFT (c j) ξ‖ ^ 2 := by
      refine h1.trans (h2.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hw]
      rw [mul_assoc (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (h3 j) (Nat.cast_nonneg _)
    have hw0 : ∀ j, 0 ≤ w j := fun j => by simp only [hw]; positivity
    calc ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ₑ ^ 2
        = ENNReal.ofReal (‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ENNReal.ofReal (∑ j, w j * ‖planeFT (c j) ξ‖ ^ 2) := ENNReal.ofReal_le_ofReal h4
      _ = H ξ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hw0 j; positivity)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_mul (hw0 j), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  -- reduce to `window_abstract`
  have hred : ∀ τ ∈ Icc T (2 * T), dirAvg (hsKer K τ) F e3 ≤ dirAvg (hsCirc H τ) F e3 := by
    intro τ hτ
    unfold dirAvg
    refine lintegral_mono fun U => ?_
    unfold hsKer hsCirc
    calc ∫⁻ θ', ∫⁻ θ, ‖K τ (F.map (rotU U).symm) ((rotU U).symm e3) θ' θ‖ₑ ^ 2
          ∂circleMeasure ∂circleMeasure
        ≤ ∫⁻ θ', ∫⁻ θ, H (circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ -
            circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) (2 * π - θ'))
            ∂circleMeasure ∂circleMeasure := by
          refine lintegral_mono fun θ' => lintegral_mono fun θ => ?_
          rw [← circleFreq_neg_eq]
          exact hpt τ hτ U θ' θ
      _ = _ := lintegral_circleMeasure_reflect (fun θ' => ∫⁻ θ, H
            (circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ -
              circleFreq τ (F.map (rotU U).symm) ((rotU U).symm e3) θ') ∂circleMeasure)
  calc avgT T (fun τ => dirAvg (hsKer K τ) F e3)
      ≤ avgT T (fun τ => dirAvg (hsCirc H τ) F e3) := by
        unfold avgT
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hred)
    _ ≤ ENNReal.ofReal (3 / (4 * π * T)) * ∫⁻ ξ, (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * H ξ :=
        window_abstract hHm hT F he3 h23
    _ = _ := by
        congr 1
        simp only [hH, Finset.mul_sum]
        have hmj : ∀ j ∈ (Finset.univ : Finset (Fin N)), Measurable fun ξ : R3 =>
            (ENNReal.ofReal (‖ξ‖ ^ 2))⁻¹ * (ENNReal.ofReal (w j) * ‖planeFT (c j) ξ‖ₑ ^ 2) :=
          fun j _ => (measurable_norm.pow_const 2).ennreal_ofReal.inv.mul
            (measurable_const.mul (((continuous_planeFT (hc j)).eNorm.measurable).pow_const 2))
        refine (lintegral_finsetSum Finset.univ hmj).trans (Finset.sum_congr rfl fun j _ => ?_)
        unfold hdotNegOneSq
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ => ?_
        ring

end MathlibExt.Analysis.Scattering.W12WindowMajorant3D
