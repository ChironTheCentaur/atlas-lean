/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: the phase drops out (rung M4c)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Prop. 3.3, for a smooth
compactly supported density: if `Ψ` solves `ζ₀·∇Ψ = -i g` (the Cauchy-transform phase) and
`ξ ⊥ Re ζ₀, Im ζ₀`, then `∫ g e^{Ψ} e^{ix·ξ} = ∫ g e^{ix·ξ}`. This is published mathematics; the
file is a formalization.

Route: `F = e^{Ψ} - 1 - Ψ` has `ζ₀·∇(F e^{ix·ξ}) = -i g (e^{Ψ} - 1) e^{ix·ξ}`, which is compactly
supported; integrate against a cutoff `χ_ρ`, move the derivative onto `χ_ρ` and use the decay
`|Ψ(x)| ≲ 1/|x|` and the growth `∫_{|x| ≤ r} |Ψ| ≲ r`, so the integral is `O(1/ρ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D

open MeasureTheory Metric Real Filter Topology Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-! ## Section 1: decay and `L¹` growth of the Cauchy-transform phase -/

section Decay

variable {ζ0 : Fin 3 → ℂ}

theorem norm_planeMap_le (ζ0 : Fin 3 → ℂ) (hζ : IsUnitCR ζ0) (w : ℂ) :
    ‖planeMap ζ0 w‖ ≤ 2 * ‖w‖ := by
  rw [planeMap_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_reVec hζ, norm_imVec hζ, mul_one, mul_one]
  have h1 := Complex.abs_re_le_norm w
  have h2 := Complex.abs_im_le_norm w
  simp only [Real.norm_eq_abs]; linarith

/-- **Decay**: `|Ψ(x)| ≤ (2π)⁻¹ · 2M/(|x| - ρ) · |B(0, 2ρ)|` for `g` supported in `B(0, ρ)`. -/
theorem norm_cauchyPhase_le_decay (hζ : IsUnitCR ζ0) {g : R3 → ℂ} {ρ M : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (hM : ∀ z, ‖g z‖ ≤ M) {x : R3} (hx : ρ < ‖x‖) :
    ‖cauchyPhase ζ0 g x‖ ≤
      (2 * Real.pi)⁻¹ * ((M * (2 / (‖x‖ - ρ))) * (volume (closedBall (0 : ℂ) (2 * ρ))).toReal) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd : 0 < ‖x‖ - ρ := by linarith
  set c := M * (2 / (‖x‖ - ρ)) with hc
  have hc0 : 0 ≤ c := by positivity
  set S := closedBall (projC ζ0 x) (2 * ρ) with hS
  have hbound : ∀ w : ℂ, ‖w⁻¹ * g (x - planeMap ζ0 w)‖ ≤ S.indicator (fun _ ↦ c) w := by
    intro w
    by_cases h : ‖x - planeMap ζ0 w‖ ≤ ρ
    · have hwS : w ∈ S := by
        rw [hS, mem_closedBall, dist_eq_norm]; exact (norm_le_of_near hζ h).1
      rw [indicator_of_mem hwS, norm_mul, norm_inv]
      have h1 : ‖x‖ ≤ ‖x - planeMap ζ0 w‖ + ‖planeMap ζ0 w‖ := by
        simpa using norm_add_le (x - planeMap ζ0 w) (planeMap ζ0 w)
      have h2 := norm_planeMap_le ζ0 hζ w
      have hw : (‖x‖ - ρ) / 2 ≤ ‖w‖ := by linarith
      have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
      calc ‖w‖⁻¹ * ‖g (x - planeMap ζ0 w)‖ ≤ ((‖x‖ - ρ) / 2)⁻¹ * M := by
            gcongr
            · exact hM _
        _ = c := by rw [hc]; field_simp
    · rw [hρ _ (lt_of_not_ge h), mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hc0) _
  have hint : Integrable (S.indicator fun _ ↦ c) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hI : ‖∫ w : ℂ, w⁻¹ * g (x - planeMap ζ0 w)‖ ≤
      c * (volume (closedBall (0 : ℂ) (2 * ρ))).toReal := by
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
      Measure.addHaar_closedBall_center, mul_comm]
  rw [cauchyPhase_eq]
  simp only
  rw [norm_mul]
  have h2pi : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  gcongr

theorem integrable_of_bounded_support {g : R3 → ℂ} (hg : Continuous g) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 ρ)
    fun z hz ↦ hρ z (by simpa [mem_closedBall_zero_iff, not_le] using hz))

/-- **`L¹` growth on balls**: `∫_{|x| ≤ r} |Ψ| ≤ (2π)⁻¹ ‖g‖₁ ∫_{|w| ≤ 2r + 2ρ} |w|⁻¹`. -/
theorem integral_norm_cauchyPhase_le (hζ : IsUnitCR ζ0) {g : R3 → ℂ} (hg : Continuous g)
    {ρ M : ℝ} (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (hM : ∀ z, ‖g z‖ ≤ M) (r : ℝ) :
    ∫ x in closedBall (0 : R3) r, ‖cauchyPhase ζ0 g x‖ ≤
      (2 * Real.pi)⁻¹ * ((∫ z, ‖g z‖) * ∫ w in closedBall (0 : ℂ) (2 * r + 2 * ρ), ‖w‖⁻¹) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set B := closedBall (0 : R3) r with hB
  set r' := 2 * r + 2 * ρ with hr'
  set ind : ℂ → ℝ := (closedBall (0 : ℂ) r').indicator (fun w ↦ ‖w‖⁻¹) with hind
  have hind0 : ∀ w, 0 ≤ ind w := fun w ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) w
  have hindi : Integrable ind volume :=
    (integrableOn_inv_norm r').integrable_indicator measurableSet_closedBall
  have hgint := integrable_of_bounded_support hg hρ
  set k : R3 × ℂ → ℝ := fun p ↦
    B.indicator (fun _ ↦ (1 : ℝ)) p.1 * (‖p.2‖⁻¹ * ‖g (p.1 - planeMap ζ0 p.2)‖) with hk
  have hk0 : ∀ p, 0 ≤ k p := fun p ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (by positivity)
  have hkm : AEStronglyMeasurable k (volume.prod volume) := by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact (measurable_const.indicator measurableSet_closedBall).comp measurable_fst
    · exact (continuous_norm.measurable.comp measurable_snd).inv.mul
        (hg.norm.comp (continuous_fst.sub ((planeL ζ0).continuous.comp continuous_snd))).measurable
  have hdom : Integrable (fun p : R3 × ℂ ↦ B.indicator (fun _ ↦ M) p.1 * ind p.2)
      (volume.prod volume) :=
    Integrable.mul_prod ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall) hindi
  have hki : Integrable k (volume.prod volume) := by
    refine hdom.mono' hkm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hk0 p)]
    by_cases hp : p.1 ∈ B
    · simp only [k, indicator_of_mem hp, one_mul]
      have hx : 2 * ‖p.1‖ + 2 * ρ ≤ r' := by
        rw [hB, mem_closedBall_zero_iff] at hp; rw [hr']; linarith
      have := norm_kernel_le hζ hρ hM hx p.2
      rw [norm_smul, norm_inv] at this
      exact this
    · simp [k, indicator_of_notMem hp]
  -- step A/B: pointwise bound, integrate
  have hA : ∀ x, B.indicator (fun x ↦ ‖cauchyPhase ζ0 g x‖) x ≤
      (2 * Real.pi)⁻¹ * ∫ w, k (x, w) := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      simp only [k, indicator_of_mem hx, one_mul]
      rw [cauchyPhase_eq]
      simp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; funext w; rw [norm_mul, norm_inv]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (by positivity) (integral_nonneg fun w ↦ hk0 _)
  have hB1 : ∫ x in B, ‖cauchyPhase ζ0 g x‖ ≤ ∫ x, (2 * Real.pi)⁻¹ * ∫ w, k (x, w) := by
    rw [← integral_indicator measurableSet_closedBall]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x ↦
      indicator_nonneg (fun _ _ ↦ norm_nonneg _) x) (hki.integral_prod_left.const_mul _)
      (Eventually.of_forall hA)
  -- step C: swap
  rw [integral_const_mul] at hB1
  have hC : ∫ x, ∫ w, k (x, w) = ∫ w, ∫ x, k (x, w) :=
    integral_integral_swap (f := fun x w ↦ k (x, w)) hki
  -- step D: inner bound
  have hD : ∀ w, ∫ x, k (x, w) ≤ ind w * ∫ z, ‖g z‖ := by
    intro w
    by_cases hw : ‖w‖ ≤ r'
    · have hwm : w ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 hw
      rw [hind, indicator_of_mem hwm]
      have hint : Integrable (fun x ↦ ‖w‖⁻¹ * ‖g (x - planeMap ζ0 w)‖) volume :=
        ((hgint.comp_sub_right (planeMap ζ0 w)).norm).const_mul _
      refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ hk0 _) hint
        (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq ?_)
      · simp only [k]
        have := indicator_le_self' (s := B) (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x
        have h0 : 0 ≤ ‖w‖⁻¹ * ‖g (x - planeMap ζ0 w)‖ := by positivity
        nlinarith
      · rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ ‖g z‖)]
    · have hz : ∀ x, k (x, w) = 0 := by
        intro x
        by_cases hx : x ∈ B
        · simp only [k, indicator_of_mem hx, one_mul]
          by_cases hn : ‖x - planeMap ζ0 w‖ ≤ ρ
          · exfalso
            have := (norm_le_of_near hζ hn).2
            rw [hB, mem_closedBall_zero_iff] at hx; rw [hr'] at hw; linarith
          · rw [hρ _ (lt_of_not_ge hn), norm_zero, mul_zero]
        · simp [k, indicator_of_notMem hx]
      simp only [hz, integral_zero]
      exact mul_nonneg (hind0 w) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hE : ∫ w, ∫ x, k (x, w) ≤ ∫ w, ind w * ∫ z, ‖g z‖ :=
    integral_mono_of_nonneg (Eventually.of_forall fun w ↦ integral_nonneg fun x ↦ hk0 _)
      (hindi.mul_const _) (Eventually.of_forall hD)
  rw [integral_mul_const, hind, integral_indicator measurableSet_closedBall] at hE
  rw [hC] at hB1
  refine hB1.trans ?_
  rw [mul_comm (∫ z, ‖g z‖)]
  gcongr

/-- `∫_{|w| ≤ R} |w|⁻¹ = R ∫_{|w| ≤ 1} |w|⁻¹` (scaling). -/
theorem integral_inv_norm_closedBall {R : ℝ} (hR : 0 < R) :
    ∫ w in closedBall (0 : ℂ) R, ‖w‖⁻¹ = R * ∫ w in closedBall (0 : ℂ) 1, ‖w‖⁻¹ := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  set f := (closedBall (0 : ℂ) R).indicator (fun w : ℂ ↦ ‖w‖⁻¹)
  have hs := Measure.integral_comp_smul (volume : Measure ℂ) f R
  have he : (fun u : ℂ ↦ f (R • u)) =
      fun u ↦ R⁻¹ * (closedBall (0 : ℂ) 1).indicator (fun w : ℂ ↦ ‖w‖⁻¹) u := by
    funext u
    have hn : ‖R • u‖ = R * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    by_cases hu : ‖u‖ ≤ 1
    · have : R • u ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, hn]; nlinarith [norm_nonneg u]
      simp only [f]
      rw [indicator_of_mem this, indicator_of_mem (mem_closedBall_zero_iff.2 hu), hn, mul_inv]
    · have : R • u ∉ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, hn]; intro h; exact hu (by nlinarith)
      simp only [f]
      rw [indicator_of_notMem this, indicator_of_notMem (by simpa using hu), mul_zero]
  rw [he, integral_const_mul, Complex.finrank_real_complex, smul_eq_mul] at hs
  have hR2 : |(R ^ 2)⁻¹| = (R ^ 2)⁻¹ := abs_of_pos (by positivity)
  rw [hR2] at hs
  set I1 := ∫ u, (closedBall (0 : ℂ) 1).indicator (fun w : ℂ ↦ ‖w‖⁻¹) u
  set If := ∫ x, f x
  have hR0 : R ≠ 0 := hR.ne'
  field_simp at hs
  linarith [hs]

end Decay

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
