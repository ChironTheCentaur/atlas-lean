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

## Main results

* `norm_cauchyPhase_le_decay`, `integral_norm_cauchyPhase_le`: decay and `L¹` growth of the
  Cauchy-transform phase.
* `cutR`, `exists_pd_cutR_le`: the scaled cutoff with `|∇χ_ρ| ≤ C/ρ`.
* `integral_mul_exp_cauchyPhase`: the smooth Prop. 3.3.
* `kuPhase_add_kuPhase_neg`: the two KU phases add up to `Φ_{ζ₀}[-i ζ₀·(A₁♯ - A₂♯)]`.
* `integral_zeta_W_exp_eq_zero` (headline): under the hypotheses of rung M4b,
  `∫ ζ₀·(A₁ - A₂) e^{ix·ξ} = 0` for every `ξ ⊥ Re ζ₀, Im ζ₀`. Rung M4d turns this into
  `CurlEqDistr A₁ A₂`.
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

/-! ## Section 2: the scaled cutoff `χ_ρ(x) = χ₁(x/ρ)` -/

section Cut

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (cutoff contDiff_cutoff hasCompactSupport_cutoff tsupport_cutoff cutoff_eq_one cutoff_eq_zero
    pd_cutoff_eq_zero pd_eq_zero_of_notMem_tsupport continuous_pd hasCompactSupport_pd)

/-- The unit cutoff: `1` on `closedBall 0 1`, `0` off `closedBall 0 2`. -/
def cut1 : R3 → ℂ := cutoff (r₁ := 1) (r₂ := 2) one_pos one_lt_two

/-- `χ_ρ(x) = χ₁(x/ρ)`. -/
def cutR (ρ : ℝ) : R3 → ℂ := fun y ↦ 1 * cut1 (ρ⁻¹ • y)

theorem contDiff_cut1 : ContDiff ℝ (⊤ : ℕ∞) cut1 := contDiff_cutoff _ _

theorem contDiff_cutR (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutR ρ) :=
  contDiff_const.mul (contDiff_cut1.comp (contDiff_const_smul _))

theorem cutR_eq_one {ρ : ℝ} (hρ : 0 < ρ) {y : R3} (hy : ‖y‖ ≤ ρ) : cutR ρ y = 1 := by
  rw [cutR, cut1, cutoff_eq_one, one_mul]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
  rw [inv_mul_le_iff₀ hρ]; linarith

theorem cutR_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {y : R3} (hy : 2 * ρ < ‖y‖) : cutR ρ y = 0 := by
  rw [cutR, cut1, cutoff_eq_zero, mul_zero]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, not_le,
    lt_inv_mul_iff₀ hρ]
  linarith

theorem hasCompactSupport_cutR {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (cutR ρ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * ρ)) fun y hy ↦
    cutR_eq_zero hρ (by simpa [mem_closedBall_zero_iff, not_le] using hy)

theorem pd_cutR (ρ : ℝ) (j : Fin 3) (y : R3) :
    pd j (cutR ρ) y = (1 * ρ⁻¹) * pd j cut1 (ρ⁻¹ • y) := by
  have := pd_scale (contDiff_cut1.differentiable (by simp)) 1 ρ j
  exact congrFun this y

/-- `|∇χ_ρ| ≤ C/ρ`, supported in the annulus `ρ ≤ |x| ≤ 2ρ`. -/
theorem exists_pd_cutR_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (j : Fin 3) (y : R3),
      ‖pd j (cutR ρ) y‖ ≤ C * ρ⁻¹ ∧ (‖y‖ < ρ → pd j (cutR ρ) y = 0) ∧
      (2 * ρ < ‖y‖ → pd j (cutR ρ) y = 0) := by
  have hb : ∀ j, ∃ C, ∀ x, ‖pd j cut1 x‖ ≤ C := fun j ↦
    (continuous_pd contDiff_cut1 j).bounded_above_of_compact_support
      (hasCompactSupport_pd (hasCompactSupport_cutoff _ _) j)
  choose C hC using hb
  refine ⟨max 0 (C 0 + C 1 + C 2), le_max_left _ _, fun ρ hρ j y ↦ ⟨?_, fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · rw [pd_cutR, norm_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ).le,
      mul_comm]
    have hn : ∀ k, 0 ≤ C k := fun k ↦ (norm_nonneg _).trans (hC k 0)
    gcongr
    refine le_max_of_le_right ?_
    fin_cases j <;> simp <;> linarith [hC 0 (ρ⁻¹ • y), hC 1 (ρ⁻¹ • y), hC 2 (ρ⁻¹ • y),
      hn 0, hn 1, hn 2]
  · rw [pd_cutR, cut1, pd_cutoff_eq_zero, mul_zero]
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ]
    linarith
  · rw [pd_cutR, pd_eq_zero_of_notMem_tsupport, mul_zero]
    intro h
    have := tsupport_cutoff one_pos one_lt_two h
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ] at this
    linarith

end Cut

/-! ## Section 3: the smooth Prop. 3.3 -/

section Smooth

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D (ez linZ_apply pd_ez contDiff_ez)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (pd_mul continuous_pd hasCompactSupport_pd)

theorem isUnitCR_of_isCRZeta {ζ0 : Fin 3 → ℂ} (hζ : IsCRZeta ζ0 1) : IsUnitCR ζ0 := by
  have := isUnitCR_kuUnit hζ
  have e : kuUnit ζ0 1 = ζ0 := funext fun j ↦ by simp [kuUnit]
  rwa [e] at this

theorem ez_I_mul (ξ : R3) (x : R3) :
    ez (fun j ↦ Complex.I * (ξ j : ℂ)) x =
      Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) := by
  rw [ez, linZ_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem norm_exp_I_mul_sum (ξ : R3) (x : R3) :
    ‖Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

theorem sum_zeta_mul_xi {ζ0 : Fin 3 → ℂ} {ξ : R3} (hr : ∑ j, ξ j * (ζ0 j).re = 0)
    (hi : ∑ j, ξ j * (ζ0 j).im = 0) : ∑ j, ζ0 j * (Complex.I * (ξ j : ℂ)) = 0 := by
  have h : ∑ j, ζ0 j * (ξ j : ℂ) = 0 := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re]
      simpa [mul_comm] using hr
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Complex.zero_im]
      simpa [mul_comm] using hi
  calc ∑ j, ζ0 j * (Complex.I * (ξ j : ℂ)) = Complex.I * ∑ j, ζ0 j * (ξ j : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = 0 := by rw [h, mul_zero]

theorem norm_exp_sub_one_sub_le (z : ℂ) : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  simpa [Finset.sum_range_succ, sub_sub] using this

/-- **KU Prop. 3.3, smooth case.** For `g` smooth with compact support, `Ψ` the Cauchy-transform
solution of `ζ₀·∇Ψ = -i g` and `ξ ⊥ Re ζ₀, Im ζ₀`: `∫ g e^{Ψ} e^{ix·ξ} = ∫ g e^{ix·ξ}`. -/
theorem integral_mul_exp_cauchyPhase {ζ0 : Fin 3 → ℂ} (hζ : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (cauchyPhase ζ0 (fun y ↦ -Complex.I * g y) x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) := by
  have hu := isUnitCR_of_isCRZeta hζ
  set h : R3 → ℂ := fun y ↦ -Complex.I * g y with hhdef
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_const.mul hg
  have hhc : HasCompactSupport h := hgc.mul_left
  set Ψ := cauchyPhase ζ0 h with hΨdef
  have hΨs : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_cauchyPhase hu hh hhc
  have htr : ∀ x, ∑ j, ζ0 j * pd j Ψ x = h x := dbar_cauchyPhase hu hh hhc
  obtain ⟨ρ₀', hρ₀', -⟩ := exists_radius hhc
  set ρ₀ := max ρ₀' 1 with hρ₀def
  have hρ₀pos : 0 < ρ₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρ₀ : ∀ z, ρ₀ < ‖z‖ → h z = 0 := fun z hz ↦ hρ₀' z ((le_max_left _ _).trans_lt hz)
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have hMh0 : 0 ≤ Mh := (norm_nonneg _).trans (hMh 0)
  obtain ⟨C₁, hC₁, hsup⟩ := exists_norm_cauchyPhase_le ρ₀
  have hΨb : ∀ x, ‖Ψ x‖ ≤ C₁ * Mh := hsup ζ0 hu h Mh hh.continuous hρ₀ hMh
  set MΨ := C₁ * Mh with hMΨ
  set κ : Fin 3 → ℂ := fun j ↦ Complex.I * (ξ j : ℂ) with hκdef
  have hκ : ∑ j, ζ0 j * κ j = 0 := sum_zeta_mul_xi hr hi
  have he : ∀ x, Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) = ez κ x := fun x ↦
    (ez_I_mul ξ x).symm
  have hen : ∀ x, ‖ez κ x‖ = 1 := fun x ↦ by rw [← he]; exact norm_exp_I_mul_sum ξ x
  simp_rw [he]
  -- F and H
  set F : R3 → ℂ := fun y ↦ Complex.exp (Ψ y) - 1 - Ψ y with hFdef
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    ((Complex.contDiff_exp.comp hΨs).sub contDiff_const).sub hΨs
  have hpdF : ∀ j x, pd j F x = (Complex.exp (Ψ x) - 1) * pd j Ψ x := by
    intro j x
    have hd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x := ((hΨs.differentiable (by simp)) x).hasFDerivAt
    have h1 := (((Complex.hasDerivAt_exp (Ψ x)).comp_hasFDerivAt x hd).sub_const 1).sub hd
    have hF' : F = ((fun x ↦ (Complex.exp ∘ Ψ) x - 1) - Ψ) := rfl
    rw [pd, hF', h1.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, pd]
    ring
  set H : R3 → ℂ := fun y ↦ F y * ez κ y with hHdef
  have hHs : ContDiff ℝ (⊤ : ℕ∞) H := hFs.mul (contDiff_ez κ)
  have hD : ∀ x, ∑ j, ζ0 j * pd j H x = (Complex.exp (Ψ x) - 1) * h x * ez κ x := by
    intro x
    have e : ∀ j, pd j H x = F x * (κ j * ez κ x) + (Complex.exp (Ψ x) - 1) * pd j Ψ x * ez κ x :=
      fun j ↦ by rw [pd_mul hFs (contDiff_ez κ), pd_ez, hpdF]
    simp only [e, mul_add, Finset.sum_add_distrib]
    rw [← htr x]
    have e1 : ∑ j, ζ0 j * (F x * (κ j * ez κ x)) = F x * ez κ x * ∑ j, ζ0 j * κ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have e2 : ∑ j, ζ0 j * ((Complex.exp (Ψ x) - 1) * pd j Ψ x * ez κ x) =
        (Complex.exp (Ψ x) - 1) * ez κ x * ∑ j, ζ0 j * pd j Ψ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [e1, e2, hκ]; ring
  -- reduce to `∫ ζ₀·∇H = 0`
  have hgi1 : Integrable (fun x ↦ g x * Complex.exp (Ψ x) * ez κ x) volume :=
    ((hg.continuous.mul (Complex.continuous_exp.comp hΨs.continuous)).mul
      (contDiff_ez κ).continuous).integrable_of_hasCompactSupport (hgc.mul_right.mul_right)
  have hgi2 : Integrable (fun x ↦ g x * ez κ x) volume :=
    (hg.continuous.mul (contDiff_ez κ).continuous).integrable_of_hasCompactSupport hgc.mul_right
  rw [← sub_eq_zero, ← integral_sub hgi1 hgi2]
  have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hconv : (fun x ↦ g x * Complex.exp (Ψ x) * ez κ x - g x * ez κ x) =
      fun x ↦ Complex.I * ∑ j, ζ0 j * pd j H x := by
    funext x; rw [hD x]
    simp only [hhdef]
    linear_combination (-(Complex.exp (Ψ x) - 1) * g x * ez κ x) * hII
  rw [hconv, integral_const_mul, mul_eq_zero]
  right
  set J := ∫ x, ∑ j, ζ0 j * pd j H x with hJ
  -- the bound `‖J‖ ≤ f ρ`
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_pd_cutR_le
  set V₀ := (volume (closedBall (0 : ℂ) (2 * ρ₀))).toReal with hV₀
  set I₁ := ∫ w in closedBall (0 : ℂ) 1, ‖w‖⁻¹ with hI₁
  set Lh := ∫ z, ‖h z‖ with hLh
  have hV₀0 : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_closedBall fun w _ ↦
    inv_nonneg.2 (norm_nonneg w)
  have hLh0 : 0 ≤ Lh := integral_nonneg fun _ ↦ norm_nonneg _
  set f : ℝ → ℝ := fun ρ ↦ 6 * (Cχ * ρ⁻¹ * (Real.exp MΨ *
      ((2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀)))) *
      ((2 * Real.pi)⁻¹ * (Lh * ((2 * (2 * ρ) + 2 * ρ₀) * I₁))) with hf
  have hfb : ∀ ρ, 2 * ρ₀ ≤ ρ → ‖J‖ ≤ f ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith
    -- step 1: insert the cutoff
    have h1 : J = ∫ x, cutR ρ x * ∑ j, ζ0 j * pd j H x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      by_cases hx : ‖x‖ ≤ ρ
      · rw [cutR_eq_one hρ0 hx, one_mul]
      · rw [hD x, hρ₀ x (by linarith), mul_zero, zero_mul, mul_zero]
    -- step 2: split the sum
    have hint : ∀ j, Integrable (fun x ↦ cutR ρ x * pd j H x) volume := fun j ↦
      ((contDiff_cutR ρ).continuous.mul (continuous_pd hHs j)).integrable_of_hasCompactSupport
        (hasCompactSupport_cutR hρ0).mul_right
    have h2 : (∫ x, cutR ρ x * ∑ j, ζ0 j * pd j H x) =
        ∑ j, ζ0 j * ∫ x, cutR ρ x * pd j H x := by
      have e : (fun x ↦ cutR ρ x * ∑ j, ζ0 j * pd j H x) =
          fun x ↦ ∑ j, ζ0 j * (cutR ρ x * pd j H x) := by
        funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [e, integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    -- step 3: integrate by parts
    have h3 : ∀ j, ∫ x, cutR ρ x * pd j H x = -∫ x, pd j (cutR ρ) x * H x := by
      intro j
      have hcd := (contDiff_cutR ρ).differentiable (by simp)
      have hHd := hHs.differentiable (by simp)
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (((continuous_pd (contDiff_cutR ρ) j).mul hHs.continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_pd (hasCompactSupport_cutR hρ0) j).mul_right)
        (hint j)
        (((contDiff_cutR ρ).continuous.mul hHs.continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_cutR hρ0).mul_right)
        (fun x _ ↦ hcd x) (fun x _ ↦ hHd x)
    -- step 4: the annulus estimate
    set c := Cχ * ρ⁻¹ * (Real.exp MΨ * ((2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀))) with hc
    have hc0 : 0 ≤ c := by positivity
    set L := (2 * Real.pi)⁻¹ * (Lh * ((2 * (2 * ρ) + 2 * ρ₀) * I₁)) with hL
    have hΨL : ∫ x in closedBall (0 : R3) (2 * ρ), ‖Ψ x‖ ≤ L := by
      have := integral_norm_cauchyPhase_le hu hh.continuous hρ₀ hMh (2 * ρ)
      rwa [integral_inv_norm_closedBall (by positivity)] at this
    have hpt : ∀ j x, ‖pd j (cutR ρ) x * H x‖ ≤
        c * (closedBall (0 : R3) (2 * ρ)).indicator (fun x ↦ ‖Ψ x‖) x := by
      intro j x
      obtain ⟨hb, hz1, hz2⟩ := hcut ρ hρ0 j x
      by_cases hx1 : ‖x‖ < ρ
      · rw [hz1 hx1, zero_mul, norm_zero]
        exact mul_nonneg hc0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      by_cases hx2 : 2 * ρ < ‖x‖
      · rw [hz2 hx2, zero_mul, norm_zero]
        exact mul_nonneg hc0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      push Not at hx1 hx2
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx2), norm_mul]
      have hxρ : ρ₀ < ‖x‖ := by linarith
      have hdec := norm_cauchyPhase_le_decay hu hρ₀ hMh hxρ
      have hq : 2 / (‖x‖ - ρ₀) ≤ 4 * ρ⁻¹ := by
        rw [div_le_iff₀ (by linarith)]
        rw [show 4 * ρ⁻¹ * (‖x‖ - ρ₀) = 4 * (‖x‖ - ρ₀) / ρ by field_simp]
        rw [le_div_iff₀ hρ0]; linarith
      have hdec' : ‖Ψ x‖ ≤ (2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀) := by
        refine hdec.trans ?_
        gcongr
      have hHx : ‖H x‖ ≤ Real.exp MΨ * ((2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀)) * ‖Ψ x‖ := by
        simp only [hHdef, norm_mul, hen, mul_one]
        refine (norm_exp_sub_one_sub_le (Ψ x)).trans ?_
        have hE : Real.exp ‖Ψ x‖ ≤ Real.exp MΨ := Real.exp_le_exp.2 (hΨb x)
        have hn := norm_nonneg (Ψ x)
        calc ‖Ψ x‖ ^ 2 * Real.exp ‖Ψ x‖ = ‖Ψ x‖ * Real.exp ‖Ψ x‖ * ‖Ψ x‖ := by ring
          _ ≤ ((2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀)) * Real.exp MΨ * ‖Ψ x‖ := by gcongr
          _ = _ := by ring
      calc ‖pd j (cutR ρ) x‖ * ‖H x‖ ≤ (Cχ * ρ⁻¹) *
            (Real.exp MΨ * ((2 * Real.pi)⁻¹ * (Mh * (4 * ρ⁻¹) * V₀)) * ‖Ψ x‖) := by
            gcongr
        _ = c * ‖Ψ x‖ := by rw [hc]; ring
    have hj : ∀ j, ‖∫ x, pd j (cutR ρ) x * H x‖ ≤ c * L := by
      intro j
      have hii : Integrable (fun x ↦ c * (closedBall (0 : R3) (2 * ρ)).indicator
          (fun x ↦ ‖Ψ x‖) x) volume :=
        ((hΨs.continuous.norm.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)).integrable_indicator
          measurableSet_closedBall).const_mul c
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _) hii
        (Eventually.of_forall (hpt j))).trans ?_
      rw [integral_const_mul, integral_indicator measurableSet_closedBall]
      gcongr
    rw [h1, h2]
    simp only [h3, mul_neg, Finset.sum_neg_distrib, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖ζ0 j * ∫ x, pd j (cutR ρ) x * H x‖ ≤ ∑ _j : Fin 3, 2 * (c * L) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_two_of_isUnitCR hu j) (hj j) (norm_nonneg _) (by norm_num)
      _ = f ρ := by simp [hf, hc, hL]; ring
  -- `f ρ → 0`
  have hft : Tendsto f atTop (𝓝 0) := by
    set c₀ := 6 * (Cχ * (Real.exp MΨ * ((2 * Real.pi)⁻¹ * (Mh * 4 * V₀)))) *
      ((2 * Real.pi)⁻¹ * (Lh * I₁)) with hc₀
    have ht : Tendsto (fun ρ : ℝ ↦ c₀ * (4 * ρ⁻¹ + 2 * ρ₀ * ρ⁻¹ ^ 2)) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.const_mul 4).add
        ((tendsto_inv_atTop_zero.pow 2).const_mul (2 * ρ₀))).const_mul c₀
      simpa using this
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    simp only [hf, hc₀]
    field_simp
    ring
  have hle : ‖J‖ ≤ 0 :=
    ge_of_tendsto hft (by filter_upwards [eventually_ge_atTop (2 * ρ₀)] with ρ hρ using hfb ρ hρ)
  exact norm_le_zero_iff.1 hle

end Smooth

/-! ## Section 4: the two KU phases add up to one Cauchy transform -/

section PhaseSum

theorem mollR_neg (ε : ℝ) (f : R3 → ℂ) :
    mollR ε (fun x ↦ -f x) = fun x ↦ -mollR ε f x := by
  funext x; simp [mollR, convolution_def, integral_neg]

theorem planeMap_neg_dir (ζ0 : Fin 3 → ℂ) (w : ℂ) : planeMap (-ζ0) w = planeMap ζ0 (-w) := by
  have h1 : reVec (-ζ0) = -reVec ζ0 := by ext j; simp [reVec]
  have h2 : imVec (-ζ0) = -imVec ζ0 := by ext j; simp [imVec]
  rw [planeMap_apply, planeMap_apply, h1, h2]
  simp [smul_neg]

/-- `Φ_{-ζ₀}[g] = -Φ_{ζ₀}[g]` (substitute `w ↦ -w`). -/
theorem cauchyPhase_neg_dir (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) :
    cauchyPhase (-ζ0) g x = -cauchyPhase ζ0 g x := by
  simp only [cauchyPhase, planeMap_neg_dir]
  have h := integral_neg_eq_self (fun w : ℂ ↦ g (x - planeMap ζ0 w) / (-w)) volume
  simp only [neg_neg] at h
  rw [h]
  simp only [div_neg, integral_neg, mul_neg]

theorem bounded_of_radius {g : R3 → ℂ} (hg : Continuous g) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) : ∃ M, ∀ z, ‖g z‖ ≤ M :=
  hg.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall 0 ρ)
    fun z hz ↦ hρ z (by simpa [mem_closedBall_zero_iff, not_le] using hz))

theorem cauchyPhase_sub {ζ0 : Fin 3 → ℂ} (hu : IsUnitCR ζ0) {g₁ g₂ : R3 → ℂ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) {ρ : ℝ} (hρ₁ : ∀ z, ρ < ‖z‖ → g₁ z = 0)
    (hρ₂ : ∀ z, ρ < ‖z‖ → g₂ z = 0) (x : R3) :
    cauchyPhase ζ0 (fun y ↦ g₁ y - g₂ y) x = cauchyPhase ζ0 g₁ x - cauchyPhase ζ0 g₂ x := by
  obtain ⟨M₁, hM₁⟩ := bounded_of_radius h₁ hρ₁
  obtain ⟨M₂, hM₂⟩ := bounded_of_radius h₂ hρ₂
  simp only [cauchyPhase_eq]
  rw [← mul_sub, ← integral_sub (integrable_kernel hu h₁ hρ₁ hM₁ x)
    (integrable_kernel hu h₂ hρ₂ hM₂ x)]
  congr 2; funext w; ring

/-- **The phase sum**: `kuPhase ζ₀ 1 ε A₁ + kuPhase (-ζ₀) 1 ε (-A₂) = Φ_{ζ₀}[-i ζ₀·(A₁♯ - A₂♯)]`. -/
theorem kuPhase_add_kuPhase_neg {ζ0 : Fin 3 → ℂ} (hζ : IsCRZeta ζ0 1) {R ε : ℝ} (hε : 0 < ε)
    {A₁ A₂ : Fin 3 → R3 → ℂ} (hA₁ : ∀ j, IsBddMagPot R (A₁ j))
    (hA₂ : ∀ j, IsBddMagPot R (A₂ j)) (x : R3) :
    kuPhase ζ0 1 ε A₁ x + kuPhase (-ζ0) 1 ε (-A₂) x =
      cauchyPhase ζ0 (fun y ↦ -Complex.I *
        ∑ j, ζ0 j * (mollR ε (A₁ j) y - mollR ε (A₂ j) y)) x := by
  have hu := isUnitCR_of_isCRZeta hζ
  have k1 : kuUnit ζ0 1 = ζ0 := funext fun j ↦ by simp [kuUnit]
  have k2 : kuUnit (-ζ0) 1 = -ζ0 := funext fun j ↦ by simp [kuUnit]
  set g₁ : R3 → ℂ := fun y ↦ -Complex.I * ∑ j, ζ0 j * mollR ε (A₁ j) y with hg₁
  set g₂ : R3 → ℂ := fun y ↦ -Complex.I * ∑ j, ζ0 j * mollR ε (A₂ j) y with hg₂
  have e1 : kuPhase ζ0 1 ε A₁ = cauchyPhase ζ0 g₁ := by rw [kuPhase, k1]
  have e2 : kuPhase (-ζ0) 1 ε (-A₂) = cauchyPhase (-ζ0) g₂ := by
    rw [kuPhase, k2]
    congr 1; funext y
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : mollR ε ((-A₂) j) = fun x ↦ -mollR ε (A₂ j) x := mollR_neg ε (A₂ j)
    rw [this]; simp
  have hloc : ∀ {A : Fin 3 → R3 → ℂ}, (∀ j, IsBddMagPot R (A j)) → ∀ j,
      LocallyIntegrable (A j) volume := fun h j ↦ (h j).1.locallyIntegrable (by norm_num)
  have hc : ∀ {A : Fin 3 → R3 → ℂ}, (∀ j, IsBddMagPot R (A j)) →
      Continuous (fun y ↦ -Complex.I * ∑ j, ζ0 j * mollR ε (A j) y) := fun h ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (contDiff_mollR ε (hloc h j)).continuous)
  have hz : ∀ {A : Fin 3 → R3 → ℂ}, (∀ j, IsBddMagPot R (A j)) → ∀ z : R3, R + ε < ‖z‖ →
      (-Complex.I * ∑ j, ζ0 j * mollR ε (A j) z) = 0 := fun h z hz ↦ by
    simp [mollR_eq_zero hε (h _).2 hz]
  rw [e1, e2, cauchyPhase_neg_dir, ← sub_eq_add_neg,
    ← cauchyPhase_sub hu (hc hA₁) (hc hA₂) (hz hA₁) (hz hA₂)]
  congr 1; funext y
  simp only [mul_sub, Finset.sum_sub_distrib]

end PhaseSum

/-! ## Section 5: `ζ₀·(A₁ - A₂)` has vanishing Fourier transform on `(Re ζ₀, Im ζ₀)^⊥` -/

section Fourier

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D
  (N2 N2_nonneg N2_le_of_bound integral_norm_mul_le tendsto_phase_integral)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
  (kuMoll kuScale kuScale_pos kuScale_le_one tendsto_kuScale tendsto_kuMoll_defect)

theorem integrable_of_isBddMagPot {R : ℝ} {f : R3 → ℂ} (hf : IsBddMagPot R f) :
    Integrable f volume := by
  have h1 : f =ᵐ[volume] (closedBall (0 : R3) R).indicator f := by
    filter_upwards [hf.2] with x hx
    by_cases h : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 := (hf.1.restrict (closedBall (0 : R3) R)).mono_exponent (p := 1) le_top
  have h3 := (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 h2
  exact memLp_one_iff_integrable.1 ((memLp_congr_ae h1).2 h3)

/-- The mollification defect `f - f♯` is in `L¹`, with `‖f - f♯‖₁ ≤ |B(0, R+1)|^{1/2} ‖f - f♯‖₂`. -/
theorem integral_norm_moll_defect_le {R ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f : R3 → ℂ}
    (hf : IsBddMagPot R f) :
    Integrable (fun x ↦ f x - mollR ε f x) volume ∧
      ∫ x, ‖f x - mollR ε f x‖ ≤ N2 (fun x ↦ f x - mollR ε f x) *
        (1 * (volume (closedBall (0 : R3) (R + 1))).toReal ^ (1 / 2 : ℝ)) := by
  set d : R3 → ℂ := fun x ↦ f x - mollR ε f x with hd
  have hloc : LocallyIntegrable f volume := hf.1.locallyIntegrable (by norm_num)
  have hdm : MemLp d 2 volume :=
    (memLp_two_of_isBddMagPot hf).sub ((contDiff_mollR ε hloc).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_mollR hε hf.2))
  set B := closedBall (0 : R3) (R + 1) with hB
  set χ : R3 → ℂ := B.indicator (fun _ ↦ (1 : ℂ)) with hχ
  have hχb := N2_le_of_bound (f := χ) (M := 1) (ρ := R + 1)
    ((aestronglyMeasurable_const.indicator measurableSet_closedBall)) zero_le_one
    (fun x ↦ by
      by_cases hx : x ∈ B
      · simp [χ, indicator_of_mem hx]
      · simp [χ, indicator_of_notMem hx])
    (fun x hx ↦ indicator_of_notMem hx _)
  obtain ⟨hi, hle⟩ := integral_norm_mul_le hdm hχb.1
  have hae : (fun x ↦ ‖d x‖ * ‖χ x‖) =ᵐ[volume] fun x ↦ ‖d x‖ := by
    filter_upwards [hf.2] with x hx
    by_cases hxB : x ∈ B
    · simp [χ, indicator_of_mem hxB]
    · have hx' : R + 1 < ‖x‖ := by simpa [hB, mem_closedBall_zero_iff, not_le] using hxB
      have h1 : f x = 0 := hx (by
        rw [mem_closedBall_zero_iff, not_le]; linarith)
      have h2 : mollR ε f x = 0 := mollR_eq_zero hε hf.2 (by linarith)
      simp [d, h1, h2]
  have hin : Integrable (fun x ↦ ‖d x‖) volume := hi.congr hae
  refine ⟨(integrable_norm_iff hdm.aestronglyMeasurable).1 hin, ?_⟩
  rw [← integral_congr_ae hae]
  exact hle.trans (mul_le_mul_of_nonneg_left hχb.2 (N2_nonneg _))

/-- **Replacing `A` by `A♯` costs `O(‖A - A♯‖₂)`**, against any bounded weight `φ`. -/
theorem norm_integral_moll_le {R ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {A₁ A₂ : Fin 3 → R3 → ℂ} (hA₁ : ∀ j, IsBddMagPot R (A₁ j))
    (hA₂ : ∀ j, IsBddMagPot R (A₂ j)) {ζ0 : Fin 3 → ℂ} (hζ : ∀ j, ‖ζ0 j‖ ≤ 2)
    {φ : R3 → ℂ} (hφm : AEStronglyMeasurable φ volume) (hφ : ∀ x, ‖φ x‖ ≤ K) :
    Integrable (fun x ↦ (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
        (A₂ j x - mollR ε (A₂ j) x))) * φ x) volume ∧
      ‖∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) - (A₂ j x - mollR ε (A₂ j) x))) * φ x‖ ≤
        K * (2 * ((1 * (volume (closedBall (0 : R3) (R + 1))).toReal ^ (1 / 2 : ℝ)) *
          ((∑ j, N2 (fun x ↦ A₁ j x - mollR ε (A₁ j) x)) +
            ∑ j, N2 (fun x ↦ A₂ j x - mollR ε (A₂ j) x)))) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hφ 0)
  set V := 1 * (volume (closedBall (0 : R3) (R + 1))).toReal ^ (1 / 2 : ℝ) with hV
  have h1 := fun j ↦ integral_norm_moll_defect_le hε hε1 (hA₁ j)
  have h2 := fun j ↦ integral_norm_moll_defect_le hε hε1 (hA₂ j)
  set G : R3 → ℂ := fun x ↦ ∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
    (A₂ j x - mollR ε (A₂ j) x)) with hG
  have hGi : Integrable G volume := integrable_finsetSum _ fun j _ ↦
    ((h1 j).1.sub (h2 j).1).const_mul _
  have hGφ : Integrable (fun x ↦ G x * φ x) volume := by
    have := hGi.bdd_mul hφm (Eventually.of_forall hφ)
    simpa [mul_comm] using this
  refine ⟨hGφ, ?_⟩
  set bnd : R3 → ℝ := fun x ↦ K * ∑ j, 2 * (‖A₁ j x - mollR ε (A₁ j) x‖ +
    ‖A₂ j x - mollR ε (A₂ j) x‖) with hbnd
  have hbi : Integrable bnd volume := (integrable_finsetSum _ fun j _ ↦
    (((h1 j).1.norm.add (h2 j).1.norm).const_mul 2)).const_mul K
  have hpt : ∀ x, ‖G x * φ x‖ ≤ bnd x := by
    intro x
    rw [norm_mul, mul_comm]
    refine mul_le_mul (hφ x) ?_ (norm_nonneg _) hK
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hζ j) (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
  refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall hpt)).trans ?_
  rw [hbnd, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hs' : ∀ j, Integrable (fun x ↦ 2 * (‖A₁ j x - mollR ε (A₁ j) x‖ +
      ‖A₂ j x - mollR ε (A₂ j) x‖)) volume := fun j ↦
    ((h1 j).1.norm.add (h2 j).1.norm).const_mul 2
  rw [integral_finsetSum _ fun j _ ↦ hs' j]
  have hs : ∀ j, ∫ x, 2 * (‖A₁ j x - mollR ε (A₁ j) x‖ + ‖A₂ j x - mollR ε (A₂ j) x‖) ≤
      2 * (V * (N2 (fun x ↦ A₁ j x - mollR ε (A₁ j) x) +
        N2 (fun x ↦ A₂ j x - mollR ε (A₂ j) x))) := by
    intro j
    rw [integral_const_mul, integral_add (h1 j).1.norm (h2 j).1.norm]
    have a1 := (h1 j).2; have a2 := (h2 j).2
    nlinarith
  refine (Finset.sum_le_sum fun j _ ↦ hs j).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- **KU §3.3 + Prop. 3.3: the Fourier conclusion.** Under the hypotheses of M4b,
`∫ ζ₀·(A₁ - A₂) e^{ix·ξ} = 0` for every `ξ ⊥ Re ζ₀, Im ζ₀`. -/
theorem integral_zeta_W_exp_eq_zero {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂)
    {ζ0 : Fin 3 → ℂ} (hζ0 : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) :
    ∫ x, (∑ j, ζ0 j * (A₁ j x - A₂ j x)) *
      Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) = 0 := by
  have hu := isUnitCR_of_isCRZeta hζ0
  have hζ2 := norm_le_two_of_isUnitCR hu
  have hlim := tendsto_phase_integral hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata
    hζ0 hr hi
  obtain ⟨C₀, hC₀, hspec⟩ := kuPhase_spec R
  set e : R3 → ℂ := fun x ↦ Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) with he
  have hen : ∀ x, ‖e x‖ = 1 := norm_exp_I_mul_sum ξ
  have hec : Continuous e := Complex.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ Complex.continuous_ofReal.comp (by fun_prop)
      |>.mul (Complex.continuous_ofReal.comp (by fun_prop))))
  set V := 1 * (volume (closedBall (0 : R3) (R + 1))).toReal ^ (1 / 2 : ℝ) with hV
  set c := (1 + Real.exp (2 * (C₀ * a))) * (2 * V) with hc
  set D : ℝ → ℝ := fun ε ↦ (∑ j, (eLpNorm (fun x ↦ A₁ j x - kuMoll ε A₁ j x) 2 volume).toReal) +
    ∑ j, (eLpNorm (fun x ↦ A₂ j x - kuMoll ε A₂ j x) 2 volume).toReal with hD
  have hDt : Tendsto (fun s ↦ D (kuScale s)) atTop (𝓝 0) := by
    have := ((tendsto_kuMoll_defect hA₁).add (tendsto_kuMoll_defect hA₂)).comp tendsto_kuScale
    rw [add_zero] at this
    exact this
  set Is : ℝ → ℂ := fun s ↦ ∫ x, (∑ j, ζ0 j * (A₁ j x - A₂ j x)) *
    Complex.exp (kuPhase ζ0 1 (kuScale s) A₁ x + kuPhase (-ζ0) 1 (kuScale s) (-A₂) x) * e x
    with hIs
  have hT : Tendsto (fun s ↦ ‖Is s‖ + c * D (kuScale s)) atTop (𝓝 0) := by
    have := hlim.norm.add (hDt.const_mul c)
    simpa using this
  set T := ∫ x, (∑ j, ζ0 j * (A₁ j x - A₂ j x)) * e x with hTdef
  have hbound : ∀ s, 1 ≤ s → ‖T‖ ≤ ‖Is s‖ + c * D (kuScale s) := by
    intro s hs
    set ε := kuScale s with hεdef
    have hε : 0 < ε := kuScale_pos (by linarith)
    have hε1 : ε ≤ 1 := kuScale_le_one hs
    have hloc : ∀ {A : Fin 3 → R3 → ℂ}, (∀ j, IsBddMagPot R (A j)) → ∀ j,
        LocallyIntegrable (A j) volume := fun h j ↦ (h j).1.locallyIntegrable (by norm_num)
    -- the phase
    set Ψ : R3 → ℂ := fun x ↦ kuPhase ζ0 1 ε A₁ x + kuPhase (-ζ0) 1 ε (-A₂) x with hΨ
    have hA₂n : ∀ j, IsBddMagPot R ((-A₂) j) := fun j ↦
      ⟨(hA₂ j).1.neg, by filter_upwards [(hA₂ j).2] with x hx h; simp [hx h]⟩
    obtain ⟨hs₁, -, hb₁, -, -⟩ := hspec ζ0 1 ε a A₁ hζ0 hε hε1 (hloc hA₁) (fun j ↦ (hA₁ j).2) hA₁a
    obtain ⟨hs₂, -, hb₂, -, -⟩ := hspec (-ζ0) 1 ε a (-A₂)
      (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.isCRZeta_neg hζ0) hε hε1
      (hloc hA₂n) (fun j ↦ (hA₂n j).2) (fun j x ↦ by simpa using hA₂a j x)
    have hΨc : Continuous Ψ := hs₁.continuous.add hs₂.continuous
    have hΨb : ∀ x, ‖Ψ x‖ ≤ 2 * (C₀ * a) := fun x ↦
      (norm_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])
    have hEb : ∀ x, ‖Complex.exp (Ψ x) * e x‖ ≤ Real.exp (2 * (C₀ * a)) := fun x ↦ by
      rw [norm_mul, hen, mul_one, Complex.norm_exp]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hΨb x))
    -- the smooth density
    set g : R3 → ℂ := fun y ↦ ∑ j, ζ0 j * (mollR ε (A₁ j) y - mollR ε (A₂ j) y) with hg
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g := ContDiff.sum fun j _ ↦ contDiff_const.mul
      ((contDiff_mollR ε (hloc hA₁ j)).sub (contDiff_mollR ε (hloc hA₂ j)))
    have hgc : HasCompactSupport g := HasCompactSupport.intro
      (isCompact_closedBall (0 : R3) (R + ε)) fun y hy ↦ by
        have hy' : R + ε < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy
        simp [g, mollR_eq_zero hε (hA₁ _).2 hy', mollR_eq_zero hε (hA₂ _).2 hy']
    have hΨeq : ∀ x, Ψ x = cauchyPhase ζ0 (fun y ↦ -Complex.I * g y) x := fun x ↦
      kuPhase_add_kuPhase_neg hζ0 hε hA₁ hA₂ x
    have hP := integral_mul_exp_cauchyPhase hζ0 hr hi hgs hgc
    -- the two replacement errors
    obtain ⟨i1, b1⟩ := norm_integral_moll_le (K := 1) hε hε1 hA₁ hA₂ hζ2
      hec.aestronglyMeasurable (fun x ↦ (hen x).le)
    obtain ⟨i2, b2⟩ := norm_integral_moll_le (K := Real.exp (2 * (C₀ * a)))
      (φ := fun x ↦ Complex.exp (Ψ x) * e x) hε hε1 hA₁ hA₂ hζ2
      ((Complex.continuous_exp.comp hΨc).mul hec).aestronglyMeasurable hEb
    have hgi1 : Integrable (fun x ↦ g x * e x) volume :=
      (hgs.continuous.mul hec).integrable_of_hasCompactSupport hgc.mul_right
    have hgi2 : Integrable (fun x ↦ g x * (Complex.exp (Ψ x) * e x)) volume :=
      (hgs.continuous.mul ((Complex.continuous_exp.comp hΨc).mul
        hec)).integrable_of_hasCompactSupport hgc.mul_right
    have hsplit : T = (∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * e x) -
        (∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * (Complex.exp (Ψ x) * e x)) + Is s := by
      have eP : ∫ x, g x * e x = ∫ x, g x * (Complex.exp (Ψ x) * e x) := by
        rw [← hP]; congr 1; funext x; rw [hΨeq x]; ring
      have eT : T = (∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * e x) + ∫ x, g x * e x := by
        rw [← integral_add i1 hgi1, hTdef]; congr 1; funext x
        simp only [hg, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have eI : Is s = (∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * (Complex.exp (Ψ x) * e x)) +
          ∫ x, g x * (Complex.exp (Ψ x) * e x) := by
        simp only [hIs]
        rw [← integral_add i2 hgi2]; congr 1; funext x
        simp only [hg, hΨ, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [eT, eP, eI]; ring
    have hDε : (∑ j, N2 (fun x ↦ A₁ j x - mollR ε (A₁ j) x)) +
        ∑ j, N2 (fun x ↦ A₂ j x - mollR ε (A₂ j) x) = D ε := rfl
    rw [hsplit]
    calc _ ≤ ‖(∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * e x) -
        (∫ x, (∑ j, ζ0 j * ((A₁ j x - mollR ε (A₁ j) x) -
          (A₂ j x - mollR ε (A₂ j) x))) * (Complex.exp (Ψ x) * e x))‖ + ‖Is s‖ := norm_add_le _ _
      _ ≤ (1 * (2 * (V * D ε)) + Real.exp (2 * (C₀ * a)) * (2 * (V * D ε))) + ‖Is s‖ := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [hDε] at b1 b2
          exact add_le_add b1 b2
      _ = ‖Is s‖ + c * D (kuScale s) := by rw [hc]; ring
  have hle : ‖T‖ ≤ 0 :=
    ge_of_tendsto hT (by filter_upwards [eventually_ge_atTop 1] with s hs using hbound s hs)
  exact norm_le_zero_iff.1 hle

end Fourier

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
