/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
public import MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D

/-! # Stability of outer-shell layer stripping above an arbitrary core

For two radial media that satisfy Herglotz's condition only on an outer shell `[rsᵢ, R]`
(`IsOuterShellHerglotzRadial`, from `HerglotzOuterShellLayerStripping3D`), with **no** hypothesis
on the core `[0, rsᵢ)` beyond continuity and nonnegativity (slow waveguides allowed) except, in
the full-shell theorem, realization of the boundary distance by shell rays, the same
`ρ(R)`, and Riemannian boundary distances on `‖x‖ = R` within `δ` at angles below the horizon
angle `T = min (ΔΘ₁(p₀), ΔΘ₂(p₀))`, the radii with `ρ₁(r₁) = ρ₂(r₂) = p > p₀` satisfy
`|log (r₂ / r₁)| ≤ √(4 √(M δ) / p)` (`abs_log_le_of_radialBdryDist_outerShell`), the rate of
`HerglotzBoundaryStability3D` (D5b), now with the depth variable stopping at `p₀` instead of `0`.
The index bound on the shell is `abs_index_sub_le_of_radialBdryDist_outerShell`.

How the shell suffices: the dual Herglotz–Wiechert identity only reads the angle data at
`q ∈ (p, ρ(R))` (`pi_mul_log_eq_integral_arcosh_above`, with D7's shell inversion), the slope is set
to `p₀` past the horizon angle (`shellSlope`, still in the order relation above `p₀`), and the
clamped slopes are compared on all of `(0, π)` from a Landau squeeze run on `(0, T)` only
(`abs_slope_sub_le_landau_on`, `clampP_shellSlope_sub_le`); this needs `16 δ < M T²`.

Hypotheses not discharged here:
* that shell Clairaut rays realize the boundary distance for `q ∈ (p₀, ρ(R))` (`hreal`), as in
  D7's `radial_outerShell_horizon_boundary_rigidity_3D`. In a boundary collar this holds with no
  hypothesis on the core: `realizes_of_dominant`, `exists_dominant_collar`, and the collar
  theorem `exists_collar_stability_outerShell_3D`. A slow core does not give it for free (a curve
  may still cut through the core); discharging it for waveguide cores is not done here.
* the slope bound `|q - q'| ≤ M |ΔΘ(q) - ΔΘ(q')|` on `(p₀, ρ(R))`, as in D5b.
* equal `ρ₁(R) = ρ₂(R)`, as in D5b.

The witness is D7's Gerver–Markushevich waveguide family `wgN b`
(`wgN_angle_lipschitz`, `wgN_outerShell_stability_example`): any two cores `b₁, b₂`. -/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.HerglotzWiechertStability
open MathlibExt.Analysis.Scattering.HerglotzSlopeStability
open MathlibExt.Analysis.Scattering.HerglotzBoundaryStability3D
open MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
open MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## The Landau squeeze on `(0, T)` -/

/-- One side of the squeeze on `(0, T)`: D5's `landau_one_side` with `π` replaced by `T`. -/
theorem landau_one_side_on {D₁ D₂ p₁ p₂ : ℝ → ℝ} {M δ θ T : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hδ : 0 < δ)
    (hsmall : 16 * δ < M * T ^ 2)
    (hD₁ : ∀ t ∈ Ioo 0 T, HasDerivAt D₁ (p₁ t) t) (hD₂ : ∀ t ∈ Ioo 0 T, HasDerivAt D₂ (p₂ t) t)
    (ha₁ : AntitoneOn p₁ (Ioo 0 T)) (ha₂ : AntitoneOn p₂ (Ioo 0 T))
    (hL₁ : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, |p₁ x - p₁ y| ≤ M * |x - y|)
    (hL₂ : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, |p₂ x - p₂ y| ≤ M * |x - y|)
    (hclose : ∀ t ∈ Ioo 0 T, |D₁ t - D₂ t| ≤ δ) (hθ : θ ∈ Ioo 0 T) :
    p₁ θ - p₂ θ ≤ 2 * √(M * δ) := by
  set h := 2 * √(δ / M) with hh
  have hpos : 0 < h := by positivity
  have hh2 : h ^ 2 = 4 * δ / M := by
    rw [hh, mul_pow, sq_sqrt (div_nonneg hδ.le hM.le)]; ring
  have hhT : h < T / 2 := by
    have : h ^ 2 < (T / 2) ^ 2 := by
      rw [hh2, div_pow, div_lt_div_iff₀ hM (by norm_num)]; nlinarith
    exact (pow_lt_pow_iff_left₀ hpos.le (half_pos hT).le two_ne_zero).1 this
  have hprod : h * (2 * √(M * δ)) = 4 * δ := by
    rw [hh, show 2 * √(δ / M) * (2 * √(M * δ)) = 4 * (√(δ / M) * √(M * δ)) by ring,
      ← sqrt_mul (div_nonneg hδ.le hM.le), show δ / M * (M * δ) = δ ^ 2 by field_simp,
      sqrt_sq hδ.le]
  have hMh : M * h ^ 2 = 4 * δ := by rw [hh2]; field_simp
  -- the key inequality: h (p₁ θ - p₂ θ) ≤ 4δ
  suffices hk : h * (p₁ θ - p₂ θ) ≤ 4 * δ by
    rw [← hprod] at hk; exact le_of_mul_le_mul_left hk hpos
  have hsub : ∀ {x y}, x ∈ Ioo 0 T → y ∈ Ioo 0 T → Icc x y ⊆ Ioo 0 T := fun hx hy _ ht =>
    ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  rcases lt_or_ge (θ + h) T with hcase | hcase
  · -- forward step
    have hy : θ + h ∈ Ioo 0 T := ⟨by linarith [hθ.1], hcase⟩
    have hxy : θ ≤ θ + h := by linarith
    have hS := hsub hθ hy
    -- D₁(θ+h) - D₁(θ) ≥ h p₁ θ - M h² / 2
    have l₁ := le_of_deriv_nonpos (f := fun t => -(D₁ t - D₁ θ - (t - θ) * p₁ θ) -
        M / 2 * (t - θ) ^ 2) (f' := fun t => -(p₁ t - p₁ θ) - M * (t - θ)) hxy
      (fun t ht => by
        have := (((hD₁ t (hS ht)).sub_const (D₁ θ)).sub
          (((hasDerivAt_id t).sub_const θ).mul_const (p₁ θ))).neg.sub
          ((((hasDerivAt_id t).sub_const θ).pow 2).const_mul (M / 2))
        refine this.congr_deriv ?_
        simp only [id]; ring)
      (fun t ht => by
        have := hL₁ t (hS ht) θ hθ
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
        have := (neg_abs_le (p₁ t - p₁ θ)).trans' (neg_le_neg this)
        linarith)
    -- D₂(θ+h) - D₂(θ) ≤ h p₂ θ
    have l₂ := le_of_deriv_nonpos (f := fun t => D₂ t - D₂ θ - (t - θ) * p₂ θ)
      (f' := fun t => p₂ t - p₂ θ) hxy
      (fun t ht => by
        have := ((hD₂ t (hS ht)).sub_const (D₂ θ)).sub
          (((hasDerivAt_id t).sub_const θ).mul_const (p₂ θ))
        refine this.congr_deriv ?_
        ring)
      (fun t ht => sub_nonpos.2 (ha₂ hθ (hS ht) ht.1))
    have e : θ + h - θ = h := by ring
    simp only [sub_self, zero_mul, neg_zero, e] at l₁ l₂
    have c₁ := hclose θ hθ
    have c₂ := hclose (θ + h) hy
    rw [abs_le] at c₁ c₂
    linarith
  · -- backward step
    have hx : θ - h ∈ Ioo 0 T := ⟨by linarith [hθ.2], by linarith [hθ.2]⟩
    have hxy : θ - h ≤ θ := by linarith
    have hS := hsub hx hθ
    -- D₁(θ) - D₁(θ - h) ≥ h p₁ θ
    have l₁ := le_of_deriv_nonpos (f := fun t => (D₁ θ - D₁ t) - (θ - t) * p₁ θ)
      (f' := fun t => p₁ θ - p₁ t) hxy
      (fun t ht => by
        have := ((hD₁ t (hS ht)).const_sub (D₁ θ)).sub
          (((hasDerivAt_id t).const_sub θ).mul_const (p₁ θ))
        refine this.congr_deriv ?_
        ring)
      (fun t ht => by
        have h' : p₁ θ ≤ p₁ t := ha₁ (hS ht) hθ ht.2
        linarith)
    -- D₂(θ) - D₂(θ - h) ≤ h p₂ θ + M h² / 2
    have l₂ := le_of_deriv_nonpos (f := fun t => -(D₂ θ - D₂ t) + (θ - t) * p₂ θ +
        M / 2 * (θ - t) ^ 2) (f' := fun t => p₂ t - p₂ θ - M * (θ - t)) hxy
      (fun t ht => by
        have := ((((hD₂ t (hS ht)).const_sub (D₂ θ)).neg.add
          (((hasDerivAt_id t).const_sub θ).mul_const (p₂ θ))).add
          ((((hasDerivAt_id t).const_sub θ).pow 2).const_mul (M / 2)))
        refine this.congr_deriv ?_
        simp only [id]; ring)
      (fun t ht => by
        have := hL₂ t (hS ht) θ hθ
        rw [abs_of_nonpos (sub_nonpos.2 ht.2)] at this
        have := (le_abs_self (p₂ t - p₂ θ)).trans this
        linarith)
    have e : θ - (θ - h) = h := by ring
    simp only [sub_self, zero_mul, neg_zero, e] at l₁ l₂
    have c₁ := hclose θ hθ
    have c₂ := hclose (θ - h) hx
    rw [abs_le] at c₁ c₂
    linarith

/-- **The Landau squeeze on `(0, T)`.** Two travel-time curves `D₁, D₂` on `(0, T)` with antitone,
`M`-Lipschitz slopes `p₁, p₂` that stay within `δ` of each other, with `16 δ < M T²`, have
slopes within `2 √(M δ)` of each other on all of `(0, T)` (D5's squeeze with `π` replaced by
`T`). -/
theorem abs_slope_sub_le_landau_on {D₁ D₂ p₁ p₂ : ℝ → ℝ} {M δ T : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hδ : 0 < δ)
    (hsmall : 16 * δ < M * T ^ 2)
    (hD₁ : ∀ t ∈ Ioo 0 T, HasDerivAt D₁ (p₁ t) t) (hD₂ : ∀ t ∈ Ioo 0 T, HasDerivAt D₂ (p₂ t) t)
    (ha₁ : AntitoneOn p₁ (Ioo 0 T)) (ha₂ : AntitoneOn p₂ (Ioo 0 T))
    (hL₁ : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, |p₁ x - p₁ y| ≤ M * |x - y|)
    (hL₂ : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, |p₂ x - p₂ y| ≤ M * |x - y|)
    (hclose : ∀ t ∈ Ioo 0 T, |D₁ t - D₂ t| ≤ δ) :
    ∀ θ ∈ Ioo 0 T, |p₁ θ - p₂ θ| ≤ 2 * √(M * δ) := by
  intro θ hθ
  rw [abs_le]
  refine ⟨?_, landau_one_side_on hT hM hδ hsmall hD₁ hD₂ ha₁ ha₂ hL₁ hL₂ hclose hθ⟩
  have := landau_one_side_on hT hM hδ hsmall hD₂ hD₁ ha₂ ha₁ hL₂ hL₁
    (fun t ht => by rw [abs_sub_comm]; exact hclose t ht) hθ
  linarith

/-! ## The dual Herglotz–Wiechert identity above a depth -/

/-- The order relation between the angle data and a slope, only for rays with `q > p₀`. -/
def IsAngleSlopeAbove (n : ℝ → ℝ) (R p₀ : ℝ) (pθ : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo p₀ (rho n R), ∀ θ ∈ Ioo 0 π, θ < rayAngle n R q ↔ q < pθ θ

theorem clampP_antitoneOn_above {n : ℝ → ℝ} {R p₀ p : ℝ} {pθ : ℝ → ℝ}
    (hgal : IsAngleSlopeAbove n R p₀ pθ) (hp₀ : p₀ ≤ p) (hpP : p ≤ rho n R) :
    AntitoneOn (clampP (rho n R) p pθ) (Ioo 0 π) := by
  intro θ hθ θ' hθ' hle
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq1, hq2⟩ := exists_between hlt
  have hqI : q ∈ Ioo p (rho n R) :=
    ⟨(p_le_clampP hpP θ).trans_lt hq1, hq2.trans_le (clampP_le θ')⟩
  have hq0 : q ∈ Ioo p₀ (rho n R) := ⟨hp₀.trans_lt hqI.1, hqI.2⟩
  have h1 : θ' < rayAngle n R q := (hgal q hq0 θ' hθ').2 ((lt_clampP_iff hqI).1 hq2)
  have h2 : q < pθ θ := (hgal q hq0 θ hθ).1 (hle.trans_lt h1)
  exact absurd ((lt_clampP_iff hqI).2 h2) (not_lt.2 hq1.le)

theorem integrableOn_arcosh_clampP_above {n : ℝ → ℝ} {R p₀ p : ℝ} {pθ : ℝ → ℝ}
    (hgal : IsAngleSlopeAbove n R p₀ pθ) (hp : 0 < p) (hp₀ : p₀ ≤ p) (hpP : p ≤ rho n R) :
    IntegrableOn (fun θ => arcosh (clampP (rho n R) p pθ θ / p)) (Ioo 0 π) := by
  have hca := clampP_antitoneOn_above hgal hp₀ hpP
  refine ⟨(measurable_arcosh.comp_aemeasurable
      ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hca).div_const
        p)).aestronglyMeasurable,
    HasFiniteIntegral.restrict_of_bounded (C := arcosh (rho n R / p))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (Eventually.of_forall fun θ => ?_)⟩
  have h1 : 1 ≤ clampP (rho n R) p pθ θ / p := (one_le_div hp).2 (p_le_clampP hpP θ)
  rw [Real.norm_eq_abs, abs_of_nonneg (arcosh_nonneg h1)]
  exact (arcosh_le_arcosh (by linarith) (div_pos (hp.trans_le hpP) hp)).2
    (div_le_div_of_nonneg_right (clampP_le θ) hp.le)

/-- **The dual Herglotz–Wiechert identity above a depth `p₀`.** For `r ∈ (0, R)` with
`p = ρ(r) ∈ [p₀, ρ(R))`, if the Herglotz–Wiechert formula holds at `r` (for an outer shell this is
`herglotz_wiechert_inversion_outerShell`), the slope `pθ` and the angle data are in the order
relation only for `q > p₀`, and no ray with `q ∈ (p, ρ(R))` turns by more than `π`, then
`π log (R / r) = ∫_0^π arcosh (clampP P p pθ θ / p) dθ`. Only the data at `q ∈ (p, ρ(R))` enter
(both sides of the Tonelli swap live there), so nothing below `p₀` is read. -/
theorem pi_mul_log_eq_integral_arcosh_above {n : ℝ → ℝ} {R r p₀ : ℝ} {pθ : ℝ → ℝ}
    (hR : 0 < R) (hr : r ∈ Ioo 0 R) (hp0' : 0 < rho n r) (hpP' : rho n r < rho n R)
    (hp₀' : p₀ ≤ rho n r)
    (e₀' : Real.log (R / r) =
      π⁻¹ * ∫ q in Ioo (rho n r) (rho n R), rayAngle n R q / √(q ^ 2 - rho n r ^ 2))
    (hgal : IsAngleSlopeAbove n R p₀ pθ)
    (hAπ : ∀ q ∈ Ioo (rho n r) (rho n R), rayAngle n R q ≤ π) :
    π * Real.log (R / r) =
      ∫ θ in Ioo 0 π, arcosh (clampP (rho n R) (rho n r) pθ θ / rho n r) := by
  obtain ⟨p, hpd⟩ : ∃ p, p = rho n r := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = rho n R := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hpd]; exact hp0'
  have hpP : p < P := by rw [hpd, hPd]; exact hpP'
  have hp₀ : p₀ ≤ p := by rw [hpd]; exact hp₀'
  have e₀ := e₀'
  rw [← hpd, ← hPd] at e₀
  rw [← hpd, ← hPd]
  have hgal0 := hgal
  unfold IsAngleSlopeAbove at hgal
  rw [← hPd] at hgal
  rw [← hpd, ← hPd] at hAπ
  set A := rayAngle n R with hA
  set c := clampP P p pθ with hc
  -- integrability of the angle side
  have hI : IntegrableOn (fun q => A q / √(q ^ 2 - p ^ 2)) (Ioo p P) := by
    by_contra hni
    have := Real.log_pos ((one_lt_div hr.1).2 hr.2)
    rw [e₀, integral_undef hni, mul_zero] at this
    exact lt_irrefl _ this
  have hLHS : π * Real.log (R / r) = ∫ q in Ioo p P, A q / √(q ^ 2 - p ^ 2) := by
    rw [e₀, ← mul_assoc, mul_inv_cancel₀ pi_pos.ne', one_mul]
  have hAnn : ∀ q ∈ Ioo p P, 0 ≤ A q := fun q hq => rayAngle_nonneg hR.le (hp0.trans hq.1).le
  have hca : AntitoneOn c (Ioo 0 π) := by
    rw [hc, hPd]; rw [hPd] at hpP; exact clampP_antitoneOn_above hgal0 hp₀ hpP.le
  -- the region and the kernel
  set S := {z : ℝ × ℝ | z.1 ∈ Ioo 0 π ∧ z.2 < c z.1} with hS
  have hSm : MeasurableSet S := measurableSet_region hca
  set g : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 / √(q ^ 2 - p ^ 2)) with hg
  have hgm : Measurable g := by simp only [hg]; fun_prop
  set F : ℝ → ℝ → ℝ≥0∞ := fun θ q => S.indicator (fun z => g z.2) (θ, q) with hF
  have hFm : Measurable (Function.uncurry F) := (hgm.comp measurable_snd).indicator hSm
  -- the q-side
  have hq_side : ∀ q ∈ Ioo p P,
      ∫⁻ θ in Ioo 0 π, F θ q = ENNReal.ofReal (A q / √(q ^ 2 - p ^ 2)) := by
    intro q hq
    have hq0 : q ∈ Ioo p₀ P := ⟨hp₀.trans_lt hq.1, hq.2⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := (Iio (A q)).indicator fun _ => g q)
      (fun θ hθ => by
        simp only [hF, indicator, hS, mem_ofPred_eq, hθ, true_and, mem_Iio]
        exact if_congr ((lt_clampP_iff hq).trans (hgal q hq0 θ hθ).symm) rfl rfl)]
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      show Iio (A q) ∩ Ioo 0 π = Ioo 0 (A q) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans_le (hAπ q hq)⟩,
      Real.volume_Ioo, sub_zero, hg, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  -- the θ-side
  have hθ_side : ∀ θ ∈ Ioo 0 π, ∫⁻ q in Ioo p P, F θ q = ENNReal.ofReal (arcosh (c θ / p)) := by
    intro θ hθ
    have hcp : p ≤ c θ := p_le_clampP hpP.le θ
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := (Iio (c θ)).indicator g)
      (fun q _ => by simp only [hF, indicator, hS, mem_ofPred_eq, hθ, true_and, mem_Iio])]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio (c θ) ∩ Ioo p P = Ioo p (c θ) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans_le (clampP_le θ)⟩,
      ← integral_weight_one hp0 hcp]
    rw [ofReal_integral_eq_lintegral_ofReal
      ((weight_one_integrableOn (P := c θ) hp0).mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ _ => by positivity))]
  -- Tonelli
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioo 0 π))
    (ν := volume.restrict (Ioo p P)) hFm.aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo hθ_side,
    setLIntegral_congr_fun measurableSet_Ioo hq_side] at hswap
  -- back to Bochner integrals
  have hcm : AEMeasurable c (volume.restrict (Ioo 0 π)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hca
  have hRm : AEStronglyMeasurable (fun θ => arcosh (c θ / p)) (volume.restrict (Ioo 0 π)) :=
    (measurable_arcosh.comp_aemeasurable (hcm.div_const p)).aestronglyMeasurable
  rw [hLHS, integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun q hq => div_nonneg (hAnn q hq) (sqrt_nonneg _))) hI.1,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun θ _ => arcosh_nonneg ((one_le_div hp0).2
        (p_le_clampP hpP.le θ)))) hRm, hswap]

/-- **Stability of the radii from clamped slopes, above a depth `p₀`.** Two media with the same
`ρ(R)`, the Herglotz–Wiechert formula at `r₁, r₂` (`ρ₁(r₁) = ρ₂(r₂) = p ∈ [p₀, ρ(R))`), angle data
in the order relation for `q > p₀`, no ray above `p` turning by more than `π`, and slopes whose
clamps to `[p, ρ(R)]` are within `ε` on `(0, π)`: `|log (r₂ / r₁)| ≤ √(2 ε / p)`. -/
theorem abs_log_le_of_clampP_close {n₁ n₂ pθ₁ pθ₂ : ℝ → ℝ} {R r₁ r₂ p₀ ε : ℝ}
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hP : rho n₁ R = rho n₂ R)
    (hp0 : 0 < rho n₁ r₁) (hpP' : rho n₁ r₁ < rho n₁ R) (hp₀ : p₀ ≤ rho n₁ r₁)
    (he₁ : Real.log (R / r₁) =
      π⁻¹ * ∫ q in Ioo (rho n₁ r₁) (rho n₁ R), rayAngle n₁ R q / √(q ^ 2 - rho n₁ r₁ ^ 2))
    (he₂ : Real.log (R / r₂) =
      π⁻¹ * ∫ q in Ioo (rho n₂ r₂) (rho n₂ R), rayAngle n₂ R q / √(q ^ 2 - rho n₂ r₂ ^ 2))
    (hg₁ : IsAngleSlopeAbove n₁ R p₀ pθ₁) (hg₂ : IsAngleSlopeAbove n₂ R p₀ pθ₂)
    (hA₁ : ∀ q ∈ Ioo (rho n₁ r₁) (rho n₁ R), rayAngle n₁ R q ≤ π)
    (hA₂ : ∀ q ∈ Ioo (rho n₂ r₂) (rho n₂ R), rayAngle n₂ R q ≤ π)
    (hε : ∀ θ ∈ Ioo 0 π,
      |clampP (rho n₁ R) (rho n₁ r₁) pθ₁ θ - clampP (rho n₁ R) (rho n₁ r₁) pθ₂ θ| ≤ ε) :
    |Real.log (r₂ / r₁)| ≤ √(2 * ε / rho n₁ r₁) := by
  have hR : 0 < R := hr₁.1.trans hr₁.2
  have hpP : rho n₁ r₁ ≤ rho n₁ R := hpP'.le
  have e₁ := pi_mul_log_eq_integral_arcosh_above hR hr₁ hp0 hpP' hp₀ he₁ hg₁ hA₁
  have e₂ := pi_mul_log_eq_integral_arcosh_above hR hr₂ (by rw [← hs]; exact hp0)
    (by rw [← hs, ← hP]; exact hpP') (by rw [← hs]; exact hp₀) he₂ hg₂ hA₂
  rw [← hs, ← hP] at e₂
  have i₁ := integrableOn_arcosh_clampP_above hg₁ hp0 hp₀ hpP
  have i₂ := integrableOn_arcosh_clampP_above hg₂ hp0 hp₀ (hP ▸ hpP)
  rw [← hP] at i₂
  have hlog : Real.log (r₂ / r₁) = Real.log (R / r₁) - Real.log (R / r₂) := by
    rw [← Real.log_div (div_pos hR hr₁.1).ne' (div_pos hR hr₂.1).ne']
    congr 1; field_simp [hr₁.1.ne', hr₂.1.ne', hR.ne']
  have key : |π * (Real.log (R / r₁) - Real.log (R / r₂))| ≤ π * √(2 * ε / rho n₁ r₁) := by
    rw [mul_sub, e₁, e₂, ← integral_sub i₁ i₂]
    have hb := norm_integral_le_of_norm_le (f := fun θ =>
      arcosh (clampP (rho n₁ R) (rho n₁ r₁) pθ₁ θ / rho n₁ r₁) -
        arcosh (clampP (rho n₁ R) (rho n₁ r₁) pθ₂ θ / rho n₁ r₁))
      (integrableOn_const (s := Ioo (0 : ℝ) π) (C := √(2 * ε / rho n₁ r₁))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => by
        rw [Real.norm_eq_abs]
        refine (abs_arcosh_sub_le ((one_le_div hp0).2 (p_le_clampP hpP θ))
          ((one_le_div hp0).2 (p_le_clampP hpP θ))).trans (sqrt_le_sqrt ?_)
        rw [← sub_div, abs_div, abs_of_pos hp0, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (hε θ hθ) hp0.le) zero_le_two))
    rw [Real.norm_eq_abs] at hb
    refine hb.trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo,
      sub_zero, max_eq_left pi_pos.le]
  rw [abs_mul, abs_of_pos pi_pos] at key
  rw [hlog]
  exact le_of_mul_le_mul_left key pi_pos

/-! ## The shell slope and its clamped comparison -/

/-- The shell slope: the inverse angle map below the horizon angle `Θ`, and `p₀` past it. -/
def shellSlope (pinv : ℝ → ℝ) (Θ p₀ : ℝ) (θ : ℝ) : ℝ := if θ < Θ then pinv θ else p₀

/-- The shell slope is in the order relation above `p₀` whenever `pinv` inverts the angle map from
`(0, Θ)` onto `(p₀, ρ(R))` and every angle there is below `Θ`. -/
theorem isAngleSlopeAbove_shellSlope {n pinv : ℝ → ℝ} {R p₀ Θ : ℝ}
    (hanti : StrictAntiOn (rayAngle n R) (Ioo p₀ (rho n R)))
    (hmaps : ∀ q ∈ Ioo p₀ (rho n R), rayAngle n R q ∈ Ioo 0 Θ)
    (hspec : ∀ θ ∈ Ioo 0 Θ, pinv θ ∈ Ioo p₀ (rho n R) ∧ rayAngle n R (pinv θ) = θ) :
    IsAngleSlopeAbove n R p₀ (shellSlope pinv Θ p₀) := by
  intro q hq θ hθ
  unfold shellSlope
  split_ifs with hΘ
  · have hs := hspec θ ⟨hθ.1, hΘ⟩
    rw [show θ < rayAngle n R q ↔ rayAngle n R (pinv θ) < rayAngle n R q by rw [hs.2]]
    exact hanti.lt_iff_gt hs.1 hq
  · rw [not_lt] at hΘ
    exact iff_of_false (fun h => lt_irrefl _ (h.trans ((hmaps q hq).2.trans_le hΘ)))
      (fun h => lt_irrefl _ (h.trans hq.1))

/-- One side of the clamped comparison: if the inverse angle maps are within `ε` on `(0, T)`,
`T = min Θ₁ Θ₂`, then the clamped shell slopes are within `ε` on all of `(0, ∞)`. Past `Θ₂` the
second clamp is the floor `p`; between `Θ₁` and `Θ₂` monotonicity carries the bound across from a
point `θ' < Θ₁` where the first slope is already below `p`. -/
theorem clampP_shellSlope_sub_le {pinv₁ pinv₂ : ℝ → ℝ} {Θ₁ Θ₂ p₀ p P ε θ : ℝ}
    (hε0 : 0 ≤ ε) (hp₀ : p₀ ≤ p) (hpP : p ≤ P)
    (hε : ∀ θ ∈ Ioo 0 (min Θ₁ Θ₂), |pinv₁ θ - pinv₂ θ| ≤ ε)
    (ha₂ : AntitoneOn pinv₂ (Ioo 0 Θ₂))
    (hex : ∃ θ' ∈ Ioo 0 Θ₁, pinv₁ θ' ≤ p) (hθ : 0 < θ) :
    clampP P p (shellSlope pinv₂ Θ₂ p₀) θ - clampP P p (shellSlope pinv₁ Θ₁ p₀) θ ≤ ε := by
  have hlow : p ≤ clampP P p (shellSlope pinv₁ Θ₁ p₀) θ := p_le_clampP hpP θ
  by_cases h₂ : θ < Θ₂
  · by_cases h₁ : θ < Θ₁
    · have hc := abs_clampP_sub_le (P := P) (p := p) (f := shellSlope pinv₂ Θ₂ p₀)
        (g := shellSlope pinv₁ Θ₁ p₀) θ
      have e₁ : shellSlope pinv₁ Θ₁ p₀ θ = pinv₁ θ := by simp [shellSlope, h₁]
      have e₂ : shellSlope pinv₂ Θ₂ p₀ θ = pinv₂ θ := by simp [shellSlope, h₂]
      rw [e₁, e₂] at hc
      exact (le_abs_self _).trans (hc.trans (by rw [abs_sub_comm]; exact hε θ ⟨hθ, lt_min h₁ h₂⟩))
    · rw [not_lt] at h₁
      obtain ⟨θ', hθ', hle⟩ := hex
      have hθ'2 : θ' < Θ₂ := hθ'.2.trans_le (h₁.trans h₂.le)
      have hmono : pinv₂ θ ≤ pinv₂ θ' := ha₂ ⟨hθ'.1, hθ'2⟩ ⟨hθ, h₂⟩ (hθ'.2.le.trans h₁)
      have hc := (abs_le.1 (hε θ' ⟨hθ'.1, lt_min hθ'.2 hθ'2⟩)).1
      have hb : pinv₂ θ ≤ p + ε := by linarith
      have e₁ : clampP P p (shellSlope pinv₁ Θ₁ p₀) θ = p := by
        simp only [clampP, shellSlope, not_lt.2 h₁, ↓reduceIte, max_eq_left hp₀, min_eq_right hpP]
      have e₂ : shellSlope pinv₂ Θ₂ p₀ θ = pinv₂ θ := by simp [shellSlope, h₂]
      have hup : clampP P p (shellSlope pinv₂ Θ₂ p₀) θ ≤ max p (pinv₂ θ) := by
        unfold clampP; rw [e₂]; exact min_le_right _ _
      have hmax : max p (pinv₂ θ) ≤ p + ε := max_le (by linarith) hb
      rw [e₁]; linarith
  · have e₂ : clampP P p (shellSlope pinv₂ Θ₂ p₀) θ = p := by
      simp only [clampP, shellSlope, h₂, ↓reduceIte, max_eq_left hp₀, min_eq_right hpP]
    rw [e₂]; linarith

/-! ## Stability of the outer shell from boundary distances -/

omit [CompleteSpace V] in
/-- **Stability of outer-shell layer stripping from noisy boundary distances**, arbitrary core.
Two outer-shell Herglotz media on `[rs₁, R]`, `[rs₂, R]` with the same `ρ(R)`, a depth
`p₀ > max (ρ₁(rs₁), ρ₂(rs₂))` with `ΔΘᵢ(p₀) ≤ π`, inverse angle maps `M`-Lipschitz above `p₀`, shell
rays realizing the boundary distance above `p₀`, and boundary distances within `δ` at angles below
`T = min (ΔΘ₁(p₀), ΔΘ₂(p₀))` with `16 δ < M T²`: for `ρ₁(r₁) = ρ₂(r₂) = p > p₀`,
`|log (r₂ / r₁)| ≤ √(4 √(M δ) / p)`. No regularity or Herglotz condition is assumed on the core;
it enters only through the realization hypotheses `hreal₁, hreal₂`. -/
theorem abs_log_le_of_radialBdryDist_outerShell {n₁ n₂ : ℝ → ℝ} {rs₁ rs₂ R r₁ r₂ p₀ M δ : ℝ}
    (e₁ e₂ : V) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hrs₁ : 0 < rs₁) (hrs₁R : rs₁ < R) (hrs₂ : 0 < rs₂) (hrs₂R : rs₂ < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs₁ R) (h₂ : IsOuterShellHerglotzRadial n₂ rs₂ R)
    (hP : rho n₁ R = rho n₂ R)
    (hp₀₁ : p₀ ∈ Ioo (rho n₁ rs₁) (rho n₁ R)) (hp₀₂ : rho n₂ rs₂ < p₀)
    (hπ₁ : rayAngle n₁ R p₀ ≤ π) (hπ₂ : rayAngle n₂ R p₀ ≤ π)
    (hM : 0 < M) (hδ : 0 < δ)
    (hsmall : 16 * δ < M * min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) ^ 2)
    (hL₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), ∀ q' ∈ Ioo p₀ (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), ∀ q' ∈ Ioo p₀ (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hreal₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y = rayAngle n₁ R q → radialBdryDist n₁ R x y = rayTime n₁ R q)
    (hreal₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y = rayAngle n₂ R q → radialBdryDist n₂ R x y = rayTime n₂ R q)
    (hdist : ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y < min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo rs₁ R) (hr₂ : r₂ ∈ Ioo rs₂ R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hpr : p₀ < rho n₁ r₁) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(M * δ)) / rho n₁ r₁) := by
  have hR : 0 < R := hrs₁.trans hrs₁R
  have hp₀₂' : p₀ ∈ Ioo (rho n₂ rs₂) (rho n₂ R) := ⟨hp₀₂, hP ▸ hp₀₁.2⟩
  obtain ⟨hΘ₁, hmaps₁, pinv₁, hspec₁, hleft₁, hanti₁, hcont₁, -⟩ :=
    h₁.exists_angle_inv_above hrs₁ hrs₁R hp₀₁
  obtain ⟨hΘ₂, hmaps₂, pinv₂, hspec₂, hleft₂, hanti₂, hcont₂, -⟩ :=
    h₂.exists_angle_inv_above hrs₂ hrs₂R hp₀₂'
  set Θ₁ := rayAngle n₁ R p₀ with hΘ₁d
  set Θ₂ := rayAngle n₂ R p₀ with hΘ₂d
  set T := min Θ₁ Θ₂ with hTd
  have hT : 0 < T := lt_min hΘ₁ hΘ₂
  have hTπ : T ≤ π := (min_le_left _ _).trans hπ₁
  have hT₁ : T ≤ Θ₁ := min_le_left _ _
  have hT₂ : T ≤ Θ₂ := min_le_right _ _
  have hspecS₁ : ∀ θ ∈ Ioo 0 Θ₁,
      pinv₁ θ ∈ Ioo (rho n₁ rs₁) (rho n₁ R) ∧ rayAngle n₁ R (pinv₁ θ) = θ := fun θ hθ =>
    ⟨⟨hp₀₁.1.trans (hspec₁ θ hθ).1.1, (hspec₁ θ hθ).1.2⟩, (hspec₁ θ hθ).2⟩
  have hspecS₂ : ∀ θ ∈ Ioo 0 Θ₂,
      pinv₂ θ ∈ Ioo (rho n₂ rs₂) (rho n₂ R) ∧ rayAngle n₂ R (pinv₂ θ) = θ := fun θ hθ =>
    ⟨⟨hp₀₂.trans (hspec₂ θ hθ).1.1, (hspec₂ θ hθ).1.2⟩, (hspec₂ θ hθ).2⟩
  have hsub₁ : Ioo (0 : ℝ) T ⊆ Ioo 0 Θ₁ := Ioo_subset_Ioo_right hT₁
  have hsub₂ : Ioo (0 : ℝ) T ⊆ Ioo 0 Θ₂ := Ioo_subset_Ioo_right hT₂
  have hD₁ : ∀ t ∈ Ioo 0 T, HasDerivAt (fun α => rayTime n₁ R (pinv₁ α)) (pinv₁ t) t :=
    fun t ht => hasDerivAt_travelTime_of_benndorf_outerShell hrs₁ hrs₁R h₁ hspecS₁ hanti₁ hcont₁
      (hsub₁ ht)
  have hD₂ : ∀ t ∈ Ioo 0 T, HasDerivAt (fun α => rayTime n₂ R (pinv₂ α)) (pinv₂ t) t :=
    fun t ht => hasDerivAt_travelTime_of_benndorf_outerShell hrs₂ hrs₂R h₂ hspecS₂ hanti₂ hcont₂
      (hsub₂ ht)
  have hLip : ∀ {n pinv : ℝ → ℝ} {Θ : ℝ}, Ioo (0 : ℝ) T ⊆ Ioo 0 Θ →
      (∀ θ ∈ Ioo 0 Θ, pinv θ ∈ Ioo p₀ (rho n R) ∧ rayAngle n R (pinv θ) = θ) →
      (∀ q ∈ Ioo p₀ (rho n R), ∀ q' ∈ Ioo p₀ (rho n R),
        |q - q'| ≤ M * |rayAngle n R q - rayAngle n R q'|) →
      ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, |pinv x - pinv y| ≤ M * |x - y| := by
    intro n pinv Θ hsub hspec hL x hx y hy
    have := hL _ (hspec x (hsub hx)).1 _ (hspec y (hsub hy)).1
    rwa [(hspec x (hsub hx)).2, (hspec y (hsub hy)).2] at this
  have hclose : ∀ θ ∈ Ioo 0 T,
      |rayTime n₁ R (pinv₁ θ) - rayTime n₂ R (pinv₂ θ)| ≤ δ := by
    intro θ hθ
    obtain ⟨x, y, hx, hy, hang⟩ :=
      exists_sphere_pair_angle hR e₁ e₂ he₁ he₂ he₁₂ ⟨hθ.1, hθ.2.trans_le hTπ⟩
    have d₁ := hreal₁ _ (hspec₁ θ (hsub₁ hθ)).1 x hx y hy (hang.trans (hspec₁ θ (hsub₁ hθ)).2.symm)
    have d₂ := hreal₂ _ (hspec₂ θ (hsub₂ hθ)).1 x hx y hy (hang.trans (hspec₂ θ (hsub₂ hθ)).2.symm)
    rw [← d₁, ← d₂]
    exact hdist x hx y hy (by rw [hang]; exact hθ.2)
  have hslope := abs_slope_sub_le_landau_on (D₁ := fun α => rayTime n₁ R (pinv₁ α))
    (D₂ := fun α => rayTime n₂ R (pinv₂ α)) hT hM hδ hsmall hD₁ hD₂
    (hanti₁.antitoneOn.mono hsub₁) (hanti₂.antitoneOn.mono hsub₂)
    (hLip hsub₁ hspec₁ hL₁) (hLip hsub₂ hspec₂ hL₂) hclose
  have hpP : rho n₁ r₁ < rho n₁ R :=
    h₁.strictMono_shell hrs₁ hrs₁R ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hrs₁R.le, le_rfl⟩ hr₁.2
  have hpI₁ : rho n₁ r₁ ∈ Ioo p₀ (rho n₁ R) := ⟨hpr, hpP⟩
  have hpI₂ : rho n₁ r₁ ∈ Ioo p₀ (rho n₂ R) := ⟨hpr, hP ▸ hpP⟩
  have hex : ∀ {n pinv : ℝ → ℝ} {Θ : ℝ}, StrictAntiOn pinv (Ioo 0 Θ) →
      (∀ q ∈ Ioo p₀ (rho n R), rayAngle n R q ∈ Ioo 0 Θ) →
      (∀ q ∈ Ioo p₀ (rho n R), pinv (rayAngle n R q) = q) →
      rho n₁ r₁ ∈ Ioo p₀ (rho n R) → ∃ θ' ∈ Ioo 0 Θ, pinv θ' ≤ rho n₁ r₁ := by
    intro n pinv Θ hanti hmaps hleft hpI
    have hA := hmaps _ hpI
    have hθ' : (rayAngle n R (rho n₁ r₁) + Θ) / 2 ∈ Ioo 0 Θ :=
      ⟨by linarith [hA.1, hA.2], by linarith [hA.1, hA.2]⟩
    exact ⟨_, hθ', ((hanti hA hθ' (by linarith [hA.2])).trans_eq (hleft _ hpI)).le⟩
  have hε0 : 0 ≤ 2 * √(M * δ) := by positivity
  have hclamp : ∀ θ ∈ Ioo 0 π,
      |clampP (rho n₁ R) (rho n₁ r₁) (shellSlope pinv₁ Θ₁ p₀) θ -
        clampP (rho n₁ R) (rho n₁ r₁) (shellSlope pinv₂ Θ₂ p₀) θ| ≤ 2 * √(M * δ) := by
    intro θ hθ
    rw [abs_le]
    constructor
    · have := clampP_shellSlope_sub_le (pinv₁ := pinv₁) (pinv₂ := pinv₂) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (p₀ := p₀) hε0 hpr.le hpP.le hslope hanti₂.antitoneOn
        (hex hanti₁ hmaps₁ hleft₁ hpI₁) hθ.1
      linarith
    · have := clampP_shellSlope_sub_le (pinv₁ := pinv₂) (pinv₂ := pinv₁) (Θ₁ := Θ₂) (Θ₂ := Θ₁)
        (p₀ := p₀) hε0 hpr.le hpP.le
        (fun θ hθ => by
          rw [abs_sub_comm]; exact hslope θ ⟨hθ.1, by rw [hTd, min_comm]; exact hθ.2⟩)
        hanti₁.antitoneOn (hex hanti₂ hmaps₂ hleft₂ hpI₂) hθ.1
      linarith
  have hg₁ := isAngleSlopeAbove_shellSlope
    (h₁.angle_strictAnti.mono (Ioo_subset_Ioo_left hp₀₁.1.le)) hmaps₁ hspec₁
  have hg₂ := isAngleSlopeAbove_shellSlope
    (h₂.angle_strictAnti.mono (Ioo_subset_Ioo_left hp₀₂.le)) hmaps₂ hspec₂
  have hpr₂ : p₀ < rho n₂ r₂ := by rw [← hs]; exact hpr
  have hp0 : 0 < rho n₁ r₁ := ((h₁.rho_rstar_pos hrs₁).trans hp₀₁.1).trans hpr
  exact abs_log_le_of_clampP_close ⟨hrs₁.trans hr₁.1, hr₁.2⟩ ⟨hrs₂.trans hr₂.1, hr₂.2⟩ hs hP
    hp0 hpP hpr.le (herglotz_wiechert_inversion_outerShell hrs₁ hrs₁R h₁ hr₁)
    (herglotz_wiechert_inversion_outerShell hrs₂ hrs₂R h₂ hr₂) hg₁ hg₂
    (fun q hq => (hmaps₁ q ⟨hpr.trans hq.1, hq.2⟩).2.le.trans hπ₁)
    (fun q hq => (hmaps₂ q ⟨hpr₂.trans hq.1, hq.2⟩).2.le.trans hπ₂) hclamp

/-- **The index on the shell**, in `ℝ³`: with `ρ₂` `L`-Lipschitz on `[rs₂, R]` and `rs₂ ≤ r₁`,
`|n₁(r₁) - n₂(r₁)| ≤ L R √(4 √(M δ) / ρ₁(r₁)) / r₁`. -/
theorem abs_index_sub_le_of_radialBdryDist_outerShell {n₁ n₂ : ℝ → ℝ}
    {rs₁ rs₂ R r₁ r₂ p₀ M δ L : ℝ}
    (hrs₁ : 0 < rs₁) (hrs₁R : rs₁ < R) (hrs₂ : 0 < rs₂) (hrs₂R : rs₂ < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs₁ R) (h₂ : IsOuterShellHerglotzRadial n₂ rs₂ R)
    (hP : rho n₁ R = rho n₂ R)
    (hp₀₁ : p₀ ∈ Ioo (rho n₁ rs₁) (rho n₁ R)) (hp₀₂ : rho n₂ rs₂ < p₀)
    (hπ₁ : rayAngle n₁ R p₀ ≤ π) (hπ₂ : rayAngle n₂ R p₀ ≤ π)
    (hM : 0 < M) (hδ : 0 < δ)
    (hsmall : 16 * δ < M * min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) ^ 2)
    (hL₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), ∀ q' ∈ Ioo p₀ (rho n₁ R),
      |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|)
    (hL₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), ∀ q' ∈ Ioo p₀ (rho n₂ R),
      |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|)
    (hreal₁ : ∀ q ∈ Ioo p₀ (rho n₁ R), ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R →
      ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
      angle x y = rayAngle n₁ R q → radialBdryDist n₁ R x y = rayTime n₁ R q)
    (hreal₂ : ∀ q ∈ Ioo p₀ (rho n₂ R), ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R →
      ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
      angle x y = rayAngle n₂ R q → radialBdryDist n₂ R x y = rayTime n₂ R q)
    (hdist : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
      angle x y < min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) →
      |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo rs₁ R) (hr₂ : r₂ ∈ Ioo rs₂ R) (hs : rho n₁ r₁ = rho n₂ r₂)
    (hpr : p₀ < rho n₁ r₁) (hr₁₂ : rs₂ ≤ r₁) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Icc rs₂ R, ∀ y ∈ Icc rs₂ R, |rho n₂ x - rho n₂ y| ≤ L * |x - y|) :
    |n₁ r₁ - n₂ r₁| ≤ L * R * √(2 * (2 * √(M * δ)) / rho n₁ r₁) / r₁ := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hlog := abs_log_le_of_radialBdryDist_outerShell e₁ e₂ he₁ he₂ he₁₂ hrs₁ hrs₁R hrs₂ hrs₂R
    h₁ h₂ hP hp₀₁ hp₀₂ hπ₁ hπ₂ hM hδ hsmall hL₁ hL₂ hreal₁ hreal₂ hdist hr₁ hr₂ hs hpr
  have hr₁0 : 0 < r₁ := hrs₁.trans hr₁.1
  have hR : 0 ≤ R := (hrs₁.trans hrs₁R).le
  have hr := abs_sub_le_mul_abs_log hr₁0 (hrs₂.trans hr₂.1) hr₁.2.le hr₂.2.le
  have hρ := hL r₂ ⟨hr₂.1.le, hr₂.2.le⟩ r₁ ⟨hr₁₂, hr₁.2.le⟩
  rw [← hs] at hρ
  have hn : n₁ r₁ - n₂ r₁ = (rho n₁ r₁ - rho n₂ r₁) / r₁ := by
    rw [rho, rho]; field_simp [hr₁0.ne']
  rw [hn, abs_div, abs_of_pos hr₁0]
  refine div_le_div_of_nonneg_right ?_ hr₁0.le
  calc |rho n₁ r₁ - rho n₂ r₁| ≤ L * |r₂ - r₁| := hρ
    _ ≤ L * (R * |Real.log (r₂ / r₁)|) := mul_le_mul_of_nonneg_left hr hL0
    _ ≤ L * R * √(2 * (2 * √(M * δ)) / rho n₁ r₁) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hL0 hR)

/-! ## The boundary collar: realization with no hypothesis on the core -/

/-- If every shell ray above `p₀` is faster than twice the radial crossing of the shell, shell
Clairaut rays realize the boundary distance above `p₀`, whatever the core does (D7's
`radialBdryDist_eq_rayTime_of_shell_dominant`). -/
theorem realizes_of_dominant {n : ℝ → ℝ} {rs R p₀ : ℝ} (hr0 : 0 < rs) (hrR : rs < R)
    (h : IsOuterShellHerglotzRadial n rs R) (hp₀ : p₀ ∈ Ioo (rho n rs) (rho n R))
    (hπ : rayAngle n R p₀ ≤ π)
    (hdom : ∀ q ∈ Ioo p₀ (rho n R), rayTime n R q < 2 * (∫ s in rs..R, n s)) :
    ∀ q ∈ Ioo p₀ (rho n R), ∀ x : V, ‖x‖ = R → ∀ y : V, ‖y‖ = R →
      angle x y = rayAngle n R q → radialBdryDist n R x y = rayTime n R q := by
  intro q hq x hx y hy hang
  have hqI : q ∈ Ioo (rho n rs) (rho n R) := ⟨hp₀.1.trans hq.1, hq.2⟩
  exact radialBdryDist_eq_rayTime_of_shell_dominant hr0 hrR h hqI
    ((h.angle_strictAnti hp₀ hqI hq.1).trans_le hπ) (hdom q hq) hx hy hang

/-- A boundary collar `(p_m, ρ(R))` of ray parameters where every shell ray turns by less than
`π` and is faster than twice the radial crossing of the shell (copied from the proof of D7's
`radial_collar_boundary_rigidity_3D`, with the aperture `θ₀` dropped). -/
theorem exists_dominant_collar {n : ℝ → ℝ} {rs R : ℝ} (hr0 : 0 < rs) (hrR : rs < R)
    (h : IsOuterShellHerglotzRadial n rs R) :
    ∃ p_m ∈ Ioo (rho n rs) (rho n R), ∀ p ∈ Ioo p_m (rho n R),
      rayAngle n R p < π ∧ rayTime n R p < 2 * (∫ s in rs..R, n s) := by
  have hLpos : 0 < 2 * (∫ s in rs..R, n s) := by
    have hpos_on : ∀ s ∈ Icc rs R, 0 < n s := fun s hs => by
      have h1 : 0 < rho n s := (h.rho_rstar_pos hr0).trans_le
        ((h.strictMono_shell hr0 hrR).monotoneOn ⟨le_rfl, hrR.le⟩ hs hs.1)
      exact (mul_pos_iff_of_pos_left (hr0.trans_le hs.1)).1 h1
    have hnc : ContinuousOn n (Icc rs R) := h.cont.mono (Icc_subset_Icc_left hr0.le)
    obtain ⟨s_m, hs_m, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hrR.le) hnc
    have hcm : 0 < n s_m := hpos_on s_m hs_m
    have hle : (R - rs) * n s_m ≤ ∫ s in rs..R, n s := by
      have := intervalIntegral.integral_mono_on hrR.le intervalIntegrable_const
        (hnc.intervalIntegrable_of_Icc (μ := volume) hrR.le) fun s hs => hmin hs
      simpa [intervalIntegral.integral_const] using this
    nlinarith [sub_pos.2 hrR]
  have h1 := h.angle_tendsto_zero.eventually (Iio_mem_nhds pi_pos)
  have h2 := (rayTime_tendsto_zero_outerShell hr0 hrR h).eventually (Iio_mem_nhds hLpos)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  set p_m := max ((rho n rs + rho n R) / 2) (rho n R - δ / 2)
  have hρlt := h.rho_rstar_lt_rho_R hr0 hrR
  have hp_mI : p_m ∈ Ioo (rho n rs) (rho n R) :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  refine ⟨p_m, hp_mI, fun p hp => hsub ⟨?_, hp.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hpm_ge : rho n R - δ / 2 ≤ p_m := le_max_right _ _
  exact ⟨by linarith [hp.1, hpm_ge], by linarith [hp.2]⟩

/-- **Collar stability with no hypothesis on the core**, in `ℝ³`: there is a collar depth `p_c`
such that for every `p₀ ∈ (p_c, ρ(R))` the shell stability bound holds with the realization
hypotheses discharged (only the shell data hypotheses `hL₁, hL₂` and the smallness remain). -/
theorem exists_collar_stability_outerShell_3D {n₁ n₂ : ℝ → ℝ} {rs₁ rs₂ R : ℝ}
    (hrs₁ : 0 < rs₁) (hrs₁R : rs₁ < R) (hrs₂ : 0 < rs₂) (hrs₂R : rs₂ < R)
    (h₁ : IsOuterShellHerglotzRadial n₁ rs₁ R) (h₂ : IsOuterShellHerglotzRadial n₂ rs₂ R)
    (hP : rho n₁ R = rho n₂ R) :
    ∃ p_c ∈ Ioo (max (rho n₁ rs₁) (rho n₂ rs₂)) (rho n₁ R), ∀ p₀ ∈ Ioo p_c (rho n₁ R),
      ∀ {r₁ r₂ M δ : ℝ}, 0 < M → 0 < δ →
      16 * δ < M * min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) ^ 2 →
      (∀ q ∈ Ioo p₀ (rho n₁ R), ∀ q' ∈ Ioo p₀ (rho n₁ R),
        |q - q'| ≤ M * |rayAngle n₁ R q - rayAngle n₁ R q'|) →
      (∀ q ∈ Ioo p₀ (rho n₂ R), ∀ q' ∈ Ioo p₀ (rho n₂ R),
        |q - q'| ≤ M * |rayAngle n₂ R q - rayAngle n₂ R q'|) →
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = R →
        angle x y < min (rayAngle n₁ R p₀) (rayAngle n₂ R p₀) →
        |radialBdryDist n₁ R x y - radialBdryDist n₂ R x y| ≤ δ) →
      r₁ ∈ Ioo rs₁ R → r₂ ∈ Ioo rs₂ R → rho n₁ r₁ = rho n₂ r₂ → p₀ < rho n₁ r₁ →
      |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(M * δ)) / rho n₁ r₁) := by
  obtain ⟨c₁, hc₁, hdom₁⟩ := exists_dominant_collar hrs₁ hrs₁R h₁
  obtain ⟨c₂, hc₂, hdom₂⟩ := exists_dominant_collar hrs₂ hrs₂R h₂
  have hc₂' : c₂ < rho n₁ R := hP ▸ hc₂.2
  refine ⟨max c₁ c₂, ⟨max_lt_max hc₁.1 hc₂.1, max_lt hc₁.2 hc₂'⟩, fun p₀ hp₀ => ?_⟩
  intro r₁ r₂ M δ hM hδ hsmall hL₁ hL₂ hdist hr₁ hr₂ hs hpr
  have hp₁ : p₀ ∈ Ioo c₁ (rho n₁ R) := ⟨(le_max_left _ _).trans_lt hp₀.1, hp₀.2⟩
  have hp₂ : p₀ ∈ Ioo c₂ (rho n₂ R) := ⟨(le_max_right _ _).trans_lt hp₀.1, hP ▸ hp₀.2⟩
  have hp₀₁ : p₀ ∈ Ioo (rho n₁ rs₁) (rho n₁ R) := ⟨hc₁.1.trans hp₁.1, hp₁.2⟩
  have hp₀₂ : p₀ ∈ Ioo (rho n₂ rs₂) (rho n₂ R) := ⟨hc₂.1.trans hp₂.1, hp₂.2⟩
  have hπ₁ := (hdom₁ p₀ hp₁).1.le
  have hπ₂ := (hdom₂ p₀ hp₂).1.le
  have hreal₁ := realizes_of_dominant (V := EuclideanSpace ℝ (Fin 3)) hrs₁ hrs₁R h₁ hp₀₁ hπ₁
    (fun q hq => (hdom₁ q ⟨hp₁.1.trans hq.1, hq.2⟩).2)
  have hreal₂ := realizes_of_dominant (V := EuclideanSpace ℝ (Fin 3)) hrs₂ hrs₂R h₂ hp₀₂ hπ₂
    (fun q hq => (hdom₂ q ⟨hp₂.1.trans hq.1, hq.2⟩).2)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  exact abs_log_le_of_radialBdryDist_outerShell e₁ e₂ he₁ he₂ he₁₂ hrs₁ hrs₁R hrs₂ hrs₂R
    h₁ h₂ hP hp₀₁ hp₀₂.1 hπ₁ hπ₂ hM hδ hsmall hL₁ hL₂ hreal₁ hreal₂ hdist hr₁ hr₂ hs hpr

/-! ## Witness: the Gerver–Markushevich waveguide family -/

/-- On the shell `[e, 3]` of D7's waveguide family `wgN b` the inverse angle map is
`3 e⁻¹ / 2`-Lipschitz, whatever the core `b`: the slope hypothesis holds with `M = 3 e⁻¹ / 2`. -/
theorem wgN_angle_lipschitz (b : ℝ → ℝ) :
    ∀ q ∈ Ioo (1 : ℝ) (3 * exp (-1)), ∀ q' ∈ Ioo (1 : ℝ) (3 * exp (-1)),
      |q - q'| ≤ 3 * exp (-1) / 2 * |rayAngle (wgN b) 3 q - rayAngle (wgN b) 3 q'| := by
  intro q hq q' hq'
  have he : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hmem : ∀ x ∈ Ioo (1 : ℝ) (3 * exp (-1)), x * exp 1 / 3 ∈ Icc (-1 : ℝ) 1 := by
    intro x hx
    have h0 : 0 < x * exp 1 := mul_pos (zero_lt_one.trans hx.1) (exp_pos 1)
    have h1 : x * exp 1 < 3 := by
      have := mul_lt_mul_of_pos_right hx.2 (exp_pos 1)
      rwa [mul_assoc, he, mul_one] at this
    constructor <;> linarith
  have harc := abs_sub_le_abs_arccos_sub (hmem q hq) (hmem q' hq')
  rw [wgN_outerShell_rayAngle_eq hq, wgN_outerShell_rayAngle_eq hq', ← mul_sub, abs_mul,
    abs_two]
  have hqe : q - q' = 3 * exp (-1) * (q * exp 1 / 3 - q' * exp 1 / 3) := by
    have : 3 * exp (-1) * (q * exp 1 / 3 - q' * exp 1 / 3) = (exp (-1) * exp 1) * (q - q') := by
      ring
    rw [this, he, one_mul]
  rw [hqe, abs_mul, abs_of_pos (by positivity)]
  have hc : 0 < 3 * exp (-1) := by positivity
  calc 3 * exp (-1) * |q * exp 1 / 3 - q' * exp 1 / 3|
      ≤ 3 * exp (-1) * |arccos (q * exp 1 / 3) - arccos (q' * exp 1 / 3)| :=
        mul_le_mul_of_nonneg_left harc hc.le
    _ = 3 * exp (-1) / 2 * (2 * |arccos (q * exp 1 / 3) - arccos (q' * exp 1 / 3)|) := by ring

/-- **The witness.** For ANY two waveguide cores `b₁, b₂` (continuous, `b(1) = 0`, `b ≥ 0` on
`[0, 1]`) of D7's family on `B_3 ⊂ ℝ³`, every hypothesis of the shell stability theorem except the
data closeness holds with `p₀ = (1 + 3 e⁻¹) / 2` and `M = 3 e⁻¹ / 2`, so boundary distances within
`δ` below the horizon angle give the bound. The cores are arbitrary and may differ. -/
theorem wgN_outerShell_stability_example {b₁ b₂ : ℝ → ℝ} (hbc₁ : Continuous b₁)
    (hb₁1 : b₁ 1 = 0) (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b₁ t) (hbc₂ : Continuous b₂)
    (hb₂1 : b₂ 1 = 0) (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b₂ t) {δ r₁ r₂ : ℝ} (hδ : 0 < δ)
    (hsmall : 16 * δ < 3 * exp (-1) / 2 *
      min (rayAngle (wgN b₁) 3 ((1 + 3 * exp (-1)) / 2))
        (rayAngle (wgN b₂) 3 ((1 + 3 * exp (-1)) / 2)) ^ 2)
    (hdist : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 3 → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 3 →
      angle x y < min (rayAngle (wgN b₁) 3 ((1 + 3 * exp (-1)) / 2))
        (rayAngle (wgN b₂) 3 ((1 + 3 * exp (-1)) / 2)) →
      |radialBdryDist (wgN b₁) 3 x y - radialBdryDist (wgN b₂) 3 x y| ≤ δ)
    (hr₁ : r₁ ∈ Ioo (exp 1) 3) (hr₂ : r₂ ∈ Ioo (exp 1) 3)
    (hs : rho (wgN b₁) r₁ = rho (wgN b₂) r₂)
    (hpr : (1 + 3 * exp (-1)) / 2 < rho (wgN b₁) r₁) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(3 * exp (-1) / 2 * δ)) / rho (wgN b₁) r₁) := by
  obtain ⟨hsh₁, hπ₁, hreal₁⟩ := wgN_isOuterShellHerglotzRadial hbc₁ hb₁1 hb₁
  obtain ⟨hsh₂, hπ₂, hreal₂⟩ := wgN_isOuterShellHerglotzRadial hbc₂ hb₂1 hb₂
  have hρe₁ := rho_wgN_e hb₁1
  have hρe₂ := rho_wgN_e hb₂1
  have hρ3₁ : rho (wgN b₁) 3 = 3 * exp (-1) := rho_wgN_gt e_lt_three
  have hρ3₂ : rho (wgN b₂) 3 = 3 * exp (-1) := rho_wgN_gt e_lt_three
  have h13 : (1 : ℝ) < 3 * exp (-1) := by
    have := e_lt_three
    have he : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [exp_pos (-1), exp_pos 1]
  have hp₀ : (1 + 3 * exp (-1)) / 2 ∈ Ioo (1 : ℝ) (3 * exp (-1)) :=
    ⟨by linarith, by linarith⟩
  have hp₀₁ : (1 + 3 * exp (-1)) / 2 ∈ Ioo (rho (wgN b₁) (exp 1)) (rho (wgN b₁) 3) := by
    rw [hρe₁, hρ3₁]; exact hp₀
  have hp₀₂ : (1 + 3 * exp (-1)) / 2 ∈ Ioo (rho (wgN b₂) (exp 1)) (rho (wgN b₂) 3) := by
    rw [hρe₂, hρ3₂]; exact hp₀
  have hreal : ∀ {b : ℝ → ℝ}, (∀ p ∈ Ioo (rho (wgN b) (exp 1)) (rho (wgN b) 3),
        ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        angle x y = rayAngle (wgN b) 3 p → radialBdryDist (wgN b) 3 x y = rayTime (wgN b) 3 p) →
      rho (wgN b) (exp 1) < (1 + 3 * exp (-1)) / 2 →
      ∀ q ∈ Ioo ((1 + 3 * exp (-1)) / 2) (rho (wgN b) 3),
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 3 → ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 3 →
        angle x y = rayAngle (wgN b) 3 q → radialBdryDist (wgN b) 3 x y = rayTime (wgN b) 3 q := by
    intro b hr hlt q hq x hx y hy hang
    exact hr q ⟨hlt.trans hq.1, hq.2⟩ x (by simpa using hx) y (by simpa using hy) hang
  have hLip : ∀ (b : ℝ → ℝ), rho (wgN b) 3 = 3 * exp (-1) →
      ∀ q ∈ Ioo ((1 + 3 * exp (-1)) / 2) (rho (wgN b) 3),
      ∀ q' ∈ Ioo ((1 + 3 * exp (-1)) / 2) (rho (wgN b) 3),
      |q - q'| ≤ 3 * exp (-1) / 2 * |rayAngle (wgN b) 3 q - rayAngle (wgN b) 3 q'| := by
    intro b hb3 q hq q' hq'
    rw [hb3] at hq hq'
    exact wgN_angle_lipschitz b q ⟨hp₀.1.trans hq.1, hq.2⟩ q' ⟨hp₀.1.trans hq'.1, hq'.2⟩
  exact abs_log_le_of_radialBdryDist_outerShell
    (EuclideanSpace.single (0 : Fin 3) 1) (EuclideanSpace.single (1 : Fin 3) 1)
    (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left])
    (exp_pos 1) e_lt_three (exp_pos 1) e_lt_three hsh₁ hsh₂ (hρ3₁.trans hρ3₂.symm) hp₀₁ hp₀₂.1
    (hπ₁ _ hp₀₁).le (hπ₂ _ hp₀₂).le (by positivity) hδ hsmall (hLip b₁ hρ3₁) (hLip b₂ hρ3₂)
    (hreal hreal₁ hp₀₁.1) (hreal hreal₂ hp₀₂.1) hdist hr₁ hr₂ hs hpr

end MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D
