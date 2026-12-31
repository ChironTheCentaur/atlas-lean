/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereNear3D
public import MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND
public import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/-!
# Phaseless sphere step: zero field on a sphere forces a zero far field

The radial flux integral `J(P) = ∫ fluxDensity · P'(‖x‖)/‖x‖` is zero for every admissible
profile when the field vanishes on the sphere `‖x‖ = Rs` (`flux_eq_zero_of_sphere`). Far out,
in spherical coordinates, `J(P) = ∫ P'(r) g(r) dr` with
`g(r) = r ∫_{S²} fluxDensity(rω) dσ ≥ k ∫_{S²} |r v(rω)|² dσ - K/r` (outgoing Sommerfeld bound),
and `∫_{S²} |r v(rω)|² → ∫_{S²} |A_∞|²` (`tendsto_flux_S2`). A profile with its transition far
out therefore gives `J(P) ≥ k ∫|A_∞|²/4` if `∫|A_∞|² > 0`, a contradiction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

theorem im_conj_mul_I_mul (w z : ℂ) (k : ℝ) :
    (conj w * (Complex.I * (k : ℂ) * w + z)).im = k * ‖w‖ ^ 2 + (conj w * z).im := by
  have h : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem deriv_stProfile_eq_zero {c ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t < c ∨ c + ε < t) :
    deriv (stProfile c ε) t = 0 := by
  rw [deriv_stProfile, deriv_smoothTransition_eq_zero, zero_div]
  rcases ht with h | h
  · left; exact div_neg_of_neg_of_pos (by linarith) hε
  · right; rw [lt_div_iff₀ hε]; linarith

theorem monotone_stProfile (c : ℝ) {ε : ℝ} (hε : 0 < ε) : Monotone (stProfile c ε) :=
  fun _ _ h => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)

theorem continuous_deriv_stProfile (c ε : ℝ) : Continuous (deriv (stProfile c ε)) :=
  (contDiff_stProfile c ε).continuous_deriv le_rfl

theorem integral_deriv_stProfile {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), deriv (stProfile c ε) t = 1 := by
  have hcs : HasCompactSupport (deriv (stProfile c ε)) :=
    HasCompactSupport.intro (isCompact_Icc (a := c) (b := c + ε)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      exact deriv_stProfile_eq_zero hε ht
  have hint := ((continuous_deriv_stProfile c ε).integrable_of_hasCompactSupport (μ := volume) hcs).integrableOn
    (s := Ioi (0 : ℝ))
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := stProfile c ε) (m := 1)
    (contDiff_stProfile c ε).continuous.continuousWithinAt
    (fun x _ => ((contDiff_stProfile c ε).differentiable one_ne_zero x).hasDerivAt) hint
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (c + ε)] with t ht
      exact (stProfile_eq_one hε ht).symm))
  rw [this, stProfile_eq_zero hε hc, sub_zero]

/-- `∂_x v(x)` at `x = rω` is `r` times the radial derivative. -/
theorem fderiv_raw_self_eq_radial (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : R < r) :
    fderiv ℝ (helmholtzVolumeRaw k η u) (r • ω) (r • ω) =
      (r : ℂ) * deriv (fun t : ℝ => helmholtzVolumeRaw k η u (t • ω)) r := by
  have hr0 : 0 < r := hR.trans hr
  have hx : R < ‖r • ω‖ := by
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hr0]; exact hr
  have hD := (hasFDerivAt_raw_exterior k hR hXsub η u hx).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => helmholtzVolumeRaw k η u (t • ω))
      (fderiv ℝ (helmholtzVolumeRaw k η u) (r • ω) ((1 : ℝ) • ω)) r := by
    have hs : HasDerivAt (fun t : ℝ => t • ω) ((1 : ℝ) • ω) r := (hasDerivAt_id r).smul_const ω
    exact hD.comp_hasDerivAt r hs
  rw [hc.deriv, one_smul, map_smul, Complex.real_smul]

/-- The constant of the outgoing Sommerfeld bound, times `r²`. -/
def sommerfeldConst (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (R : ℝ)
    (η : SupportedL2 X hX) (u : LInfR3 X) : ℝ :=
  k ^ 2 * (|k| * R + 1) * Real.sqrt (volume X).toReal / Real.pi * ‖η‖ * ‖u‖

theorem sommerfeldConst_nonneg (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (η : SupportedL2 X hX) (u : LInfR3 X) : 0 ≤ sommerfeldConst k R η u := by
  unfold sommerfeldConst; positivity

/-- **Pointwise far-zone lower bound on the flux:** `r · flux(rω) ≥ k |r v(rω)|² - K/r`. -/
theorem flux_lower_bound (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 2 * R + 1 ≤ r) :
    k * ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • ω)‖ ^ 2 -
        (farFieldAmpBound k η u + farFieldRemConst k R η u) * sommerfeldConst k R η u / r ≤
      r * fluxDensity k η u (r • ω) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  set v := helmholtzVolumeRaw k η u
  set Mb := farFieldAmpBound k η u
  set C := farFieldRemConst k R η u
  set C1 := sommerfeldConst k R η u
  have hC := farFieldRemConst_nonneg k hR η u
  have hMb := farFieldAmpBound_nonneg k η u
  have hC1 := sommerfeldConst_nonneg k hR η u
  set w : ℂ := (r : ℂ) * v (r • ω) with hw
  set D := deriv (fun t : ℝ => v (t • ω)) r with hDdef
  set E := D - Complex.I * k * v (r • ω) with hEdef
  have hE : ‖E‖ ≤ C1 / r ^ 2 := by
    have h := norm_radialDeriv_sub_ik_le k hR hXsub η u hω (r := r) (by linarith)
    refine h.trans (le_of_eq ?_)
    simp only [C1, sommerfeldConst]
    field_simp
  have hwle : ‖w‖ ≤ Mb + C / r := by
    have h1 := norm_normalizedScattered_sub_le k hR hXsub η u hω (r := r) (by linarith)
    have h2 := norm_normalizedScattered k η u r ω
    have h3 : ‖farFieldAmplitude3D k η u ω‖ ≤ Mb := norm_farFieldAmplitude3D_le k ω hXsub η u
    have h4 := norm_sub_norm_le (normalizedScattered k η u r ω) (farFieldAmplitude3D k η u ω)
    rw [h2] at h4
    linarith
  have hflux : r * fluxDensity k η u (r • ω) = k * ‖w‖ ^ 2 + (conj w * ((r : ℂ) * E)).im := by
    unfold fluxDensity
    rw [fderiv_raw_self_eq_radial k hR hXsub η u hω (by linarith), ← im_conj_mul_I_mul]
    have h1 : Complex.I * k * w + (r : ℂ) * E = (r : ℂ) * D := by
      simp only [hw, hEdef]; ring
    have h2 : conj w = (r : ℂ) * conj (v (r • ω)) := by
      simp only [hw, map_mul, Complex.conj_ofReal]
    rw [h1, h2, mul_assoc, Complex.im_ofReal_mul]
  have hrem : |(conj w * ((r : ℂ) * E)).im| ≤ (Mb + C) * C1 / r := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_mul (r : ℂ) E, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    calc ‖w‖ * (r * ‖E‖) ≤ (Mb + C / r) * (r * (C1 / r ^ 2)) := by gcongr
      _ = (Mb + C / r) * C1 / r := by field_simp
      _ ≤ (Mb + C) * C1 / r := by
          gcongr
          exact div_le_self hC hr1
  rw [hflux]
  linarith [neg_abs_le (conj w * ((r : ℂ) * E)).im]

/-- Spherical form of the radial flux integral for the profile `stProfile r r`. -/
theorem flux_integral_spherical (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) {r : ℝ} (hr : R < r) :
    ∫ x, fluxDensity k η u x * (deriv (stProfile r r) ‖x‖ / ‖x‖) =
      ∫ t in Ioi (0 : ℝ), ∫ ω : S2,
        deriv (stProfile r r) t * (t * fluxDensity k η u (t • (ω : R3))) ∂σS2 := by
  have hr0 : 0 < r := hR.trans hr
  have hFint := integrable_flux_mul k hR hXsub η u (continuous_deriv_stProfile r r) (a := r)
    (B := r + r) hr fun t ht => deriv_stProfile_eq_zero hr0 ht
  rw [integral_R3_eq_spherical hFint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hn : ∀ ω : S2, ‖t • (ω : R3)‖ = t := fun ω => by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  simp only [hn]
  rw [integral_mul_const, integral_const_mul, integral_const_mul]
  field_simp

/-- **Sphere step.** For `k > 0`, if the exterior field vanishes on the sphere `‖x‖ = Rs`
(`Rs > R`), then `∫_{S²} |A_∞|² dσ = 0`. -/
theorem integral_norm_farField_sq_eq_zero {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {Rs : ℝ} (hRs : R < Rs)
    (hv0 : ∀ x : R3, ‖x‖ = Rs → helmholtzVolumeRaw k η u x = 0) :
    ∫ ω : S2, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 ∂σS2 = 0 := by
  set v := helmholtzVolumeRaw k η u
  set F := ∫ ω : S2, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 ∂σS2
  have hF0 : 0 ≤ F := integral_nonneg fun _ => by positivity
  by_contra hne
  have hFpos : 0 < F := lt_of_le_of_ne hF0 (Ne.symm hne)
  set Mb := farFieldAmpBound k η u
  set C := farFieldRemConst k R η u
  set C1 := sommerfeldConst k R η u
  have hC := farFieldRemConst_nonneg k hR η u
  have hMb := farFieldAmpBound_nonneg k η u
  have hC1 := sommerfeldConst_nonneg k hR η u
  set V := σS2.real (univ : Set S2)
  have hV : 0 ≤ V := measureReal_nonneg
  set K0 := (Mb + C) * C1 * V
  have hK0 : 0 ≤ K0 := by positivity
  set c := k * F / 4
  have hc : 0 < c := by positivity
  have hev1 : ∀ᶠ t : ℝ in atTop, F / 2 < ∫ ω : S2, ‖(t : ℂ) * v (t • (ω : R3))‖ ^ 2 ∂σS2 :=
    (tendsto_flux_S2 k hR hXsub η u).eventually (Ioi_mem_nhds (half_lt_self hFpos))
  have hev2 : ∀ᶠ t : ℝ in atTop, K0 / t < c :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (Iio_mem_nhds hc)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev1.and hev2)
  set r := max N (max (2 * R + 1) Rs)
  have hrN : N ≤ r := le_max_left _ _
  have hrR : 2 * R + 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrRs : Rs ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hr0 : 0 < r := by linarith
  have hRr : R < r := by linarith
  set P := stProfile r r
  -- the flux integral is zero
  have hJ0 : ∫ x, fluxDensity k η u x * (deriv P ‖x‖ / ‖x‖) = 0 :=
    flux_eq_zero_of_sphere k hR hXsub η u hRs hv0 (contDiff_stProfile r r) (B := r + r)
      (fun t ht => stProfile_eq_zero hr0 (ht.trans hrRs)) (fun t ht => stProfile_eq_one hr0 ht)
  rw [flux_integral_spherical k hR hXsub η u hRr] at hJ0
  set Φ : ℝ × S2 → ℝ := fun p => deriv P p.1 * (p.1 * fluxDensity k η u (p.1 • (p.2 : R3)))
  have hΦ : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, ω⟩
    by_cases ht : t < r
    · have hev : Φ =ᶠ[𝓝 (t, ω)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show (t, ω) ∈ {p : ℝ × S2 | p.1 < r} from ht)] with p hp
        show deriv P p.1 * _ = 0
        rw [show deriv P p.1 = 0 from deriv_stProfile_eq_zero hr0 (Or.inl hp), zero_mul]
      exact continuousAt_const.congr hev.symm
    · have htR : R < t := by linarith [not_lt.1 ht]
      have hmem : R < ‖t • (ω : R3)‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs,
          abs_of_pos (hR.trans htR)]; exact htR
      have hfl : ContinuousAt (fluxDensity k η u) (t • (ω : R3)) :=
        (continuousOn_fluxDensity k hR hXsub η u).continuousAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hmem)
      have hsm : Continuous fun p : ℝ × S2 => p.1 • (p.2 : R3) :=
        continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_deriv_stProfile r r).comp continuous_fst).continuousAt.mul
        (continuous_fst.continuousAt.mul
          (show ContinuousAt (fun p : ℝ × S2 => fluxDensity k η u (p.1 • (p.2 : R3))) (t, ω) from
            hfl.comp_of_eq hsm.continuousAt rfl))
  set G : ℝ → ℝ := fun t => ∫ ω : S2, Φ (t, ω) ∂σS2
  have hGc : Continuous G := by
    have := continuous_parametric_integral_of_continuous (μ := σS2)
      (f := fun t (ω : S2) => Φ (t, ω)) hΦ isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hGcs : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_Icc (a := r) (b := r + r)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      have hd : deriv P t = 0 := deriv_stProfile_eq_zero hr0 ht
      show ∫ ω : S2, deriv P t * _ ∂σS2 = 0
      rw [hd]; simp
  have hGint : IntegrableOn G (Ioi (0 : ℝ)) :=
    (hGc.integrable_of_hasCompactSupport (μ := volume) hGcs).integrableOn
  have hP'cs : HasCompactSupport (deriv P) :=
    HasCompactSupport.intro (isCompact_Icc (a := r) (b := r + r)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      exact deriv_stProfile_eq_zero hr0 ht
  have hP'int : IntegrableOn (fun t => deriv P t * c) (Ioi (0 : ℝ)) :=
    (((continuous_deriv_stProfile r r).integrable_of_hasCompactSupport (μ := volume)
      hP'cs).mul_const c).integrableOn
  have hpt : ∀ t ∈ Ioi (0 : ℝ), deriv P t * c ≤ G t := by
    intro t _
    by_cases hd : deriv P t = 0
    · show deriv P t * c ≤ ∫ ω : S2, deriv P t * _ ∂σS2
      rw [hd]; simp
    have htr : r ≤ t := by
      by_contra h; exact hd (deriv_stProfile_eq_zero hr0 (Or.inl (lt_of_not_ge h)))
    have hd0 : 0 ≤ deriv P t := (monotone_stProfile r hr0).deriv_nonneg
    have htR : 2 * R + 1 ≤ t := hrR.trans htr
    have ht0 : 0 < t := by linarith
    have hNt := hN t (hrN.trans htr)
    show deriv P t * c ≤ ∫ ω : S2, deriv P t * (t * fluxDensity k η u (t • (ω : R3))) ∂σS2
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hd0
    -- lower bound on the angular integral
    have hvc : ContinuousOn v {x : R3 | R < ‖x‖} := fun x hx =>
      (hasFDerivAt_raw_exterior k hR hXsub η u hx).continuousAt.continuousWithinAt
    have hmaps : ∀ ω : S2, t • (ω : R3) ∈ {x : R3 | R < ‖x‖} := fun ω => by
      show R < ‖t • (ω : R3)‖
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
      linarith
    have hsm : Continuous fun ω : S2 => t • (ω : R3) :=
      (continuous_const (y := t)).smul continuous_subtype_val
    have hint1 : Integrable (fun ω : S2 => t * fluxDensity k η u (t • (ω : R3))) σS2 :=
      (continuous_const.mul ((continuousOn_fluxDensity k hR hXsub η u).comp_continuous hsm
        hmaps)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : S2 => k * ‖(t : ℂ) * v (t • (ω : R3))‖ ^ 2 -
        (Mb + C) * C1 / t) σS2 :=
      ((continuous_const.mul ((continuous_const.mul (hvc.comp_continuous hsm hmaps)).norm.pow
        2)).sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlow := integral_mono hint2 hint1 fun ω =>
      flux_lower_bound k hR hXsub η u (norm_eq_of_mem_sphere ω) htR
    have hsq : Integrable (fun ω : S2 => ‖(t : ℂ) * v (t • (ω : R3))‖ ^ 2) σS2 :=
      ((continuous_const.mul (hvc.comp_continuous hsm hmaps)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (hsq.const_mul k) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul] at hlow
    have h1 := hNt.1
    have h2 := hNt.2
    have hK : V * ((Mb + C) * C1 / t) = K0 / t := by simp only [K0]; ring
    rw [hK] at hlow
    have : k * (F / 2) ≤ k * ∫ ω : S2, ‖(t : ℂ) * v (t • (ω : R3))‖ ^ 2 ∂σS2 :=
      mul_le_mul_of_nonneg_left h1.le hk.le
    simp only [c] at h2 ⊢
    linarith
  have hmono := setIntegral_mono_on hP'int hGint measurableSet_Ioi hpt
  rw [integral_mul_const, integral_deriv_stProfile hr0.le hr0, one_mul] at hmono
  have : ∫ t in Ioi (0 : ℝ), G t = 0 := hJ0
  linarith

/-- **Sphere step, pointwise form.** For `k > 0`, if the exterior field vanishes on the sphere
`‖x‖ = Rs` (`Rs > R`), then the far-field pattern vanishes in every direction. -/
theorem farFieldAmplitude3D_eq_zero_of_sphere {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {Rs : ℝ} (hRs : R < Rs)
    (hv0 : ∀ x : R3, ‖x‖ = Rs → helmholtzVolumeRaw k η u x = 0) {ω : R3} (hω : ‖ω‖ = 1) :
    farFieldAmplitude3D k η u ω = 0 := by
  have h0 := integral_norm_farField_sq_eq_zero hk hR hXsub η u hRs hv0
  have hAc : Continuous fun ω : S2 => farFieldAmplitude3D k η u (ω : R3) :=
    (continuous_farFieldAmplitude3D k hXsub η u).comp continuous_subtype_val
  have hsqc : Continuous fun ω : S2 => ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 :=
    hAc.norm.pow 2
  have hint : Integrable (fun ω : S2 => ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2) σS2 :=
    hsqc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint).1 h0
  have heq := (hsqc.ae_eq_iff_eq σS2 continuous_const).1 hae
  have h1 : ‖farFieldAmplitude3D k η u ω‖ ^ 2 = 0 := congrFun heq ⟨ω, by simpa using hω⟩
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
