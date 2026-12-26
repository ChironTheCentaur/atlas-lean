/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereTheoremB3D
public import MathlibExt.Analysis.Scattering.PhaselessPatchStatement3D
public import MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D

/-!
# Phase retrieval from a patch of one sphere (3D)

Proof of `PhaselessPatchUniqueness`: intensities on an open patch of the sphere `‖x‖ = R_s > 3ρ`
agree on the whole sphere, and Theorem B (`phaselessSphereUniqueness`) finishes.

Along a great circle `t ↦ R_s (cos t • a + sin t • b)` the total field continues to a function
`FF` holomorphic on a strip `|Im t| < η` (`PhaselessCircleContinuation3D`), so the intensity
difference continues to `GG t = FF₁ t · conj (FF₁ (conj t)) - FF₂ t · conj (FF₂ (conj t))`,
holomorphic on the same strip. Starting the circle at a point `p` of the patch and passing it
through any point `q` of the sphere, `GG` vanishes for real `t` near `0`, so it vanishes on the
strip (identity theorem), in particular at the angle of `q`.

## Main results

* `intensity_eq_of_patch`: equal intensities on an open patch give equal intensities at every
  point of the sphere (any incident direction, any two contrasts and fields).
* `phaselessPatchUniqueness : PhaselessPatchUniqueness`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set Function
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.PhaselessCircleContinuation3D
open MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D (exists_unit_perp)

/-- The source `1_X η u` as a function on `ℝ³`. -/
def src {X : Set R3} {hX : MeasurableSet X} (e : SupportedL2 X hX) (w : LInfR3 X) : R3 → ℂ :=
  X.indicator fun y => (e : L2R 3) y * w y

theorem integrable_src {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e : SupportedL2 X hX) (w : LInfR3 X) :
    Integrable (src e w) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  exact (integrable_indicator_iff hX).2 (integrable_eta_mul_u_X hXfin e w).1

theorem src_supp {X : Set R3} {hX : MeasurableSet X} {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e : SupportedL2 X hX) (w : LInfR3 X) (y : R3)
    (hy : src e w y ≠ 0) : ‖y‖ ≤ ρ := by
  by_cases hyX : y ∈ X
  · simpa using hXsub hyX
  · exact absurd (Set.indicator_of_notMem hyX _) hy

theorem helmholtzVolumeRaw_eq_src (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (e : SupportedL2 X hX) (w : LInfR3 X) (x : R3) :
    helmholtzVolumeRaw k e w x =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y, helmholtzGreen3D k (x - y) * src e w y := by
  rw [helmholtzVolumeRaw, ← integral_indicator hX]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [src]
  exact Set.indicator_mul_right X (fun y => helmholtzGreen3D k (x - y)) _

/-- The total field continued along the great circle. -/
def FF (k Rs : ℝ) (a b θ : R3) {X : Set R3} {hX : MeasurableSet X} (e : SupportedL2 X hX)
    (w : LInfR3 X) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) *
      ((Rs : ℂ) * (Complex.cos t * (⟪a, θ⟫ : ℂ) + Complex.sin t * (⟪b, θ⟫ : ℂ)))) +
    ((k ^ 2 : ℝ) : ℂ) * circF k (src e w) Rs a b t

theorem FF_ofReal (k Rs : ℝ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (e : SupportedL2 X hX) (w : LInfR3 X) (t : ℝ) :
    FF k Rs a b θ e w t = totalWavefield3D k θ e w (circPt Rs a b t) := by
  rw [FF, circF_ofReal k _ ha hb hab, totalWavefield3D, helmholtzVolumeRaw_eq_src k hX,
    planeWaveFun]
  congr 3
  simp only [circPt, real_inner_smul_left, inner_add_left]
  push_cast
  ring

theorem differentiableOn_FF (k : ℝ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (θ : R3) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e : SupportedL2 X hX) (w : LInfR3 X) {Rs η : ℝ}
    (hRs : 0 < Rs) (hρ : 0 ≤ ρ) (hη : 2 * ρ * Real.cosh η < Rs) :
    DifferentiableOn ℂ (FF k Rs a b θ e w) {t : ℂ | |t.im| < η} := by
  have h1 : Differentiable ℂ fun t : ℂ => Complex.exp (Complex.I * (k : ℂ) *
      ((Rs : ℂ) * (Complex.cos t * (⟪a, θ⟫ : ℂ) + Complex.sin t * (⟪b, θ⟫ : ℂ)))) := by
    fun_prop
  exact h1.differentiableOn.add ((differentiableOn_circF k (integrable_src hX hXsub e w) ha hb
    hab hRs hρ hη (src_supp hXsub e w)).const_mul _)

/-- The continued intensity difference. -/
def GG (k Rs : ℝ) (a b θ : R3) {X : Set R3} {hX : MeasurableSet X}
    (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X) (t : ℂ) : ℂ :=
  FF k Rs a b θ e₁ w₁ t * conj (FF k Rs a b θ e₁ w₁ (conj t)) -
    FF k Rs a b θ e₂ w₂ t * conj (FF k Rs a b θ e₂ w₂ (conj t))

theorem GG_ofReal (k Rs : ℝ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X)
    (t : ℝ) :
    GG k Rs a b θ e₁ e₂ w₁ w₂ t =
      ((‖totalWavefield3D k θ e₁ w₁ (circPt Rs a b t)‖ ^ 2 -
        ‖totalWavefield3D k θ e₂ w₂ (circPt Rs a b t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [GG, Complex.conj_ofReal, FF_ofReal k Rs ha hb hab θ hX, FF_ofReal k Rs ha hb hab θ hX,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem conj_mem_strip {η : ℝ} {t : ℂ} (ht : t ∈ {t : ℂ | |t.im| < η}) :
    conj t ∈ {t : ℂ | |t.im| < η} := by
  simpa [abs_neg] using ht

theorem differentiableOn_GG (k : ℝ) {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (θ : R3) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X)
    {Rs η : ℝ} (hRs : 0 < Rs) (hρ : 0 ≤ ρ) (hη : 2 * ρ * Real.cosh η < Rs) :
    DifferentiableOn ℂ (GG k Rs a b θ e₁ e₂ w₁ w₂) {t : ℂ | |t.im| < η} := by
  have hUo : IsOpen {t : ℂ | |t.im| < η} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hcc : ∀ (e : SupportedL2 X hX) (w : LInfR3 X),
      DifferentiableOn ℂ (fun t => conj (FF k Rs a b θ e w (conj t))) {t : ℂ | |t.im| < η} := by
    intro e w t ht
    have hd := ((differentiableOn_FF k ha hb hab θ hX hXsub e w hRs hρ hη).differentiableAt
      (hUo.mem_nhds (conj_mem_strip ht))).conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableWithinAt
  exact ((differentiableOn_FF k ha hb hab θ hX hXsub e₁ w₁ hRs hρ hη).mul (hcc e₁ w₁)).sub
    ((differentiableOn_FF k ha hb hab θ hX hXsub e₂ w₂ hRs hρ hη).mul (hcc e₂ w₂))

/-- Every unit `c` lies on a great circle through the unit `a`: `c = cos T • a + sin T • b`. -/
theorem exists_circle_through {a c : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
    ∃ b : R3, ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ ∃ T : ℝ, Real.cos T • a + Real.sin T • b = c := by
  set α : ℝ := ⟪a, c⟫
  set w : R3 := c - α • a
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have haw : ⟪a, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, haa, α]; ring
  have hw2 : ‖w‖ ^ 2 = 1 - α ^ 2 := by
    have h := norm_add_sq_real (α • a) w
    rw [show α • a + w = c by simp [w], hc, real_inner_smul_left, haw, norm_smul, ha,
      Real.norm_eq_abs] at h
    nlinarith [sq_abs α]
  obtain ⟨b, hb, hab, hwb⟩ : ∃ b : R3, ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ w = ‖w‖ • b := by
    by_cases hw : w = 0
    · obtain ⟨e, he, hae, -⟩ := exists_unit_perp a a
      exact ⟨e, he, hae, by rw [hw, norm_zero, zero_smul]⟩
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
      · rw [real_inner_smul_right, haw, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hwn, one_smul]
  have hα : |α| ≤ 1 := by
    have := abs_real_inner_le_norm a c
    rwa [ha, hc, one_mul] at this
  refine ⟨b, hb, hab, Real.arccos α, ?_⟩
  rw [Real.cos_arccos (abs_le.1 hα).1 (abs_le.1 hα).2, Real.sin_arccos, ← hw2,
    Real.sqrt_sq (norm_nonneg _), ← hwb]
  simp [w]

/-- A strip on which the circle continuation is holomorphic. -/
theorem exists_strip {ρ Rs : ℝ} (hρ : 0 < ρ) (hRs : 3 * ρ < Rs) :
    ∃ η : ℝ, 0 < η ∧ 2 * ρ * Real.cosh η < Rs := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cosh x < 3 / 2 :=
    Real.continuous_cosh.continuousAt.eventually_lt continuousAt_const (by
      rw [Real.cosh_zero]; norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have h := hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  nlinarith

/-- **Patch to sphere.** If two total fields have equal intensities at every point of an open
patch `U ∩ {‖x‖ = R_s}` (`R_s > 3ρ`), they have equal intensities at every point of the
sphere. -/
theorem intensity_eq_of_patch (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX)
    (w₁ w₂ : LInfR3 X) {Rs : ℝ} (hRs : 3 * ρ < Rs) {U : Set R3} (hU : IsOpen U) {p : R3}
    (hpU : p ∈ U) (hp : ‖p‖ = Rs)
    (hdata : ∀ x : R3, x ∈ U → ‖x‖ = Rs →
      ‖totalWavefield3D k θ e₁ w₁ x‖ ^ 2 = ‖totalWavefield3D k θ e₂ w₂ x‖ ^ 2)
    {q : R3} (hq : ‖q‖ = Rs) :
    ‖totalWavefield3D k θ e₁ w₁ q‖ ^ 2 = ‖totalWavefield3D k θ e₂ w₂ q‖ ^ 2 := by
  have hRs0 : 0 < Rs := by linarith
  set a : R3 := Rs⁻¹ • p
  set c : R3 := Rs⁻¹ • q
  have hnorm : ∀ v : R3, ‖v‖ = Rs → ‖Rs⁻¹ • v‖ = 1 := fun v hv => by
    rw [norm_smul, hv, norm_inv, Real.norm_eq_abs, abs_of_pos hRs0, inv_mul_cancel₀ hRs0.ne']
  obtain ⟨b, hb, hab, T, hT⟩ := exists_circle_through (hnorm p hp) (hnorm q hq)
  have ha := hnorm p hp
  have hp' : circPt Rs a b 0 = p := by
    rw [circPt_zero, smul_smul, mul_inv_cancel₀ hRs0.ne', one_smul]
  have hq' : circPt Rs a b T = q := by
    rw [circPt, hT, smul_smul, mul_inv_cancel₀ hRs0.ne', one_smul]
  obtain ⟨η, hη0, hη⟩ := exists_strip hρ hRs
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 ((continuous_circPt Rs a b).isOpen_preimage U hU) 0
    (by rw [mem_preimage, hp']; exact hpU)
  have h0 : ∀ t : ℝ, |t| < δ → GG k Rs a b θ e₁ e₂ w₁ w₂ t = 0 := fun t ht => by
    rw [GG_ofReal k Rs ha hb hab θ hX]
    have hmem : circPt Rs a b t ∈ U := hδU (by rw [mem_ball, Real.dist_eq, sub_zero]; exact ht)
    rw [hdata _ hmem (norm_circPt ha hb hab hRs0.le t), sub_self, Complex.ofReal_zero]
  have hz := eq_zero_of_eq_zero_near_zero
    (differentiableOn_GG k ha hb hab θ hX hXsub e₁ e₂ w₁ w₂ hRs0 hρ.le hη) hδ h0
    (z := (T : ℂ)) (by rw [Complex.ofReal_im, abs_zero]; exact hη0)
  rw [GG_ofReal k Rs ha hb hab θ hX, hq', Complex.ofReal_eq_zero, sub_eq_zero] at hz
  exact hz

/-- **Theorem B on a patch.** Phaseless total-field data on an open patch of one sphere
`‖x‖ = R_s > 3ρ`, for every incident direction, at one `k > 0`, determine a non-resonant
contrast. -/
theorem phaselessPatchUniqueness : PhaselessPatchUniqueness := by
  intro k hk X hX ρ hρ hXsub η₁ η₂ hu₁ hu₂ Rs hRs U hU hne hdata
  obtain ⟨p, hpU, hp⟩ := hne
  exact phaselessSphereUniqueness hk hX hρ hXsub η₁ η₂ hu₁ hu₂ hRs fun x θ hx hθ =>
    intensity_eq_of_patch k θ hX hρ hXsub _ _ _ _ hRs hU hpU hp
      (fun x' hx' hx'n => hdata x' θ hx' hx'n hθ) hx

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
