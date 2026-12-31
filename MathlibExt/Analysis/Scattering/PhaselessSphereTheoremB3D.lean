/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessExpansion3D

/-!
# Theorem B: phaseless data on one sphere determine the contrast (3D)

`phaselessSphereUniqueness : PhaselessSphereUniqueness` (the statement frozen in
`PhaselessSphereStatement3D`). Proof:

1. Mixed reciprocity: for `‖x‖ = R_s`, `θ ↦ u^s(x, θ)` is the far field at `-θ` of one source
   `g_x` supported in the ball (`helmholtzVolumeRaw_totalField_eq_farFieldInt`).
2. `|u(x, θ)|² - 1` is the far field of three sources on balls around `-x`, `x`, `0`
   (`norm_sq_sub_one_eq`); equal intensities make the far field of the three differences zero.
3. Three-ball separation (`phaselessSeparation3`; centres on a line, ball 1 at distance
   `R_s > 3ρ` from ball 3): the far field of the first difference is zero, so
   `u^s_1(x, θ) = u^s_2(x, θ)` on the whole sphere, for every `θ`.
4. Sphere step (`farFieldAmplitude3D_eq_zero_of_sphere`): the scattered fields' difference
   vanishes on the sphere, so the far fields agree for every `θ` and `ω`.
5. Main's `planeWave_farField_uniqueness` (fixed `k`, non-resonant contrasts).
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
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D (lInfToSupportedL2)
open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

theorem integrable_ffKernel_mul (k : ℝ) (ω : R3) {f : R3 → ℂ} (hf : Integrable f) :
    Integrable fun y => ffKernel k ω y * f y :=
  hf.bdd_mul (c := 1) (continuous_ffKernel k ω).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_ffKernel k ω y).le)

theorem farFieldInt_add (k : ℝ) {f h : R3 → ℂ} (hf : Integrable f) (hh : Integrable h) (ω : R3) :
    farFieldInt k (f + h) ω = farFieldInt k f ω + farFieldInt k h ω := by
  rw [farFieldInt_eq, farFieldInt_eq, farFieldInt_eq, ← integral_add
    (integrable_ffKernel_mul k ω hf) (integrable_ffKernel_mul k ω hh)]
  congr 1; funext y; simp only [Pi.add_apply]; ring

theorem farFieldInt_sub (k : ℝ) {f h : R3 → ℂ} (hf : Integrable f) (hh : Integrable h) (ω : R3) :
    farFieldInt k (f - h) ω = farFieldInt k f ω - farFieldInt k h ω := by
  rw [farFieldInt_eq, farFieldInt_eq, farFieldInt_eq, ← integral_sub
    (integrable_ffKernel_mul k ω hf) (integrable_ffKernel_mul k ω hh)]
  congr 1; funext y; simp only [Pi.sub_apply]; ring

theorem integrable_pointSource (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) {x : R3} (hx : ρ < ‖x‖) :
    Integrable (pointSource k hX hρ hXsub η hx) :=
  (integrable_transposeSource (k := k) hρ hXsub η _).const_mul _

theorem memLp_pointSource (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) {x : R3} (hx : ρ < ‖x‖) :
    MemLp (pointSource k hX hρ hXsub η hx) 2 :=
  (memLp_indicator_eta_mul (transposeH k hρ hXsub η (greenDatum k hX hXsub η hx))
    (oneX X)).const_mul _

theorem pointSource_eq_zero (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) {x : R3} (hx : ρ < ‖x‖)
    (y : R3) (hy : ρ < ‖y‖) : pointSource k hX hρ hXsub η hx y = 0 := by
  unfold pointSource
  rw [transposeSource_eq_zero hρ hXsub η _ y hy, mul_zero]

/-- `1_X (η u)` as an element of `L²(X)`. -/
def etaMul {X : Set R3} (hX : MeasurableSet X) (η : SupportedL2 X hX) (u : LInfR3 X) :
    SupportedL2 X hX :=
  supportedOf hX _ (memLp_indicator_eta_mul η u) (indicator_notMem_eq_zero _)

/-- A bounded kernel against `(1_X η₁u₁ - 1_X η₂u₂) · 1` splits into the two pairings. -/
theorem integral_kernel_etaMul_sub {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X)
    {K : R3 → ℂ} (hK : AEStronglyMeasurable K ((volume : Measure R3).restrict X)) {C : ℝ}
    (hKb : ∀ᵐ y ∂(volume : Measure R3).restrict X, ‖K y‖ ≤ C) :
    ∫ y in X, K y * (((etaMul hX e₁ w₁ - etaMul hX e₂ w₂ : SupportedL2 X hX) : L2R 3) y *
        oneX X y) =
      (∫ y in X, K y * ((e₁ : L2R 3) y * w₁ y)) - ∫ y in X, K y * ((e₂ : L2R 3) y * w₂ y) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have i₁ := (integrable_eta_mul_u_X hXfin e₁ w₁).1.bdd_mul hK hKb
  have i₂ := (integrable_eta_mul_u_X hXfin e₂ w₂).1.bdd_mul hK hKb
  have hs : ∫ y in X, (K y * ((e₁ : L2R 3) y * w₁ y) - K y * ((e₂ : L2R 3) y * w₂ y)) =
      (∫ y in X, K y * ((e₁ : L2R 3) y * w₁ y)) - ∫ y in X, K y * ((e₂ : L2R 3) y * w₂ y) :=
    integral_sub i₁ i₂
  rw [← hs]
  refine integral_congr_ae ?_
  have hc : (((etaMul hX e₁ w₁ - etaMul hX e₂ w₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volume]
      ((etaMul hX e₁ w₁ : L2R 3) : R3 → ℂ) - ((etaMul hX e₂ w₂ : L2R 3) : R3 → ℂ) := by
    rw [Submodule.coe_sub]; exact Lp.coeFn_sub _ _
  have h1 := supportedOf_coeFn hX _ (memLp_indicator_eta_mul e₁ w₁) (indicator_notMem_eq_zero _)
  have h2 := supportedOf_coeFn hX _ (memLp_indicator_eta_mul e₂ w₂) (indicator_notMem_eq_zero _)
  filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae h1, ae_restrict_of_ae h2, oneX_coeFn X,
    ae_restrict_mem hX] with y h0 hy1 hy2 hy3 hy
  rw [h0, Pi.sub_apply, etaMul, etaMul, hy1, hy2, hy3, Set.indicator_of_mem hy,
    Set.indicator_of_mem hy]
  ring

theorem helmholtzVolumeRaw_etaMul_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X)
    {x : R3} (hx : ρ < ‖x‖) :
    helmholtzVolumeRaw k (etaMul hX e₁ w₁ - etaMul hX e₂ w₂) (oneX X) x =
      helmholtzVolumeRaw k e₁ w₁ x - helmholtzVolumeRaw k e₂ w₂ x := by
  have hb := memLp_greenColumn k hX hXsub hx
  rw [helmholtzVolumeRaw, helmholtzVolumeRaw, helmholtzVolumeRaw, ← mul_sub,
    integral_kernel_etaMul_sub hX hXsub e₁ e₂ w₁ w₂ (K := fun y => helmholtzGreen3D k (x - y))
      hb.aestronglyMeasurable (C := (4 * Real.pi * (‖x‖ - ρ))⁻¹) ?_]
  refine (ae_restrict_iff' hX).2 (Eventually.of_forall fun y hy => ?_)
  have hy' : ‖y‖ ≤ ρ := by simpa using hXsub hy
  have hd : ‖x‖ - ρ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  rw [norm_helmholtzGreen3D]
  exact inv_anti₀ (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)

theorem farFieldAmplitude3D_etaMul_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX) (w₁ w₂ : LInfR3 X)
    (ω : R3) :
    farFieldAmplitude3D k (etaMul hX e₁ w₁ - etaMul hX e₂ w₂) (oneX X) ω =
      farFieldAmplitude3D k e₁ w₁ ω - farFieldAmplitude3D k e₂ w₂ ω := by
  rw [farFieldAmplitude3D, farFieldAmplitude3D, farFieldAmplitude3D, ← mul_sub,
    integral_kernel_etaMul_sub hX hXsub e₁ e₂ w₁ w₂
      (K := fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))))
      (continuous_ffKernel k ω).aestronglyMeasurable (C := 1)
      (Eventually.of_forall fun y => (norm_ffKernel k ω y).le)]

/-- Steps 1-3: equal intensities on the sphere give equal scattered fields there. -/
theorem scattered_eq_of_intensity {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX)
    (hu₁ : IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub e₁))
    (hu₂ : IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub e₂)) {Rs : ℝ} (hRs : 3 * ρ < Rs)
    {x θ : R3} (hx : ‖x‖ = Rs) (hθ : ‖θ‖ = 1)
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖totalWavefield3D k (-ω) e₁ (totalField k hX hρ hXsub e₁ (-ω)) x‖ ^ 2 =
        ‖totalWavefield3D k (-ω) e₂ (totalField k hX hρ hXsub e₂ (-ω)) x‖ ^ 2) :
    helmholtzVolumeRaw k e₁ (totalField k hX hρ hXsub e₁ θ) x =
      helmholtzVolumeRaw k e₂ (totalField k hX hρ hXsub e₂ θ) x := by
  have hxρ : ρ < ‖x‖ := by linarith
  set g₁ := pointSource k hX hρ hXsub e₁ hxρ
  set g₂ := pointSource k hX hρ hXsub e₂ hxρ
  have hg₁ : Integrable g₁ := integrable_pointSource k hX hρ hXsub e₁ hxρ
  have hg₂ : Integrable g₂ := integrable_pointSource k hX hρ hXsub e₂ hxρ
  have hg₁2 : MemLp g₁ 2 := memLp_pointSource k hX hρ hXsub e₁ hxρ
  have hg₂2 : MemLp g₂ 2 := memLp_pointSource k hX hρ hXsub e₂ hxρ
  have hs₁ : ∀ y : R3, ρ < ‖y‖ → g₁ y = 0 := pointSource_eq_zero k hX hρ hXsub e₁ hxρ
  have hs₂ : ∀ y : R3, ρ < ‖y‖ → g₂ y = 0 := pointSource_eq_zero k hX hρ hXsub e₂ hxρ
  have hrep₁ : ∀ θ' : R3, helmholtzVolumeRaw k e₁ (totalField k hX hρ hXsub e₁ θ') x =
      farFieldInt k g₁ (-θ') :=
    helmholtzVolumeRaw_totalField_eq_farFieldInt hk hX hρ hXsub e₁ hu₁ hxρ
  have hrep₂ : ∀ θ' : R3, helmholtzVolumeRaw k e₂ (totalField k hX hρ hXsub e₂ θ') x =
      farFieldInt k g₂ (-θ') :=
    helmholtzVolumeRaw_totalField_eq_farFieldInt hk hX hρ hXsub e₂ hu₂ hxρ
  have hsf₁ : ∀ ω : R3, totalWavefield3D k (-ω) e₁ (totalField k hX hρ hXsub e₁ (-ω)) x =
      ffKernel k ω x + farFieldInt k g₁ ω := by
    intro ω
    rw [totalWavefield3D, hrep₁, neg_neg, planeWaveFun_neg]
  have hsf₂ : ∀ ω : R3, totalWavefield3D k (-ω) e₂ (totalField k hX hρ hXsub e₂ (-ω)) x =
      ffKernel k ω x + farFieldInt k g₂ ω := by
    intro ω
    rw [totalWavefield3D, hrep₂, neg_neg, planeWaveFun_neg]
  obtain ⟨a₁, ha₁d⟩ : ∃ f : R3 → ℂ, f = fun z => g₁ (z + x) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂d⟩ : ∃ f : R3 → ℂ, f = fun z => g₂ (z + x) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁d⟩ : ∃ f : R3 → ℂ, f = fun z => conj (g₁ (x - z)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂d⟩ : ∃ f : R3 → ℂ, f = fun z => conj (g₂ (x - z)) := ⟨_, rfl⟩
  have ha₁ : Integrable a₁ := ha₁d ▸ hg₁.comp_add_right x
  have ha₂ : Integrable a₂ := ha₂d ▸ hg₂.comp_add_right x
  have hb₁ : Integrable b₁ := hb₁d ▸ integrable_conj (hg₁.comp_sub_left x)
  have hb₂ : Integrable b₂ := hb₂d ▸ integrable_conj (hg₂.comp_sub_left x)
  have hc₁ := integrable_autoCorr hg₁
  have hc₂ := integrable_autoCorr hg₂
  have hFF0 : ∀ ω : R3, ‖ω‖ = 1 →
      farFieldInt k ((a₁ - a₂) + (b₁ - b₂) + (autoCorr g₁ - autoCorr g₂)) ω = 0 := by
    intro ω hω
    have h := hdata ω hω
    rw [hsf₁, hsf₂] at h
    have e1 := norm_sq_sub_one_eq k hg₁ x ω
    have e2 := norm_sq_sub_one_eq k hg₂ x ω
    rw [← ha₁d, ← hb₁d] at e1
    rw [← ha₂d, ← hb₂d] at e2
    rw [h] at e1
    rw [farFieldInt_add k ((ha₁.sub ha₂).add (hb₁.sub hb₂)) (hc₁.sub hc₂),
      farFieldInt_add k (ha₁.sub ha₂) (hb₁.sub hb₂), farFieldInt_sub k ha₁ ha₂,
      farFieldInt_sub k hb₁ hb₂, farFieldInt_sub k hc₁ hc₂]
    linear_combination e2 - e1
  have hsep := phaselessSeparation3 k (a₁ - a₂) (b₁ - b₂) (autoCorr g₁ - autoCorr g₂) (-x) x 0
    ρ ρ (2 * ρ) (1 / 2) hk (ha₁.sub ha₂) (hb₁.sub hb₂) (hc₁.sub hc₂)
    (by rw [ha₁d, ha₂d]; exact (hg₁2.comp_measurePreserving
      (measurePreserving_add_right volume x)).sub (hg₂2.comp_measurePreserving
        (measurePreserving_add_right volume x)))
    (by rw [hb₁d, hb₂d]; exact (memLp_conj (hg₁2.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x))).sub (memLp_conj (hg₂2.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x))))
    ((memLp_autoCorr hg₁ hg₁2).sub (memLp_autoCorr hg₂ hg₂2))
    (fun y hy => by
      rw [sub_neg_eq_add] at hy
      simp only [Pi.sub_apply, ha₁d, ha₂d, hs₁ _ hy, hs₂ _ hy, sub_self])
    (fun y hy => by
      rw [norm_sub_rev] at hy
      simp only [Pi.sub_apply, hb₁d, hb₂d, hs₁ _ hy, hs₂ _ hy, map_zero, sub_self])
    (fun y hy => by
      rw [sub_zero] at hy
      simp only [Pi.sub_apply, autoCorr_eq_zero hs₁ hy, autoCorr_eq_zero hs₂ hy, sub_self])
    (by rw [show -x - x = (-2 : ℝ) • x by rw [neg_smul, two_smul, neg_add'], norm_smul]
        norm_num; linarith)
    (by rw [sub_zero, norm_neg]; linarith)
    (by rw [sub_neg_eq_add, sub_neg_eq_add, zero_add, ← two_smul ℝ x, smul_smul]; norm_num)
    hFF0 (-θ) (by rw [norm_neg]; exact hθ)
  rw [farFieldInt_sub k ha₁ ha₂, ha₁d, ha₂d, ← conj_mul_farFieldInt, ← conj_mul_farFieldInt,
    ← mul_sub] at hsep
  have hne : conj (ffKernel k (-θ) x) ≠ 0 := by
    intro h0
    have := norm_ffKernel k (-θ) x
    rw [← Complex.norm_conj, h0, norm_zero] at this
    exact zero_ne_one this
  rw [hrep₁, hrep₂]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsep).resolve_left hne)

/-- Step 4: equal intensities on the sphere give equal far fields. -/
theorem farField_eq_of_intensity {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ) (e₁ e₂ : SupportedL2 X hX)
    (hu₁ : IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub e₁))
    (hu₂ : IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub e₂)) {Rs : ℝ} (hRs : 3 * ρ < Rs)
    (hdata : ∀ x θ : R3, ‖x‖ = Rs → ‖θ‖ = 1 →
      ‖totalWavefield3D k θ e₁ (totalField k hX hρ hXsub e₁ θ) x‖ ^ 2 =
        ‖totalWavefield3D k θ e₂ (totalField k hX hρ hXsub e₂ θ) x‖ ^ 2)
    (θ ω : R3) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    farFieldAmplitude3D k e₁ (totalField k hX hρ hXsub e₁ θ) ω =
      farFieldAmplitude3D k e₂ (totalField k hX hρ hXsub e₂ θ) ω := by
  have hv0 : ∀ x : R3, ‖x‖ = Rs →
      helmholtzVolumeRaw k (etaMul hX e₁ (totalField k hX hρ hXsub e₁ θ) -
        etaMul hX e₂ (totalField k hX hρ hXsub e₂ θ)) (oneX X) x = 0 := by
    intro x hx
    rw [helmholtzVolumeRaw_etaMul_sub k hX hXsub _ _ _ _ (by linarith : ρ < ‖x‖),
      scattered_eq_of_intensity hk hX hρ hXsub e₁ e₂ hu₁ hu₂ hRs hx hθ
        (fun ω hω => hdata x (-ω) hx (by rw [norm_neg]; exact hω)), sub_self]
  have h0 := farFieldAmplitude3D_eq_zero_of_sphere hk hρ hXsub _ (oneX X)
    (by linarith : ρ < Rs) hv0 hω
  rw [farFieldAmplitude3D_etaMul_sub k hX hXsub] at h0
  exact sub_eq_zero.1 h0

/-- **Theorem B.** Phaseless total-field data on one sphere `‖x‖ = R_s > 3ρ`, for every
incident direction, at one `k > 0`, determine a non-resonant contrast. -/
theorem phaselessSphereUniqueness : PhaselessSphereUniqueness := by
  intro k hk X hX ρ hρ hXsub η₁ η₂ hu₁ hu₂ Rs hRs hdata
  exact planeWave_farField_uniqueness hk hX hρ hXsub η₁ η₂ hu₁ hu₂
    (farField_eq_of_intensity hk hX hρ hXsub _ _ hu₁ hu₂ hRs hdata)

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
