/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhaselessSphereFar3D
public import MathlibExt.Analysis.Scattering.PhaselessSeparation3Ball3D
public import MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D

/-!
# Mixed reciprocity: the scattered field at a point, as a far field in the incident direction

For a non-resonant contrast `η` on `X ⊆ closedBall 0 ρ` and a point `x` with `‖x‖ > ρ`, the
scattered field `u^s(x, θ) = helmholtzVolumeRaw k η u^θ x` (`u^θ` main's `totalField`) is, as a
function of the incident direction `θ`, the far field at `-θ` of one fixed source
`pointSource x` supported in `X` (not depending on `θ`):

  `u^s(x, θ) = farFieldInt k (pointSource x) (-θ)`.

The source is `k² 1_X h`, with `h` main's transposed solution (`transposeH`) for the datum
`g = η G_k(x - ·)`; the identity is main's `farField_transposeH_eq`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D
open MathlibExt.Analysis.Scattering.PhaselessSeparation3D

theorem measurable_helmholtzGreen3D (k : ℝ) : Measurable (helmholtzGreen3D k) := by
  unfold helmholtzGreen3D
  fun_prop

theorem memLp_greenColumn (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) {x : R3} (hx : ρ < ‖x‖) :
    MemLp (fun y => helmholtzGreen3D k (x - y)) ⊤ ((volume : Measure R3).restrict X) := by
  refine memLp_top_of_bound
    ((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (4 * Real.pi * (‖x‖ - ρ))⁻¹ ((ae_restrict_iff' hX).2 (Eventually.of_forall fun y hy => ?_))
  have hy' : ‖y‖ ≤ ρ := by simpa using hXsub hy
  have hd : ‖x‖ - ρ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    linarith
  rw [norm_helmholtzGreen3D]
  exact inv_anti₀ (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)

/-- The Green column `y ↦ G_k(x - y)` on `X`, for `x` outside the ball. -/
def greenColumn (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) {x : R3} (hx : ρ < ‖x‖) : LInfR3 X :=
  (memLp_greenColumn k hX hXsub hx).toLp _

theorem greenColumn_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) {x : R3} (hx : ρ < ‖x‖) :
    (greenColumn k hX hXsub hx : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun y => helmholtzGreen3D k (x - y) :=
  (memLp_greenColumn k hX hXsub hx).coeFn_toLp

/-- The datum `g = 1_X η G_k(x - ·) ∈ L²(X)`. -/
def greenDatum (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) {x : R3} (hx : ρ < ‖x‖) :
    SupportedL2 X hX :=
  supportedOf hX _ (memLp_indicator_eta_mul η (greenColumn k hX hXsub hx))
    (indicator_notMem_eq_zero _)

/-- The scattered field at `x` is the pairing of the datum with the total field. -/
theorem helmholtzVolumeRaw_eq_integral_greenDatum (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {ρ : ℝ} (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3}
    (hx : ρ < ‖x‖) :
    helmholtzVolumeRaw k η u x =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, (greenDatum k hX hXsub η hx : L2R 3) y * u y := by
  rw [helmholtzVolumeRaw]
  congr 1
  refine integral_congr_ae ?_
  have h1 := supportedOf_coeFn hX _ (memLp_indicator_eta_mul η (greenColumn k hX hXsub hx))
    (indicator_notMem_eq_zero _)
  filter_upwards [ae_restrict_of_ae h1, greenColumn_coeFn k hX hXsub hx, ae_restrict_mem hX]
    with y hy1 hy2 hyX
  rw [greenDatum, hy1, Set.indicator_of_mem hyX, hy2]
  ring

/-- The point source of mixed reciprocity: `k² 1_X h`, `h = transposeH η g`, `g = η G_k(x - ·)`. -/
def pointSource (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ)
    (hXsub : X ⊆ closedBall (0 : R3) ρ) (η : SupportedL2 X hX) {x : R3} (hx : ρ < ‖x‖) :
    R3 → ℂ :=
  fun y => ((k ^ 2 : ℝ) : ℂ) * transposeSource k hρ hXsub η (greenDatum k hX hXsub η hx) y

/-- **Mixed reciprocity.** `u^s(x, θ) = farFieldInt k (pointSource x) (-θ)`, for every `θ`. -/
theorem helmholtzVolumeRaw_totalField_eq_farFieldInt {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {ρ : ℝ} (hρ : 0 < ρ) (hXsub : X ⊆ closedBall (0 : R3) ρ)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hρ hXsub η))
    {x : R3} (hx : ρ < ‖x‖) (θ : R3) :
    helmholtzVolumeRaw k η (totalField k hX hρ hXsub η θ) x =
      farFieldInt k (pointSource k hX hρ hXsub η hx) (-θ) := by
  set g := greenDatum k hX hXsub η hx
  have hff := farField_transposeH_eq hρ hXsub η hunit g (-θ)
  rw [neg_neg] at hff
  have hc : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by have := Real.pi_pos; positivity)
  rw [farFieldAmplitude3D] at hff
  have hpair := mul_left_cancel₀ hc hff
  rw [helmholtzVolumeRaw_eq_integral_greenDatum k hX hXsub η _ hx, ← hpair]
  unfold farFieldInt pointSource transposeSource
  rw [← integral_const_mul]
  symm
  have : ∀ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, -θ⟫ : ℂ))) *
      (((k ^ 2 : ℝ) : ℂ) * X.indicator (fun y => ((transposeH k hρ hXsub η g : SupportedL2 X hX) :
        L2R 3) y * oneX X y) y) =
      X.indicator (fun y => ((k ^ 2 : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (k : ℂ) *
        (⟪y, -θ⟫ : ℂ))) * (((transposeH k hρ hXsub η g : SupportedL2 X hX) : L2R 3) y *
          oneX X y))) y := by
    intro y
    by_cases hy : y ∈ X
    · simp only [Set.indicator_of_mem hy]; ring
    · simp only [Set.indicator_of_notMem hy, mul_zero]
  rw [funext this, integral_indicator hX]

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
