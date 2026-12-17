/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
public import MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

/-!
# Physical Born branch on voxel classes with the explicit margin `(2/π)³`

Clause 5 of `physical_diffraction_tomography_3D` (the stable Born branch for physical plane-wave
data of passive media) assumes `VisibleOn Y hY V c` with an unquantified margin `c`.
`VoxelVisibilityMargin` proves `c = (2/π)³` for every voxel class (piecewise-constant contrasts on
any finite set of distinct cells of a cubic mesh of side `h`) as soon as the observed band
contains the Nyquist cube `[-1/(2h), 1/(2h)]³` of the mesh. This file feeds that margin into
clause 5.

## Main results

* **`physical_born_branch_voxelClass`**: for a passive voxel contrast `η` inside `X`, with the
  explicit smallness threshold `k² √(R/2π) ‖η‖ < (ρ/4) sharpDataRadius (√|ι| (π/2)³)`, the
  multi-view data are the masked spectra of the physical induced sources `η u^{θ_j}`, the
  preconditioned inverse Born series of the data sums to `η`, and noisy data give the `O(δ)`
  rate. No `VisibleOn` hypothesis is left: only the Nyquist-cube condition on the aperture.
* `physical_born_branch_voxelClass_of_ewald`: the same when one view observes its whole Ewald
  ball `closedBall 0 (k/π)` and the mesh satisfies `√3/(2h) ≤ k/π` (cells of at least `√3/4`
  wavelengths).

## Scope

The threshold constant is explicit; the noisy-rate constant `C_opt` and the noise level `δ₀` stay
existential, as in clause 5. The margin `(2/π)³` is a lower Riesz bound for shift-invariant spaces
(standard); its sharpness is not proved.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D

open MeasureTheory Filter Topology Metric Set

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

variable {X : Set R3} {ι : Type} [Fintype ι] {κ : Type*} [Fintype κ]

/-- **PHYSICAL STABLE BORN BRANCH ON A VOXEL CLASS, EXPLICIT MARGIN `(2/π)³`.** Physical
plane-wave probing at one `k > 0`; `η` a passive piecewise-constant contrast on finitely many
distinct cells of side `h` inside `X`; an aperture whose observed band contains the Nyquist cube
of the mesh. Below the explicit threshold the multi-view data are the physical ones, the inverse
Born series recovers `η` exactly, and noisy data give the `O(δ)` rate. -/
theorem physical_born_branch_voxelClass {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (θ : ι → R3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ i, voxel h (n i) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (η : SupportedL2 X hX) (hp : IsPassiveL2 η) (hmem : (η : L2R 3) ∈ voxelClass hh n)
    (hsmall : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3)) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
        multiAngleMeasBilin (fun _ => k) θ hX Y hY η
          (fun j => totalField k hX hR hXsub η (θ j)) ∧
      (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox)).invBornSum
          (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
            (visibleOn_voxelClass hh hn Y hY hQ))
          ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
        ⟨_, hmem⟩ ∧
      ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
          ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η‖ ≤
            δ →
          ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
                (voxelClass_le_supportedL2 hh n hX hvox))
              (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
                (visibleOn_voxelClass hh hn Y hY hQ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ := by
  have hsmall' : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ 3)⁻¹) := by
    rwa [inv_two_div_pi_pow]
  exact (physical_diffraction_tomography_3D hk hX hR hXsub
    (show 2 * R < 2 * R + 1 by linarith)).2.2.2.2 θ Y hY (voxelClass_le_supportedL2 hh n hX hvox)
    (by positivity)
    (visibleOn_voxelClass hh hn Y hY hQ) hρ0 hρ1 η hp hmem hsmall'

/-- **Ewald-aperture form:** one view observes its whole Ewald ball `closedBall 0 (k/π)` and the
mesh is no finer than `√3 π/(2k)`; then clause 5 holds on the voxel class with margin `(2/π)³`
and the same explicit threshold. -/
theorem physical_born_branch_voxelClass_of_ewald {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (θ : ι → R3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ i, voxel h (n i) ⊆ X) {j₀ : ι}
    (hball : closedBall (0 : R3) (k / Real.pi) ⊆ (Y j₀)ᶜ)
    (hmesh : Real.sqrt 3 / (2 * h) ≤ k / Real.pi) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (η : SupportedL2 X hX) (hp : IsPassiveL2 η) (hmem : (η : L2R 3) ∈ voxelClass hh n)
    (hsmall : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3)) :
    (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox)).invBornSum
          (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
            (visibleOn_voxelClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball))
          ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
        ⟨_, hmem⟩ := by
  have hsmall' : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ 3)⁻¹) := by
    rwa [inv_two_div_pi_pow]
  exact ((physical_diffraction_tomography_3D hk hX hR hXsub
    (show 2 * R < 2 * R + 1 by linarith)).2.2.2.2 θ Y hY (voxelClass_le_supportedL2 hh n hX hvox)
    (by positivity)
    (visibleOn_voxelClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball) hρ0 hρ1
    η hp hmem hsmall').2.1

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D
