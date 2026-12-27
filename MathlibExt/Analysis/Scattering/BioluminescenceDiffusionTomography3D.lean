/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Bioluminescence and Fluorescence Diffusion Tomography in `ℝ³`

Track W, rung W3. Steady-state diffuse light in a homogeneous medium of diffusion coefficient
`D > 0` and absorption `μ > 0` obeys the screened diffusion equation `(-D Δ + μ) Φ = S` on `ℝ³`.

## Main results

1. **Kernel (`Section 1`).** The whole-space Green's function is the scaled Yukawa kernel
   `G_{D,μ}(z) = e^{-α ‖z‖} / (4 π D ‖z‖)`, `α = √(μ / D)` (`diffusionGreen3D`), built on
   `HelmholtzPDERadiation.yukawaGreen3D`:
   - `fourier_diffusionGreen3D`: `G ∈ L¹(ℝ³)` and `𝓕 G ξ = (4 π² D ‖ξ‖² + μ)⁻¹`;
   - `integral_diffusionGreen3D_mul_diffusionOp`: the fundamental solution identity
     `∫ G(x - y) ((-D Δ + μ) φ)(y) dy = φ(x)` for every Schwartz `φ` and every `x ∈ ℝ³`.
2. **Bioluminescence non-uniqueness (`Section 2`).** For `S = (-D Δ + μ) ψ` with `ψ` Schwartz,
   the photon density is `Φ_S = ψ` (`diffusionPotential_diffusionOp`), so every nonzero `ψ`
   supported in `closedBall 0 R` yields a nonzero **non-radiating source**: its field vanishes
   identically outside the ball (`exists_nonradiating_source`). Hence exterior data never
   determine a bioluminescent source (`bioluminescence_exterior_nonuniqueness`). Measuring at any
   finite set of wavelengths does not help: `(∏ᵢ (-Dᵢ Δ + μᵢ)) χ` is nonzero and non-radiating at
   every wavelength simultaneously (`multiWavelength_nonradiating`).
3. **What the data do determine (`Section 3`).** A nonnegative nonzero source radiates at every
   point (`re_diffusionPotential_pos`); hence a source of known shape is recovered from one
   measurement, stably (`knownShape_amplitude_recovery`). A point source is located in depth and
   strength from one detector at two wavelengths with distinct `α`
   (`twoWavelength_pointSource_recovery`), while one wavelength cannot separate depth from strength
   (`oneWavelength_pointSource_nonuniqueness`).
4. **Fluorescence (`Section 4`).** With known excitation `Φ_ex`, the emission source is `η Φ_ex`
   and the excitation–emission data factor through the adjoint (reciprocal) pair of Green's
   functions (`fluorescenceData_eq_potential`, `fluorescenceData_reciprocity`). A fluorophore of
   known shape is recovered from one source–detector pair (`fluorescence_knownShape_recovery`),
   whereas one excitation with exterior detectors never determines `η`
   (`fluorescence_singleExcitation_nonuniqueness`).

The capstone `bioluminescence_diffusion_tomography_3D` collects these statements.

## Scope

Homogeneous whole-space medium, Schwartz sources for the bioluminescence statements (continuous
compactly supported fluorophores in Section 4). Bounded domains with Robin boundary conditions,
heterogeneous `(D, μ)`, uniqueness of `η` from multiple excitations, and stability of the source
problem in Sobolev norms are not treated here. Diffuse optical tomography of `(D, μ)` itself is
Track P3; the static Yukawa problem is Track Q4.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped SchwartzMap ContDiff

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-! ### Section 1: the screened-diffusion Green's function -/

section Kernel

/-- Screening constant `α = √(μ / D)` of `-D Δ + μ`. -/
def screening (D μ : ℝ) : ℝ := Real.sqrt (μ / D)

theorem screening_pos {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) : 0 < screening D μ :=
  Real.sqrt_pos.2 (div_pos hμ hD)

theorem screening_sq {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) : screening D μ ^ 2 = μ / D :=
  Real.sq_sqrt (div_pos hμ hD).le

/-- Whole-space Green's function of `-D Δ + μ` on `ℝ³`: `D⁻¹` times the Yukawa kernel. -/
def diffusionGreen3D (D μ : ℝ) (z : R3) : ℂ :=
  (D : ℂ)⁻¹ * yukawaGreen3D (screening D μ) z

/-- Closed form `G_{D,μ}(z) = e^{-α ‖z‖} / (4 π D ‖z‖)`. -/
theorem diffusionGreen3D_eq (D μ : ℝ) (z : R3) :
    diffusionGreen3D D μ z =
      ((Real.exp (-screening D μ * ‖z‖) / (4 * Real.pi * D * ‖z‖) : ℝ) : ℂ) := by
  unfold diffusionGreen3D yukawaGreen3D
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  ring

theorem diffusionGreen3D_neg (D μ : ℝ) (z : R3) :
    diffusionGreen3D D μ (-z) = diffusionGreen3D D μ z := by
  simp only [diffusionGreen3D_eq, norm_neg]

theorem diffusionGreen3D_pos {D μ : ℝ} (hD : 0 < D) {z : R3} (hz : z ≠ 0) :
    0 < Real.exp (-screening D μ * ‖z‖) / (4 * Real.pi * D * ‖z‖) := by
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  positivity

theorem norm_diffusionGreen3D_le {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (z : R3) :
    ‖diffusionGreen3D D μ z‖ ≤ D⁻¹ * (4 * Real.pi * ‖z‖)⁻¹ := by
  rw [diffusionGreen3D_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv, show 4 * Real.pi * D * ‖z‖ = D * (4 * Real.pi * ‖z‖) by ring, mul_inv]
  have hexp : Real.exp (-screening D μ * ‖z‖) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := screening_pos hD hμ
    nlinarith [norm_nonneg z]
  calc Real.exp (-screening D μ * ‖z‖) * (D⁻¹ * (4 * Real.pi * ‖z‖)⁻¹)
      ≤ 1 * (D⁻¹ * (4 * Real.pi * ‖z‖)⁻¹) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = D⁻¹ * (4 * Real.pi * ‖z‖)⁻¹ := one_mul _

theorem measurable_diffusionGreen3D (D μ : ℝ) : Measurable (diffusionGreen3D D μ) := by
  have : diffusionGreen3D D μ =
      fun z => ((Real.exp (-screening D μ * ‖z‖) / (4 * Real.pi * D * ‖z‖) : ℝ) : ℂ) :=
    funext (diffusionGreen3D_eq D μ)
  rw [this]
  fun_prop

/-- **Kernel.** `G_{D,μ} ∈ L¹(ℝ³)` and `𝓕 G_{D,μ} ξ = (4 π² D ‖ξ‖² + μ)⁻¹`. -/
theorem fourier_diffusionGreen3D {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (ξ : R3) :
    Integrable (diffusionGreen3D D μ) (volume : Measure R3) ∧
      𝓕 (diffusionGreen3D D μ) ξ = (((4 * Real.pi ^ 2 * D * ‖ξ‖ ^ 2 + μ : ℝ) : ℂ))⁻¹ := by
  obtain ⟨hint, hF⟩ := fourier_yukawaGreen3D (screening_pos hD hμ) ξ
  have hfun : diffusionGreen3D D μ = (D : ℂ)⁻¹ • yukawaGreen3D (screening D μ) := by
    ext z; simp [diffusionGreen3D, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hint.smul _
  · have hsm : 𝓕 ((D : ℂ)⁻¹ • yukawaGreen3D (screening D μ)) ξ =
        (D : ℂ)⁻¹ • 𝓕 (yukawaGreen3D (screening D μ)) ξ :=
      congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ _ _) ξ
    rw [hfun, hsm, smul_eq_mul, hF, screening_sq hD hμ]
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h1 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ / D : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ / D).ne'
    have h2 : ((4 * Real.pi ^ 2 * D * ‖ξ‖ ^ 2 + μ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * D * ‖ξ‖ ^ 2 + μ).ne'
    rw [← mul_inv]
    congr 1
    push_cast
    field_simp

/-- The screened-diffusion operator `-D Δ + μ` on Schwartz space. -/
def diffusionOp (D μ : ℝ) : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) :=
  (μ : ℂ) • ContinuousLinearMap.id ℂ 𝓢(R3, ℂ) - (D : ℂ) • LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ)

theorem diffusionOp_apply (D μ : ℝ) (φ : 𝓢(R3, ℂ)) (y : R3) :
    diffusionOp D μ φ y = (μ : ℂ) * φ y - (D : ℂ) * Δ (φ : R3 → ℂ) y := by
  simp [diffusionOp, SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacian_apply]

theorem laplacian_comp_add_right (φ : 𝓢(R3, ℂ)) (a z : R3) :
    Δ (fun y => φ (y + a)) z = Δ (φ : R3 → ℂ) (z + a) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ R3),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ R3)]
  simp only [iteratedFDeriv_comp_add_right]

/-- Fundamental-solution identity at the origin: `∫ G (-D Δ φ + μ φ) = φ 0`. -/
theorem integral_diffusionGreen3D_mul_diffusionOp_zero {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, diffusionGreen3D D μ z * diffusionOp D μ φ z = φ 0 := by
  have h := dampedGreenPairing_ofReal_pos φ (screening_pos hD hμ)
  have hG_eq : dampedGreen3D (screening D μ : ℂ) = yukawaGreen3D (screening D μ) := by
    ext z
    unfold dampedGreen3D yukawaGreen3D
    rw [Complex.ofReal_div, Complex.ofReal_exp]
    push_cast
    ring_nf
  unfold dampedGreenPairing at h
  rw [hG_eq] at h
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hα : ((screening D μ : ℝ) : ℂ) ^ 2 = (μ : ℂ) / D := by
    rw [← Complex.ofReal_pow, screening_sq hD hμ]; push_cast; rfl
  have hpt : ∀ z : R3, diffusionGreen3D D μ z * diffusionOp D μ φ z =
      -(yukawaGreen3D (screening D μ) z *
        (Δ φ z - ((screening D μ : ℝ) : ℂ) ^ 2 * φ z)) := fun z => by
    rw [diffusionOp_apply, hα, diffusionGreen3D, SchwartzMap.laplacian_apply]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_neg, h, neg_neg]

/-- **Fundamental solution.** For every Schwartz `φ` and every `x ∈ ℝ³`,
`∫ G_{D,μ}(x - y) ((-D Δ + μ) φ)(y) dy = φ x`. -/
theorem integral_diffusionGreen3D_mul_diffusionOp {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (φ : 𝓢(R3, ℂ)) (x : R3) :
    ∫ y : R3, diffusionGreen3D D μ (x - y) * diffusionOp D μ φ y = φ x := by
  let φx : 𝓢(R3, ℂ) := SchwartzMap.compSubConstCLM ℂ (-x) φ
  have hφx : ∀ z, φx z = φ (z + x) := fun z => by simp [φx, sub_neg_eq_add]
  have hφx_fun : (φx : R3 → ℂ) = fun z => φ (z + x) := funext hφx
  have h0 := integral_diffusionGreen3D_mul_diffusionOp_zero hD hμ φx
  rw [hφx, zero_add] at h0
  rw [← h0]
  have hshift := integral_add_right_eq_self
    (fun y : R3 => diffusionGreen3D D μ (x - y) * diffusionOp D μ φ y) x
    (μ := (volume : Measure R3))
  rw [← hshift]
  congr 1
  ext z
  rw [diffusionOp_apply, diffusionOp_apply, hφx_fun, laplacian_comp_add_right,
    show x - (z + x) = -z by abel, diffusionGreen3D_neg]

end Kernel

/-! ### Section 2: bioluminescence forward map and non-radiating sources -/

section Bioluminescence

/-- Photon density of a bioluminescent source `S`: `Φ_S(x) = ∫ G_{D,μ}(x - y) S(y) dy`. -/
def diffusionPotential (D μ : ℝ) (S : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y : R3, diffusionGreen3D D μ (x - y) * S y

theorem integrable_diffusionGreen3D_mul_schwartz {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (f : 𝓢(R3, ℂ)) (x : R3) :
    Integrable (fun y : R3 => diffusionGreen3D D μ (x - y) * f y) (volume : Measure R3) := by
  let fx : 𝓢(R3, ℂ) := SchwartzMap.compSubConstCLM ℂ (-x) f
  have hg := (integrable_inv_norm_mul_schwartz fx).comp_sub_right x
  refine (hg.const_mul D⁻¹).mono' ?_ ?_
  · exact (((measurable_diffusionGreen3D D μ).comp (measurable_const.sub measurable_id)).mul
      f.continuous.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    simp only [fx, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, sub_add_cancel]
    rw [norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := norm_diffusionGreen3D_le hD hμ (x - y)
    rwa [norm_sub_rev x y] at this

theorem diffusionPotential_add {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (S T : 𝓢(R3, ℂ))
    (x : R3) :
    diffusionPotential D μ (S + T : 𝓢(R3, ℂ)) x =
      diffusionPotential D μ S x + diffusionPotential D μ T x := by
  unfold diffusionPotential
  rw [← integral_add (integrable_diffusionGreen3D_mul_schwartz hD hμ S x)
    (integrable_diffusionGreen3D_mul_schwartz hD hμ T x)]
  congr 1
  ext y
  simp [mul_add]

theorem diffusionPotential_smul (D μ : ℝ) (q : ℂ) (S : R3 → ℂ) (x : R3) :
    diffusionPotential D μ (fun y => q * S y) x = q * diffusionPotential D μ S x := by
  unfold diffusionPotential
  rw [← integral_const_mul]
  congr 1
  ext y
  ring

/-- **The field of `(-D Δ + μ) ψ` is `ψ` itself**, for every Schwartz `ψ`. -/
theorem diffusionPotential_diffusionOp {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (ψ : 𝓢(R3, ℂ)) :
    diffusionPotential D μ (diffusionOp D μ ψ) = (ψ : R3 → ℂ) :=
  funext (integral_diffusionGreen3D_mul_diffusionOp hD hμ ψ)

theorem diffusionOp_injective {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) :
    Function.Injective (diffusionOp D μ) := by
  intro ψ₁ ψ₂ h
  ext x
  rw [← congrFun (diffusionPotential_diffusionOp hD hμ ψ₁) x,
    ← congrFun (diffusionPotential_diffusionOp hD hμ ψ₂) x, h]

theorem laplacian_eventuallyEq_zero {f : R3 → ℂ} {y : R3} (h : f =ᶠ[𝓝 y] 0) :
    Δ f =ᶠ[𝓝 y] 0 := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  rw [(laplacian_congr_nhds hz).self_of_nhds]
  change Δ (fun _ : R3 => (0 : ℂ)) z = 0
  rw [laplacian_const]
  rfl

theorem diffusionOp_eventuallyEq_zero (D μ : ℝ) {ψ : 𝓢(R3, ℂ)} {y : R3}
    (h : (ψ : R3 → ℂ) =ᶠ[𝓝 y] 0) : (diffusionOp D μ ψ : R3 → ℂ) =ᶠ[𝓝 y] 0 := by
  filter_upwards [h, laplacian_eventuallyEq_zero h] with z h1 h2
  rw [diffusionOp_apply]
  simp only [Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem tsupport_subset_of_eventuallyEq_zero {f g : R3 → ℂ}
    (h : ∀ y, y ∉ tsupport g → f =ᶠ[𝓝 y] 0) : tsupport f ⊆ tsupport g := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport g)
  by_contra hyg
  exact hy (h y hyg).self_of_nhds

theorem tsupport_diffusionOp_subset (D μ : ℝ) (ψ : 𝓢(R3, ℂ)) :
    tsupport (diffusionOp D μ ψ : R3 → ℂ) ⊆ tsupport (ψ : R3 → ℂ) :=
  tsupport_subset_of_eventuallyEq_zero fun _ hy =>
    diffusionOp_eventuallyEq_zero D μ (notMem_tsupport_iff_eventuallyEq.mp hy)

/-- A nonzero, real, nonnegative Schwartz bump supported in `closedBall 0 R`. -/
theorem exists_schwartz_bump {R : ℝ} (hR : 0 < R) :
    ∃ ψ : 𝓢(R3, ℂ), ψ ≠ 0 ∧ (∀ y : R3, ∃ s : ℝ, 0 ≤ s ∧ ψ y = s) ∧
      tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 R := by
  let b : ContDiffBump (0 : R3) := ⟨R / 2, R, by positivity, by linarith⟩
  have hc : HasCompactSupport (fun y : R3 => ((b y : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun y : R3 => ((b y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hs, ?_, fun y => ⟨b y, b.nonneg, rfl⟩, ?_⟩
  · intro h
    have h0 := congrArg (fun f : 𝓢(R3, ℂ) => f 0) h
    have hb : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    simp [hb] at h0
  · refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]

/-- **Non-radiating sources.** For every `R > 0` there is a nonzero Schwartz source supported in
`closedBall 0 R` whose photon density vanishes identically outside the ball. -/
theorem exists_nonradiating_source {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) {R : ℝ} (hR : 0 < R) :
    ∃ S : 𝓢(R3, ℂ), S ≠ 0 ∧ tsupport (S : R3 → ℂ) ⊆ closedBall 0 R ∧
      ∀ x : R3, R < ‖x‖ → diffusionPotential D μ S x = 0 := by
  obtain ⟨ψ, hψ0, -, hψs⟩ := exists_schwartz_bump hR
  refine ⟨diffusionOp D μ ψ, ?_, (tsupport_diffusionOp_subset D μ ψ).trans hψs, ?_⟩
  · intro h
    apply hψ0
    apply diffusionOp_injective hD hμ
    rw [h, map_zero]
  · intro x hx
    rw [diffusionPotential_diffusionOp hD hμ]
    refine image_eq_zero_of_notMem_tsupport (fun h => ?_)
    have := hψs h
    rw [mem_closedBall, dist_zero_right] at this
    linarith

/-- **Bioluminescence non-uniqueness.** Exterior data never determine the source: every Schwartz
source `S` has a different Schwartz source `S'`, differing from it only inside `closedBall 0 R`,
with the same photon density at every point outside the ball. -/
theorem bioluminescence_exterior_nonuniqueness {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) {R : ℝ}
    (hR : 0 < R) (S : 𝓢(R3, ℂ)) :
    ∃ S' : 𝓢(R3, ℂ), S' ≠ S ∧ tsupport ((S' - S : 𝓢(R3, ℂ)) : R3 → ℂ) ⊆ closedBall 0 R ∧
      ∀ x : R3, R < ‖x‖ → diffusionPotential D μ S' x = diffusionPotential D μ S x := by
  obtain ⟨N, hN0, hNs, hNx⟩ := exists_nonradiating_source hD hμ hR
  refine ⟨S + N, ?_, ?_, ?_⟩
  · intro h
    apply hN0
    simpa using congrArg (· - S) h
  · simpa using hNs
  · intro x hx
    rw [diffusionPotential_add hD hμ, hNx x hx, add_zero]

/-- `-D Δ + μ` as a polynomial in the Laplacian. -/
def diffusionPoly (D μ : ℝ) : Polynomial ℂ :=
  Polynomial.C (μ : ℂ) - Polynomial.C (D : ℂ) * Polynomial.X

theorem aeval_diffusionPoly (D μ : ℝ) :
    Polynomial.aeval (LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ)) (diffusionPoly D μ) =
      diffusionOp D μ := by
  ext φ y
  simp [diffusionPoly, diffusionOp, Algebra.algebraMap_eq_smul_one]

theorem laplacianCLM_pow_eventuallyEq_zero (n : ℕ) {y : R3} :
    ∀ ψ : 𝓢(R3, ℂ), (ψ : R3 → ℂ) =ᶠ[𝓝 y] 0 →
      (((LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ)) ^ n) ψ : R3 → ℂ) =ᶠ[𝓝 y] 0 := by
  induction n with
  | zero => intro ψ h; simpa using h
  | succ n ih =>
    intro ψ h
    rw [pow_succ, mul_apply_eq_comp]
    refine ih _ ?_
    have hfun : ((LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ) ψ : 𝓢(R3, ℂ)) : R3 → ℂ) =
        Δ (ψ : R3 → ℂ) := by
      ext z
      rw [SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacian_apply]
    rw [hfun]
    exact laplacian_eventuallyEq_zero h

/-- Every constant-coefficient polynomial in `Δ` is a local operator. -/
theorem aeval_laplacianCLM_eventuallyEq_zero (p : Polynomial ℂ) {y : R3} (ψ : 𝓢(R3, ℂ))
    (h : (ψ : R3 → ℂ) =ᶠ[𝓝 y] 0) :
    ((Polynomial.aeval (LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ)) p ψ : 𝓢(R3, ℂ)) : R3 → ℂ)
      =ᶠ[𝓝 y] 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_apply]
    filter_upwards [hp, hq] with z h1 h2
    simp only [Pi.zero_apply] at h1 h2 ⊢
    rw [add_apply, h1, h2, add_zero]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
    filter_upwards [laplacianCLM_pow_eventuallyEq_zero n ψ h] with z hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [smul_apply, hz, smul_zero]

theorem aeval_prod_diffusionPoly_injective {ι : Type*} (D μ : ι → ℝ) (hD : ∀ i, 0 < D i)
    (hμ : ∀ i, 0 < μ i) (s : Finset ι) :
    Function.Injective (Polynomial.aeval (LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ))
      (∏ i ∈ s, diffusionPoly (D i) (μ i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    exact fun a b h => h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, aeval_diffusionPoly]
    intro u v h
    exact ih (diffusionOp_injective (hD a) (hμ a) h)

/-- **Multi-wavelength measurements do not restore uniqueness.** For any finite family of
wavelengths `(Dᵢ, μᵢ)`, the source `(∏ᵢ (-Dᵢ Δ + μᵢ)) χ` built from a bump `χ` is nonzero,
supported in `closedBall 0 R`, and non-radiating at every wavelength simultaneously. -/
theorem multiWavelength_nonradiating {ι : Type*} [Finite ι] (D μ : ι → ℝ)
    (hD : ∀ i, 0 < D i) (hμ : ∀ i, 0 < μ i) {R : ℝ} (hR : 0 < R) :
    ∃ S : 𝓢(R3, ℂ), S ≠ 0 ∧ tsupport (S : R3 → ℂ) ⊆ closedBall 0 R ∧
      ∀ i : ι, ∀ x : R3, R < ‖x‖ → diffusionPotential (D i) (μ i) S x = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨χ, hχ0, -, hχs⟩ := exists_schwartz_bump hR
  let P : Polynomial ℂ := ∏ i, diffusionPoly (D i) (μ i)
  have hinj := aeval_prod_diffusionPoly_injective D μ hD hμ Finset.univ
  refine ⟨Polynomial.aeval (LineDeriv.laplacianCLM ℂ R3 𝓢(R3, ℂ)) P χ, ?_, ?_, ?_⟩
  · intro h
    apply hχ0
    apply hinj
    rw [map_zero]
    exact h
  · refine (tsupport_subset_of_eventuallyEq_zero fun y hy => ?_).trans hχs
    exact aeval_laplacianCLM_eventuallyEq_zero P χ (notMem_tsupport_iff_eventuallyEq.mp hy)
  · intro i x hx
    have hxχ : x ∉ tsupport (χ : R3 → ℂ) := fun h => by
      have := hχs h
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    have hfac : P = diffusionPoly (D i) (μ i) *
        ∏ j ∈ Finset.univ.erase i, diffusionPoly (D j) (μ j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hfac, map_mul, mul_apply_eq_comp, aeval_diffusionPoly,
      diffusionPotential_diffusionOp (hD i) (hμ i)]
    exact (aeval_laplacianCLM_eventuallyEq_zero _ χ
      (notMem_tsupport_iff_eventuallyEq.mp hxχ)).self_of_nhds

end Bioluminescence

/-! ### Section 3: what the data do determine -/

section Recovery

/-- The kernel as a real function, `G_{D,μ} = ((diffusionGreenReal D μ ·) : ℂ)`. -/
def diffusionGreenReal (D μ : ℝ) (z : R3) : ℝ :=
  Real.exp (-screening D μ * ‖z‖) / (4 * Real.pi * D * ‖z‖)

theorem diffusionGreen3D_eq_real (D μ : ℝ) (z : R3) :
    diffusionGreen3D D μ z = (diffusionGreenReal D μ z : ℂ) :=
  diffusionGreen3D_eq D μ z

theorem diffusionGreenReal_nonneg {D : ℝ} (hD : 0 < D) (μ : ℝ) (z : R3) :
    0 ≤ diffusionGreenReal D μ z := by
  unfold diffusionGreenReal
  positivity

/-- A nonnegative integrable function that is nonzero on an open nonempty set, off a finite set,
has positive integral. -/
theorem integral_pos_of_isOpen {f : R3 → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfi : Integrable f (volume : Measure R3)) {U : Set R3} (hU : IsOpen U) (hne : U.Nonempty)
    {F : Set R3} (hF : F.Finite) (hpos : ∀ y ∈ U, y ∉ F → f y ≠ 0) : 0 < ∫ y, f y := by
  rw [integral_pos_iff_support_of_nonneg (fun y => hf0 y) hfi]
  have h1 : volume (U \ F) = volume U := measure_sdiff_null (hF.measure_zero _)
  have h2 : 0 < volume (U \ F) := by rw [h1]; exact hU.measure_pos volume hne
  exact lt_of_lt_of_le h2 (measure_mono fun y hy => hpos y hy.1 hy.2)

/-- **Nonnegative sources radiate everywhere.** A real, nonnegative, nonzero Schwartz source has
a strictly positive photon density at every point of `ℝ³`. -/
theorem diffusionPotential_pos {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (S : 𝓢(R3, ℂ))
    (s : R3 → ℝ) (hs : ∀ y, S y = s y) (hs0 : ∀ y, 0 ≤ s y) {y₀ : R3} (hy₀ : S y₀ ≠ 0)
    (x : R3) : ∃ r : ℝ, 0 < r ∧ diffusionPotential D μ S x = r := by
  let g : R3 → ℝ := fun y => diffusionGreenReal D μ (x - y) * s y
  have hcg : ∀ y, diffusionGreen3D D μ (x - y) * S y = (g y : ℂ) := fun y => by
    simp [g, diffusionGreen3D_eq_real, hs]
  have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (diffusionGreenReal_nonneg hD μ _) (hs0 y)
  have hgi : Integrable g (volume : Measure R3) := by
    refine (integrable_diffusionGreen3D_mul_schwartz hD hμ S x).norm.congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [hcg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hg0 y)
  refine ⟨∫ y, g y, ?_, ?_⟩
  · refine integral_pos_of_isOpen hg0 hgi (isOpen_ne_fun S.continuous continuous_const)
      ⟨y₀, hy₀⟩ (Set.finite_singleton x) ?_
    intro y hy hyx
    have hne : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
    have hsy : s y ≠ 0 := fun h => hy (by rw [hs, h, Complex.ofReal_zero])
    exact mul_ne_zero (diffusionGreen3D_pos hD hne).ne' hsy
  · unfold diffusionPotential
    simp_rw [hcg]
    exact integral_complex_ofReal

/-- **Known-shape recovery.** If the source is `q · S₀` with a known real, nonnegative, nonzero
shape `S₀`, one measurement at any point `x` recovers `q`, with error `δ / |Φ_{S₀}(x)|`. -/
theorem knownShape_amplitude_recovery {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (S₀ : 𝓢(R3, ℂ))
    (s₀ : R3 → ℝ) (hs : ∀ y, S₀ y = s₀ y) (hs0 : ∀ y, 0 ≤ s₀ y) {y₀ : R3} (hy₀ : S₀ y₀ ≠ 0)
    (x : R3) :
    diffusionPotential D μ S₀ x ≠ 0 ∧
      (∀ q : ℂ, diffusionPotential D μ (fun y => q * S₀ y) x / diffusionPotential D μ S₀ x = q) ∧
      ∀ (q d : ℂ) (δ : ℝ), ‖d - diffusionPotential D μ (fun y => q * S₀ y) x‖ ≤ δ →
        ‖d / diffusionPotential D μ S₀ x - q‖ ≤ δ / ‖diffusionPotential D μ S₀ x‖ := by
  obtain ⟨r, hr, hΦ⟩ := diffusionPotential_pos hD hμ S₀ s₀ hs hs0 hy₀ x
  have hne : diffusionPotential D μ S₀ x ≠ 0 := by
    rw [hΦ]
    exact_mod_cast hr.ne'
  refine ⟨hne, fun q => ?_, fun q d δ hd => ?_⟩
  · rw [diffusionPotential_smul, mul_div_assoc, div_self hne, mul_one]
  · rw [diffusionPotential_smul] at hd
    have hid : d / diffusionPotential D μ S₀ x - q =
        (d - q * diffusionPotential D μ S₀ x) / diffusionPotential D μ S₀ x := by
      field_simp
    rw [hid, norm_div]
    exact div_le_div_of_nonneg_right hd (norm_nonneg _)

/-- Signal at distance `r` from a point source of strength `q`: `q e^{-α r} / (4 π D r)`. -/
def pointSourceSignal (D μ q r : ℝ) : ℝ :=
  q * (Real.exp (-screening D μ * r) / (4 * Real.pi * D * r))

/-- The point-source signal is the Green's function: `q G_{D,μ}(x - y₀)`. -/
theorem pointSourceSignal_eq_green (D μ q : ℝ) (x y₀ : R3) :
    ((pointSourceSignal D μ q ‖x - y₀‖ : ℝ) : ℂ) = q * diffusionGreen3D D μ (x - y₀) := by
  rw [diffusionGreen3D_eq, pointSourceSignal]
  push_cast
  ring

/-- **Two wavelengths locate a point source.** With distinct screening constants
`α₁ ≠ α₂`, one detector at two wavelengths gives the distance `r` and strength `q` in closed form:
`r = log (s₂ D₂ / (s₁ D₁)) / (α₁ - α₂)` and `q = 4 π D₁ r e^{α₁ r} s₁`. -/
theorem twoWavelength_pointSource_recovery {D₁ μ₁ D₂ μ₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hα : screening D₁ μ₁ ≠ screening D₂ μ₂) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    r = Real.log (pointSourceSignal D₂ μ₂ q r * D₂ / (pointSourceSignal D₁ μ₁ q r * D₁)) /
        (screening D₁ μ₁ - screening D₂ μ₂) ∧
      q = 4 * Real.pi * D₁ * r * Real.exp (screening D₁ μ₁ * r) *
        pointSourceSignal D₁ μ₁ q r := by
  have hpi := Real.pi_pos
  have key : pointSourceSignal D₂ μ₂ q r * D₂ / (pointSourceSignal D₁ μ₁ q r * D₁) =
      Real.exp ((screening D₁ μ₁ - screening D₂ μ₂) * r) := by
    unfold pointSourceSignal
    rw [show (screening D₁ μ₁ - screening D₂ μ₂) * r =
      -screening D₂ μ₂ * r - -screening D₁ μ₁ * r by ring, Real.exp_sub]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [key, Real.log_exp]
    field_simp [sub_ne_zero.2 hα]
  · have hexp : Real.exp (screening D₁ μ₁ * r) * Real.exp (-screening D₁ μ₁ * r) = 1 := by
      rw [← Real.exp_add]
      simp
    calc q = q * (Real.exp (screening D₁ μ₁ * r) * Real.exp (-screening D₁ μ₁ * r)) := by
          rw [hexp, mul_one]
      _ = _ := by
          unfold pointSourceSignal
          field_simp

/-- Uniqueness of `(q, r)` from one detector at two wavelengths. -/
theorem twoWavelength_pointSource_unique {D₁ μ₁ D₂ μ₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hα : screening D₁ μ₁ ≠ screening D₂ μ₂) {q r q' r' : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hq' : 0 < q') (hr' : 0 < r')
    (h₁ : pointSourceSignal D₁ μ₁ q' r' = pointSourceSignal D₁ μ₁ q r)
    (h₂ : pointSourceSignal D₂ μ₂ q' r' = pointSourceSignal D₂ μ₂ q r) : q' = q ∧ r' = r := by
  obtain ⟨hr1, hq1⟩ := twoWavelength_pointSource_recovery hD₁ hD₂ hα hq hr
  obtain ⟨hr2, hq2⟩ := twoWavelength_pointSource_recovery hD₁ hD₂ hα hq' hr'
  have hrr : r' = r := by rw [hr2, h₁, h₂, ← hr1]
  refine ⟨?_, hrr⟩
  rw [hq2, h₁, hrr, ← hq1]

/-- **One wavelength cannot separate depth from strength**: every distance `r' > 0` is consistent
with the measured signal for a suitable strength `q' > 0`. -/
theorem oneWavelength_pointSource_nonuniqueness {D μ : ℝ} (hD : 0 < D) {q r : ℝ} (hq : 0 < q)
    (hr : 0 < r) {r' : ℝ} (hr' : 0 < r') :
    ∃ q' : ℝ, 0 < q' ∧ pointSourceSignal D μ q' r' = pointSourceSignal D μ q r := by
  have hk : 0 < Real.exp (-screening D μ * r') / (4 * Real.pi * D * r') := by positivity
  refine ⟨pointSourceSignal D μ q r / (Real.exp (-screening D μ * r') / (4 * Real.pi * D * r')),
    ?_, ?_⟩
  · unfold pointSourceSignal
    positivity
  · simp only [pointSourceSignal]
    exact div_mul_cancel₀ _ hk.ne'

end Recovery

/-! ### Section 4: fluorescence -/

section Fluorescence

/-- Excitation–emission data: point excitation at `xs` (field `G_{Dx,μx}(· - xs)`), fluorophore
`η`, emission `(-Dm Δ + μm) Φ_em = η Φ_ex` read at the detector `xd`. -/
def fluorescenceData (Dx μx Dm μm : ℝ) (η : R3 → ℂ) (xs xd : R3) : ℂ :=
  ∫ y : R3, diffusionGreen3D Dm μm (xd - y) * η y * diffusionGreen3D Dx μx (y - xs)

/-- **Emission source = `η Φ_ex`.** The data are the emission field of the source `η Φ_ex`. -/
theorem fluorescenceData_eq_potential (Dx μx Dm μm : ℝ) (η : R3 → ℂ) (xs xd : R3) :
    fluorescenceData Dx μx Dm μm η xs xd =
      diffusionPotential Dm μm (fun y => η y * diffusionGreen3D Dx μx (y - xs)) xd := by
  unfold fluorescenceData diffusionPotential
  congr 1
  ext y
  ring

/-- **Adjoint factorization / reciprocity.** Exchanging source and detector together with the
excitation and emission media leaves the data unchanged: the data are the pairing of `η` with the
product of the excitation field and the adjoint emission field. -/
theorem fluorescenceData_reciprocity (Dx μx Dm μm : ℝ) (η : R3 → ℂ) (xs xd : R3) :
    fluorescenceData Dx μx Dm μm η xs xd = fluorescenceData Dm μm Dx μx η xd xs := by
  unfold fluorescenceData
  congr 1
  ext y
  rw [← diffusionGreen3D_neg Dm μm (xd - y), ← diffusionGreen3D_neg Dx μx (y - xs), neg_sub,
    neg_sub]
  ring

theorem fluorescenceData_smul (Dx μx Dm μm : ℝ) (c : ℂ) (η : R3 → ℂ) (xs xd : R3) :
    fluorescenceData Dx μx Dm μm (fun y => c * η y) xs xd =
      c * fluorescenceData Dx μx Dm μm η xs xd := by
  unfold fluorescenceData
  rw [← integral_const_mul]
  congr 1
  ext y
  ring

theorem continuousAt_diffusionGreen3D {D : ℝ} (hD : 0 < D) (μ : ℝ) {z : R3} (hz : z ≠ 0) :
    ContinuousAt (diffusionGreen3D D μ) z := by
  have hfun : diffusionGreen3D D μ =
      fun z : R3 => ((Real.exp (-screening D μ * ‖z‖) / (4 * Real.pi * D * ‖z‖) : ℝ) : ℂ) :=
    funext (diffusionGreen3D_eq D μ)
  rw [hfun]
  have hne : 4 * Real.pi * D * ‖z‖ ≠ 0 := by
    have := norm_pos_iff.2 hz
    positivity
  exact Complex.continuous_ofReal.continuousAt.comp
    (ContinuousAt.div (by fun_prop) (by fun_prop) hne)

theorem continuous_fluorescence_integrand {Dx Dm : ℝ} (hDx : 0 < Dx) (hDm : 0 < Dm)
    (μx μm : ℝ) {η : R3 → ℂ} (hη : Continuous η) {xs xd : R3} (hs : xs ∉ tsupport η)
    (hd : xd ∉ tsupport η) :
    Continuous (fun y =>
      diffusionGreen3D Dm μm (xd - y) * η y * diffusionGreen3D Dx μx (y - xs)) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport η
  · have hys : y - xs ≠ 0 := sub_ne_zero.2 (fun h => hs (h ▸ hy))
    have hyd : xd - y ≠ 0 := sub_ne_zero.2 (fun h => hd (h ▸ hy))
    exact (((continuousAt_diffusionGreen3D hDm μm hyd).comp (f := fun z : R3 => xd - z)
      (continuousAt_const.sub continuousAt_id)).mul hη.continuousAt).mul
      ((continuousAt_diffusionGreen3D hDx μx hys).comp (f := fun z : R3 => z - xs)
        (continuousAt_id.sub continuousAt_const))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp only [Pi.zero_apply] at hz
    simp only [hz, mul_zero, zero_mul]

/-- **Known-shape fluorophore recovery.** For a real, nonnegative, nonzero, continuous, compactly
supported fluorophore shape `η₀` and any source/detector pair outside its support, the data are
strictly positive, so `η = c η₀` is recovered from one source–detector pair. -/
theorem fluorescence_knownShape_recovery {Dx μx Dm μm : ℝ} (hDx : 0 < Dx) (hDm : 0 < Dm)
    (η₀ : R3 → ℂ) (e₀ : R3 → ℝ) (he : ∀ y, η₀ y = e₀ y) (he0 : ∀ y, 0 ≤ e₀ y)
    (hη : Continuous η₀) (hc : HasCompactSupport η₀) {y₀ : R3} (hy₀ : η₀ y₀ ≠ 0)
    {xs xd : R3} (hs : xs ∉ tsupport η₀) (hd : xd ∉ tsupport η₀) :
    (∃ r : ℝ, 0 < r ∧ fluorescenceData Dx μx Dm μm η₀ xs xd = r) ∧
      ∀ c : ℂ, fluorescenceData Dx μx Dm μm (fun y => c * η₀ y) xs xd /
        fluorescenceData Dx μx Dm μm η₀ xs xd = c := by
  let g : R3 → ℝ := fun y =>
    diffusionGreenReal Dm μm (xd - y) * e₀ y * diffusionGreenReal Dx μx (y - xs)
  have hcg : ∀ y, diffusionGreen3D Dm μm (xd - y) * η₀ y * diffusionGreen3D Dx μx (y - xs) =
      (g y : ℂ) := fun y => by
    simp [g, diffusionGreen3D_eq_real, he]
  have hint : Integrable (fun y =>
      diffusionGreen3D Dm μm (xd - y) * η₀ y * diffusionGreen3D Dx μx (y - xs)) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_fluorescence_integrand hDx hDm μx μm hη hs hd)
      (hc.mono fun y hy => fun h => hy ?_)
    simp [h]
  have hg0 : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (mul_nonneg (diffusionGreenReal_nonneg hDm μm _) (he0 y))
      (diffusionGreenReal_nonneg hDx μx _)
  have hgi : Integrable g (volume : Measure R3) := by
    refine hint.norm.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hcg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hg0 y)
  have hpos : 0 < ∫ y, g y := by
    refine integral_pos_of_isOpen hg0 hgi (isOpen_ne_fun hη continuous_const) ⟨y₀, hy₀⟩
      ((Set.finite_singleton xs).insert xd) ?_
    intro y hy hyF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyF
    have h1 : xd - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyF.1)
    have h2 : y - xs ≠ 0 := sub_ne_zero.2 hyF.2
    have h3 : e₀ y ≠ 0 := fun h => hy (by rw [he, h, Complex.ofReal_zero])
    exact mul_ne_zero (mul_ne_zero (diffusionGreen3D_pos hDm h1).ne' h3)
      (diffusionGreen3D_pos hDx h2).ne'
  have hval : fluorescenceData Dx μx Dm μm η₀ xs xd = ((∫ y, g y : ℝ) : ℂ) := by
    unfold fluorescenceData
    simp_rw [hcg]
    exact integral_complex_ofReal
  refine ⟨⟨_, hpos, hval⟩, fun c => ?_⟩
  have hne : fluorescenceData Dx μx Dm μm η₀ xs xd ≠ 0 := by
    rw [hval]
    exact_mod_cast hpos.ne'
  rw [fluorescenceData_smul, mul_div_assoc, div_self hne, mul_one]

/-- **One excitation does not determine the fluorophore.** For a point excitation outside
`closedBall 0 R` there is a nonzero fluorophore supported in the ball whose emission data vanish
at every detector outside the ball. -/
theorem fluorescence_singleExcitation_nonuniqueness {Dx μx Dm μm : ℝ} (hDx : 0 < Dx)
    (hDm : 0 < Dm) (hμm : 0 < μm) {R : ℝ} (hR : 0 < R) {xs : R3} (hxs : R < ‖xs‖) :
    ∃ η : R3 → ℂ, η ≠ 0 ∧ tsupport η ⊆ closedBall 0 R ∧
      ∀ xd : R3, R < ‖xd‖ → fluorescenceData Dx μx Dm μm η xs xd = 0 := by
  obtain ⟨ψ, hψ0, -, hψs⟩ := exists_schwartz_bump hR
  set N : 𝓢(R3, ℂ) := diffusionOp Dm μm ψ with hN
  have hNs : tsupport (N : R3 → ℂ) ⊆ closedBall 0 R :=
    (tsupport_diffusionOp_subset Dm μm ψ).trans hψs
  have hout : ∀ x : R3, R < ‖x‖ → x ∉ closedBall (0 : R3) R := fun x hx h => by
    rw [mem_closedBall, dist_zero_right] at h
    linarith
  have hNxs : N xs = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout xs hxs (hNs h))
  have hη : ∀ y, N y * (diffusionGreen3D Dx μx (y - xs))⁻¹ * diffusionGreen3D Dx μx (y - xs) =
      N y := fun y => by
    by_cases hy : y = xs
    · rw [hy, hNxs, zero_mul, zero_mul]
    · have hG : diffusionGreen3D Dx μx (y - xs) ≠ 0 := by
        rw [diffusionGreen3D_eq]
        exact_mod_cast (diffusionGreen3D_pos hDx (sub_ne_zero.2 hy)).ne'
      rw [inv_mul_cancel_right₀ hG]
  refine ⟨fun y => N y * (diffusionGreen3D Dx μx (y - xs))⁻¹, ?_, ?_, ?_⟩
  · intro h
    have hN0 : N ≠ 0 := fun h' => hψ0 (diffusionOp_injective hDm hμm (by rw [← hN, h', map_zero]))
    obtain ⟨y, hy⟩ : ∃ y, N y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN0 (SchwartzMap.ext fun y => by simpa using hc y)
    have h1 := hη y
    rw [congrFun h y, Pi.zero_apply, zero_mul] at h1
    exact hy h1.symm
  · exact tsupport_mul_subset_left.trans hNs
  · intro xd hxd
    rw [fluorescenceData_eq_potential, show (fun y => N y * (diffusionGreen3D Dx μx (y - xs))⁻¹ *
      diffusionGreen3D Dx μx (y - xs)) = (N : R3 → ℂ) from funext hη, hN,
      diffusionPotential_diffusionOp hDm hμm]
    exact image_eq_zero_of_notMem_tsupport (fun h => hout xd hxd (hψs h))

end Fluorescence

/-! ### Capstone -/

/-- **Bioluminescence / fluorescence diffusion tomography in `ℝ³`.** For the medium `(D, μ)`:
(1) the Green's function is the scaled Yukawa kernel with `𝓕 G = (4 π² D ‖ξ‖² + μ)⁻¹`;
(2) it is a fundamental solution of `-D Δ + μ`;
(3) exterior data never determine a Schwartz source;
(4) neither does any finite set of wavelengths;
(5) nonnegative nonzero sources radiate at every point;
(6) one detector at two wavelengths with distinct screening determines a point source;
(7) one point excitation never determines a fluorophore from exterior emission data. -/
theorem bioluminescence_diffusion_tomography_3D {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) {R : ℝ}
    (hR : 0 < R) :
    (Integrable (diffusionGreen3D D μ) (volume : Measure R3) ∧
      ∀ ξ : R3, 𝓕 (diffusionGreen3D D μ) ξ = (((4 * Real.pi ^ 2 * D * ‖ξ‖ ^ 2 + μ : ℝ) : ℂ))⁻¹) ∧
    (∀ (φ : 𝓢(R3, ℂ)) (x : R3),
      ∫ y : R3, diffusionGreen3D D μ (x - y) * diffusionOp D μ φ y = φ x) ∧
    (∀ S : 𝓢(R3, ℂ), ∃ S' : 𝓢(R3, ℂ), S' ≠ S ∧
      ∀ x : R3, R < ‖x‖ → diffusionPotential D μ S' x = diffusionPotential D μ S x) ∧
    (∀ {ι : Type} [Finite ι] (Ds μs : ι → ℝ), (∀ i, 0 < Ds i) → (∀ i, 0 < μs i) →
      ∃ S : 𝓢(R3, ℂ), S ≠ 0 ∧ tsupport (S : R3 → ℂ) ⊆ closedBall 0 R ∧
        ∀ i : ι, ∀ x : R3, R < ‖x‖ → diffusionPotential (Ds i) (μs i) S x = 0) ∧
    (∀ (S : 𝓢(R3, ℂ)) (s : R3 → ℝ), (∀ y, S y = s y) → (∀ y, 0 ≤ s y) → S ≠ 0 →
      ∀ x : R3, diffusionPotential D μ S x ≠ 0) ∧
    (∀ {D₂ μ₂ : ℝ}, 0 < D₂ → screening D μ ≠ screening D₂ μ₂ →
      ∀ {q r q' r' : ℝ}, 0 < q → 0 < r → 0 < q' → 0 < r' →
        pointSourceSignal D μ q' r' = pointSourceSignal D μ q r →
        pointSourceSignal D₂ μ₂ q' r' = pointSourceSignal D₂ μ₂ q r → q' = q ∧ r' = r) ∧
    (∀ {Dx μx : ℝ}, 0 < Dx → ∀ {xs : R3}, R < ‖xs‖ →
      ∃ η : R3 → ℂ, η ≠ 0 ∧ tsupport η ⊆ closedBall 0 R ∧
        ∀ xd : R3, R < ‖xd‖ → fluorescenceData Dx μx D μ η xs xd = 0) := by
  refine ⟨⟨(fourier_diffusionGreen3D hD hμ 0).1, fun ξ => (fourier_diffusionGreen3D hD hμ ξ).2⟩,
    integral_diffusionGreen3D_mul_diffusionOp hD hμ, fun S => ?_,
    fun Ds μs hDs hμs => multiWavelength_nonradiating Ds μs hDs hμs hR, ?_,
    fun hD₂ hα _ _ _ _ hq hr hq' hr' h₁ h₂ =>
      twoWavelength_pointSource_unique hD hD₂ hα hq hr hq' hr' h₁ h₂,
    fun hDx _ hxs => fluorescence_singleExcitation_nonuniqueness hDx hD hμ hR hxs⟩
  · obtain ⟨S', hS', -, hx⟩ := bioluminescence_exterior_nonuniqueness hD hμ hR S
    exact ⟨S', hS', hx⟩
  · intro S s hs hs0 hS x
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, S y₀ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hS (SchwartzMap.ext fun y => by simpa using hc y)
    obtain ⟨r, hr, hΦ⟩ := diffusionPotential_pos hD hμ S s hs hs0 hy₀ x
    rw [hΦ]
    exact_mod_cast hr.ne'

end MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D
