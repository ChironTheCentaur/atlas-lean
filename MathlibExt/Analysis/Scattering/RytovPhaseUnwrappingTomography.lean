/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Rytov Phase Tomography: Riccati Equation, Born–Rytov Equivalence and Closed-Form Inversion

Track D, rung D2. The Rytov ansatz writes the total field as `u = u_inc · exp φ`, with
`u_inc(x) = exp (i k ⟨x, θ⟩)` and a complex phase `φ`. This module proves:

1. **Riccati equation (`laplacian_rytovField`, `helmholtz_iff_riccati`)**: for every unit
   direction `θ`, every `C²` phase `φ : ℝ³ → ℂ` and every contrast `η`,
   `Δu + k²(1 + η) u = u · (Δφ + 2ik θ·∇φ + (∇φ)² + k² η)` pointwise, so the Helmholtz equation
   holds at `x` iff the Riccati equation `-k² η = Δφ + 2ik θ·∇φ + (∇φ)²` holds at `x`.
   Here `θ·∇φ = Dφ(x) θ` and `(∇φ)² = ∑ⱼ (∂ⱼφ)²` (`gradSq`, complex-bilinear, no conjugate).
2. **First-order Born–Rytov equivalence on `L^∞(X)` (`incident_mul_rytovPhase1`,
   `rytovPhase_spec`, `rytov_phase_core`)**: for the
   Lippmann–Schwinger field `u(η)` of `HelmholtzVolumeScattering`, the first Rytov phase
   `φ₁ = u_inc⁻¹ · G_k(k² η u_inc)` satisfies `u_inc φ₁ = k² ∫_X G_k(x - y) η(y) u_inc(y) dy`
   a.e. on `X`; the true (principal-log) Rytov phase `φ = log (u / u_inc)` satisfies
   `u_inc exp φ = u` and `|φ - φ₁| ≤ 4 (k² √(R / 2π) ‖η‖₂)²` a.e. on `X` whenever
   `k² √(R / 2π) ‖η‖₂ ≤ 1/3`.
3. **Closed-form Rytov inversion (`helmholtz_riccatiContrast`,
   `riccatiContrast_eq_of_helmholtz`, `rytov_closedForm_inversion_stability`)**: the Riccati
   formula `η = -(Δφ + 2ik θ·∇φ + (∇φ)²) / k²` inverts the phase exactly, and the linear Rytov
   inversion `η_R(φ') = -(Δφ' + 2ik θ·∇φ') / k²` applied to any `C²` measured phase `φ'` obeys
   `|η_R(φ') - η| ≤ (|Δ(φ' - φ)| + 2|k| ‖D(φ' - φ)‖ + 3 ‖Dφ‖²) / k²`: Lipschitz in the data
   error plus a quadratic term in the true phase gradient.
4. **Large-phase witness (`rytov_vs_born_witness`, `rytov_separates_born`)**: in a homogeneous
   medium of contrast `η₀ ∈ [0, 1]` the exact field `exp (i k √(1 + η₀) ⟨x, θ⟩)` solves
   Helmholtz; at `x = t θ` the first Rytov field is within `k t η₀² / 8` of it, while the first
   Born field is at distance at least `k t η₀ / 2 - 1`. Hence for every `ε, M > 0` there is a
   contrast and depth where Rytov is `ε`-accurate and Born is off by at least `M`.

Fidelity notes: parts 1, 3, 4 are pointwise PDE statements for `C²` phases on all of `ℝ³`;
part 2 is the integral-equation statement on a bounded scatterer. Regularity of the
Lippmann–Schwinger Rytov phase (which would join parts 2 and 3) is not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography

open MeasureTheory Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: The Riccati equation for the Rytov phase -/

section Riccati

/-- The standard orthonormal basis of `ℝ³`. -/
abbrev stdBasis3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Complex-bilinear squared gradient `(∇φ)²(x) = ∑ⱼ (∂ⱼ φ(x))²` (no complex conjugate). -/
def gradSq (φ : R3 → ℂ) (x : R3) : ℂ :=
  ∑ j : Fin 3, (fderiv ℝ φ x (stdBasis3 j)) ^ 2

/-- Rytov total field `u = u_inc · exp φ` with `u_inc(x) = exp (i k ⟨x, θ⟩)`. -/
def rytovField (k : ℝ) (θ : R3) (φ : R3 → ℂ) (x : R3) : ℂ :=
  planeWaveFun k θ x * Complex.exp (φ x)

/-- Linear phase `x ↦ c ⟨x, θ⟩` as a continuous `ℝ`-linear map. -/
def linPhaseCLM (c : ℂ) (θ : R3) : R3 →L[ℝ] ℂ :=
  c • (Complex.ofRealCLM.comp (innerSL ℝ θ))

theorem linPhaseCLM_apply (c : ℂ) (θ x : R3) :
    linPhaseCLM c θ x = c * (⟪x, θ⟫ : ℂ) := by
  simp [linPhaseCLM, real_inner_comm]

theorem sum_sq_inner_stdBasis3 (θ : R3) :
    ∑ j : Fin 3, (⟪stdBasis3 j, θ⟫ : ℂ) ^ 2 = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
  have h := stdBasis3.sum_inner_mul_inner θ θ
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm θ (stdBasis3 j)]
  ring

theorem sum_inner_mul_fderiv (D : R3 →L[ℝ] ℂ) (θ : R3) :
    ∑ j : Fin 3, (⟪stdBasis3 j, θ⟫ : ℂ) * D (stdBasis3 j) = D θ := by
  conv_rhs => rw [← stdBasis3.sum_repr' θ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul]

theorem laplacian_clm (L : R3 →L[ℝ] ℂ) (x : R3) : Δ (⇑L) x = 0 := by
  have h : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ stdBasis3]
  simp [iteratedFDeriv_two_apply, h]

theorem gradSq_clm (L : R3 →L[ℝ] ℂ) (x : R3) :
    gradSq (⇑L) x = ∑ j : Fin 3, (L (stdBasis3 j)) ^ 2 := by
  simp [gradSq, L.fderiv]

/-- **Laplacian of `exp ∘ ψ`** for a `C²` map `ψ : ℝ³ → ℂ`:
`Δ (exp ∘ ψ) x = exp (ψ x) (Δψ x + (∇ψ)²(x))`. -/
theorem laplacian_cexp_comp {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    Δ (fun y => Complex.exp (ψ y)) x = Complex.exp (ψ x) * (Δ ψ x + gradSq ψ x) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hfd : fderiv ℝ (fun y => Complex.exp (ψ y)) =
      fun y => Complex.exp (ψ y) • fderiv ℝ ψ y :=
    funext fun y => (hd y).hasFDerivAt.cexp.fderiv
  have h2 : HasFDerivAt (fun y => Complex.exp (ψ y) • fderiv ℝ ψ y)
      (Complex.exp (ψ x) • fderiv ℝ (fderiv ℝ ψ) x +
        (Complex.exp (ψ x) • fderiv ℝ ψ x).smulRight (fderiv ℝ ψ x)) x :=
    (hd x).hasFDerivAt.cexp.smul hψ1.hasFDerivAt
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ stdBasis3,
    laplacian_eq_iteratedFDeriv_orthonormalBasis ψ stdBasis3]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hfd,
    h2.fderiv, gradSq]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem rytovField_eq (k : ℝ) (θ : R3) (φ : R3 → ℂ) :
    rytovField k θ φ = fun y => Complex.exp ((⇑(linPhaseCLM (Complex.I * k) θ) + φ) y) := by
  funext y
  rw [rytovField, planeWaveFun, Pi.add_apply, Complex.exp_add, linPhaseCLM_apply]

theorem rytovField_ne_zero (k : ℝ) (θ : R3) (φ : R3 → ℂ) (x : R3) :
    rytovField k θ φ x ≠ 0 := by
  rw [rytovField_eq]
  exact Complex.exp_ne_zero _

/-- **Exact Rytov–Riccati factorization of the Helmholtz operator.** For a unit direction `θ`,
a `C²` phase `φ` and any contrast `η`, at every `x ∈ ℝ³`
`Δu + k²(1 + η) u = u (Δφ + 2ik θ·∇φ + (∇φ)² + k² η)` for `u = u_inc exp φ`. -/
theorem laplacian_rytovField (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (η : R3 → ℂ) (x : R3) :
    Δ (rytovField k θ φ) x + (k : ℂ) ^ 2 * (1 + η x) * rytovField k θ φ x =
      rytovField k θ φ x * (Δ φ x + 2 * Complex.I * k * fderiv ℝ φ x θ + gradSq φ x +
        (k : ℂ) ^ 2 * η x) := by
  set L := linPhaseCLM (Complex.I * k) θ
  have hL : ContDiff ℝ 2 (⇑L) := L.contDiff
  have hψ : ContDiff ℝ 2 (⇑L + φ) := hL.add hφ
  have hu : rytovField k θ φ x = Complex.exp ((⇑L + φ) x) := by rw [rytovField_eq]
  have hΔu : Δ (rytovField k θ φ) x = rytovField k θ φ x * (Δ φ x + gradSq (⇑L + φ) x) := by
    conv_lhs => rw [rytovField_eq]
    rw [laplacian_cexp_comp hψ x, ← hu, hL.contDiffAt.laplacian_add hφ.contDiffAt,
      laplacian_clm, zero_add]
  rw [hΔu]
  have hD : fderiv ℝ (⇑L + φ) x = L + fderiv ℝ φ x :=
    (L.hasFDerivAt.add ((hφ.differentiable (by norm_num)) x).hasFDerivAt).fderiv
  have hLb : ∀ j : Fin 3, L (stdBasis3 j) = Complex.I * k * (⟪stdBasis3 j, θ⟫ : ℂ) := by
    intro j; rw [linPhaseCLM_apply]
  have hgrad : gradSq (⇑L + φ) x =
      -(k : ℂ) ^ 2 + 2 * Complex.I * k * fderiv ℝ φ x θ + gradSq φ x := by
    have hsq := sum_sq_inner_stdBasis3 θ
    have hcross := sum_inner_mul_fderiv (fderiv ℝ φ x) θ
    rw [hθ] at hsq
    simp only [gradSq, hD, add_apply, hLb]
    have hexp : ∀ j : Fin 3,
        (Complex.I * k * (⟪stdBasis3 j, θ⟫ : ℂ) + fderiv ℝ φ x (stdBasis3 j)) ^ 2 =
          Complex.I ^ 2 * (k : ℂ) ^ 2 * (⟪stdBasis3 j, θ⟫ : ℂ) ^ 2 +
          2 * Complex.I * k * ((⟪stdBasis3 j, θ⟫ : ℂ) * fderiv ℝ φ x (stdBasis3 j)) +
          (fderiv ℝ φ x (stdBasis3 j)) ^ 2 := fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross, Complex.I_sq]
    push_cast
    ring
  rw [hgrad]
  ring

/-- **Helmholtz ⇔ Riccati.** For `u = u_inc exp φ` with `C²` phase `φ` and unit `θ`,
`Δu + k²(1 + η) u = 0` at `x` iff `-k² η(x) = Δφ(x) + 2ik θ·∇φ(x) + (∇φ)²(x)`. -/
theorem helmholtz_iff_riccati (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (η : R3 → ℂ) (x : R3) :
    Δ (rytovField k θ φ) x + (k : ℂ) ^ 2 * (1 + η x) * rytovField k θ φ x = 0 ↔
      -(k : ℂ) ^ 2 * η x = Δ φ x + 2 * Complex.I * k * fderiv ℝ φ x θ + gradSq φ x := by
  rw [laplacian_rytovField k hθ hφ η x, mul_eq_zero, or_iff_right (rytovField_ne_zero k θ φ x)]
  constructor <;> intro h <;> linear_combination -h

end Riccati

/-! ### Section 2: First-order Born–Rytov equivalence on `L^∞(X)` -/

section BornRytov

variable (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- Lippmann–Schwinger system whose measurement is the scattered field itself:
`G = M = V_{k,X}` (the volume potential `u ↦ k² ∫_X G_k(· - y) η(y) u(y) dy`) and
`u₀ = exp (i k ⟨·, θ⟩)`. Its `forwardMap` is the scattered field `u - u₀` and its `firstBorn`
is the first Born scattered field `V_{k,X}(η) u₀`. -/
def rytovSystem : LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (LInfR3 X) where
  G := helmholtzVolumeBilin k hX hR hXsub
  M := helmholtzVolumeBilin k hX hR hXsub
  u₀ := incidentPlaneWave k θ X

/-- First Rytov phase `φ₁ = u_inc⁻¹ · V_{k,X}(η) u_inc` (pointwise representative). -/
def rytovPhase1 (η : SupportedL2 X hX) (x : R3) : ℂ :=
  ((rytovSystem k θ hX hR hXsub).firstBorn η : R3 → ℂ) x * planeWaveFun (-k) θ x

/-- True Rytov phase `φ = log (u / u_inc)` of the Lippmann–Schwinger total field (principal
branch; `u_inc⁻¹ = exp (-i k ⟨·, θ⟩)`). -/
def rytovPhase (η : SupportedL2 X hX) (x : R3) : ℂ :=
  Complex.log (((rytovSystem k θ hX hR hXsub).totalField η : R3 → ℂ) x * planeWaveFun (-k) θ x)

omit hX hR hXsub in
theorem planeWaveFun_mul_neg (x : R3) : planeWaveFun k θ x * planeWaveFun (-k) θ x = 1 := by
  rw [planeWaveFun, planeWaveFun, ← Complex.exp_add]
  push_cast
  rw [show Complex.I * k * (⟪x, θ⟫ : ℂ) + Complex.I * -k * (⟪x, θ⟫ : ℂ) = 0 by ring,
    Complex.exp_zero]

theorem ae_norm_le_norm_LInf (f : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3).restrict X, ‖(f : R3 → ℂ) x‖ ≤ ‖f‖ := by
  have hf : eLpNormEssSup (f : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ∞ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact (Lp.memLp f).eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := (f : R3 → ℂ))] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp hx

/-- **First-order Born–Rytov equivalence** `u_inc φ₁ = G_k(k² η u_inc)`: a.e. on `X`,
`u_inc(x) φ₁(x) = k² ∫_X G_k(x - y) η(y) exp (i k ⟨y, θ⟩) dy`. -/
theorem incident_mul_rytovPhase1 (η : SupportedL2 X hX) :
    ∀ᵐ x ∂(volume : Measure R3).restrict X,
      planeWaveFun k θ x * rytovPhase1 k θ hX hR hXsub η x =
        ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) *
          ((η : L2R 3) y * planeWaveFun k θ y) := by
  have h := helmholtzVolumeOp_coeFn k hX hR hXsub η (incidentPlaneWave k θ X)
  filter_upwards [h] with x hx
  rw [rytovPhase1, mul_comm, mul_assoc, mul_comm (planeWaveFun (-k) θ x),
    planeWaveFun_mul_neg, mul_one]
  change (helmholtzVolumeBilin k hX hR hXsub η (incidentPlaneWave k θ X) : R3 → ℂ) x = _
  rw [helmholtzVolumeBilin_apply, hx, helmholtzVolumeRaw]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [incidentPlaneWave_coeFn k θ X] with y hy
  rw [hy]

/-- Real-number core of the quadratic Rytov estimate. -/
theorem rytov_quadratic_core {a s t : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) (hs0 : 0 ≤ s)
    (hs : s ≤ a / (1 - a)) (ht : t ≤ a ^ 2 / (1 - a)) :
    s ≤ 1 / 2 ∧ s ^ 2 * (1 - s)⁻¹ / 2 + t ≤ 4 * a ^ 2 := by
  have h1a : 0 < 1 - a := by linarith
  have hs' : s ≤ 3 / 2 * a := by
    refine hs.trans ?_
    rw [div_le_iff₀ h1a]; nlinarith
  have ht' : t ≤ 3 / 2 * a ^ 2 := by
    refine ht.trans ?_
    rw [div_le_iff₀ h1a]; nlinarith [sq_nonneg a]
  have hs2 : s ≤ 1 / 2 := by linarith
  refine ⟨hs2, ?_⟩
  have h1s : 0 < 1 - s := by linarith
  have hfrac : s ^ 2 * (1 - s)⁻¹ / 2 ≤ s ^ 2 := by
    rw [show s ^ 2 * (1 - s)⁻¹ / 2 = s ^ 2 / (2 * (1 - s)) by field_simp]
    exact div_le_self (sq_nonneg s) (by linarith)
  nlinarith [mul_le_mul hs' hs' hs0 (by linarith : (0 : ℝ) ≤ 3 / 2 * a)]

/-- Norm bounds for the scattered and first-Born fields of `rytovSystem` under
`c ‖η‖ ≤ 1/3`, `c = k² √(R / 2π)`. -/
theorem rytovSystem_bounds (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 3) :
    let S := rytovSystem k θ hX hR hXsub
    let a := k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖
    S.totalField η = S.u₀ + S.forwardMap η ∧
      ‖S.forwardMap η‖ ≤ a / (1 - a) ∧
      ‖S.forwardMap η - S.firstBorn η‖ ≤ a ^ 2 / (1 - a) := by
  intro S a
  have hG : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hu0 : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have ha0 : 0 ≤ a := by positivity
  have hga : ‖S.G‖ * ‖η‖ ≤ a := mul_le_mul_of_nonneg_right hG (norm_nonneg η)
  have hg0 : 0 ≤ ‖S.G‖ * ‖η‖ := by positivity
  have hlt : ‖S.G‖ * ‖η‖ < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hLS := S.lippmannSchwinger_eq hlt
  refine ⟨hLS, ?_, ?_⟩
  · have hu := S.norm_totalField_le hlt
    have hu' : ‖S.totalField η‖ ≤ 1 / (1 - a) :=
      hu.trans (div_le_div₀ zero_le_one hu0 h1a (by linarith))
    calc ‖S.forwardMap η‖ = ‖S.G η (S.totalField η)‖ := rfl
      _ ≤ ‖S.G η‖ * ‖S.totalField η‖ := (S.G η).le_opNorm _
      _ ≤ (‖S.G‖ * ‖η‖) * ‖S.totalField η‖ := by
          gcongr; exact S.G.le_opNorm η
      _ ≤ a * (1 / (1 - a)) := mul_le_mul hga hu' (norm_nonneg _) ha0
      _ = a / (1 - a) := by ring
  · have h := S.norm_forwardMap_sub_firstBorn_le hlt
    have hM : ‖S.M‖ = ‖S.G‖ := rfl
    refine h.trans ?_
    rw [hM, show ‖S.G‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 = (‖S.G‖ * ‖η‖) ^ 2 * ‖S.u₀‖ by ring]
    refine div_le_div₀ (by positivity) ?_ h1a (by linarith)
    calc (‖S.G‖ * ‖η‖) ^ 2 * ‖S.u₀‖ ≤ a ^ 2 * 1 := by
          gcongr
      _ = a ^ 2 := mul_one _

omit hR hXsub in
/-- Generic `L^∞(X)` core of the quadratic Born–Rytov estimate: if `u = u₀ + u_s` with
`u₀ = exp (i k ⟨·, θ⟩)` a.e., `‖u_s‖ ≤ a / (1 - a)` and `‖u_s - b₁‖ ≤ a² / (1 - a)`
(`0 ≤ a ≤ 1/3`), then a.e. `u_inc exp (log (u / u_inc)) = u` and
`|log (u / u_inc) - b₁ / u_inc| ≤ 4 a²`. -/
theorem rytov_phase_core {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) (u u₀ us b1 : LInfR3 X)
    (hLS : u = u₀ + us) (hus : ‖us‖ ≤ a / (1 - a)) (hdiff : ‖us - b1‖ ≤ a ^ 2 / (1 - a))
    (hu₀ : (u₀ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] planeWaveFun k θ) :
    ∀ᵐ x ∂(volume : Measure R3).restrict X,
      planeWaveFun k θ x * Complex.exp (Complex.log ((u : R3 → ℂ) x * planeWaveFun (-k) θ x)) =
          (u : R3 → ℂ) x ∧
        ‖Complex.log ((u : R3 → ℂ) x * planeWaveFun (-k) θ x) -
            (b1 : R3 → ℂ) x * planeWaveFun (-k) θ x‖ ≤ 4 * a ^ 2 := by
  subst hLS
  filter_upwards [ae_norm_le_norm_LInf us, ae_norm_le_norm_LInf (us - b1),
    Lp.coeFn_sub us b1, Lp.coeFn_add u₀ us, hu₀] with x h1 h2 h3 h4 h5
  obtain ⟨w, hw⟩ : ∃ w, w = (us : R3 → ℂ) x * planeWaveFun (-k) θ x := ⟨_, rfl⟩
  have hnw : ‖w‖ = ‖(us : R3 → ℂ) x‖ := by
    rw [hw, norm_mul, norm_planeWaveFun, mul_one]
  have hz : ((u₀ + us : LInfR3 X) : R3 → ℂ) x * planeWaveFun (-k) θ x = 1 + w := by
    rw [h4, Pi.add_apply, h5, add_mul, planeWaveFun_mul_neg, hw]
  obtain ⟨hhalf, hcore⟩ := rytov_quadratic_core ha0 ha (norm_nonneg w) (hnw ▸ h1.trans hus)
    (h2.trans hdiff)
  have hw1 : ‖w‖ < 1 := by linarith
  have hne : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have : w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hw1
    exact lt_irrefl _ hw1
  refine ⟨?_, ?_⟩
  · rw [hz, Complex.exp_log hne, ← hz, ← mul_assoc, mul_comm (planeWaveFun k θ x), mul_assoc,
      planeWaveFun_mul_neg, mul_one]
  · have hsplit : Complex.log (1 + w) - (b1 : R3 → ℂ) x * planeWaveFun (-k) θ x =
        (Complex.log (1 + w) - w) + ((us - b1 : LInfR3 X) : R3 → ℂ) x * planeWaveFun (-k) θ x := by
      rw [h3, Pi.sub_apply, hw]
      ring
    rw [hz, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_planeWaveFun, mul_one]
    exact (add_le_add (Complex.norm_log_one_add_sub_self_le hw1) le_rfl).trans hcore

/-- **Quadratic Born–Rytov phase estimate.** If `c ‖η‖₂ ≤ 1/3` with `c = k² √(R / 2π)`, then
a.e. on `X` the Rytov phase is well defined (`u_inc exp φ = u`) and
`|φ(x) - φ₁(x)| ≤ 4 (c ‖η‖₂)²`. -/
theorem rytovPhase_spec (η : SupportedL2 X hX)
    (hη : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ ≤ 1 / 3) :
    ∀ᵐ x ∂(volume : Measure R3).restrict X,
      planeWaveFun k θ x * Complex.exp (rytovPhase k θ hX hR hXsub η x) =
          ((rytovSystem k θ hX hR hXsub).totalField η : R3 → ℂ) x ∧
        ‖rytovPhase k θ hX hR hXsub η x - rytovPhase1 k θ hX hR hXsub η x‖ ≤
          4 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) ^ 2 := by
  obtain ⟨hLS, hus, hdiff⟩ := rytovSystem_bounds k θ hX hR hXsub η hη
  exact rytov_phase_core k θ (by positivity) hη _ _ _ _ hLS hus hdiff
    (incidentPlaneWave_coeFn k θ X)

end BornRytov

/-! ### Section 3: Closed-form Rytov inversion and its stability -/

section Inversion

/-- **Closed-form (exact) Riccati inversion** `η = -(Δφ + 2ik θ·∇φ + (∇φ)²) / k²`. -/
def riccatiContrast (k : ℝ) (θ : R3) (φ : R3 → ℂ) (x : R3) : ℂ :=
  -(Δ φ x + 2 * Complex.I * k * fderiv ℝ φ x θ + gradSq φ x) / (k : ℂ) ^ 2

/-- **Linear (first-order) Rytov inversion** `η_R = -(Δφ + 2ik θ·∇φ) / k²`. -/
def rytovContrast (k : ℝ) (θ : R3) (φ : R3 → ℂ) (x : R3) : ℂ :=
  -(Δ φ x + 2 * Complex.I * k * fderiv ℝ φ x θ) / (k : ℂ) ^ 2

/-- The exact Riccati contrast reproduces the field: `u_inc exp φ` solves
`Δu + k²(1 + η) u = 0` everywhere for `η = riccatiContrast k θ φ`. -/
theorem helmholtz_riccatiContrast {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Δ (rytovField k θ φ) x +
        (k : ℂ) ^ 2 * (1 + riccatiContrast k θ φ x) * rytovField k θ φ x = 0 := by
  rw [helmholtz_iff_riccati k hθ hφ]
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk)
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [riccatiContrast]
  field_simp

/-- Uniqueness of the Riccati inversion: any contrast for which `u_inc exp φ` solves the
Helmholtz equation at `x` equals `riccatiContrast k θ φ x`. -/
theorem riccatiContrast_eq_of_helmholtz {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (η : R3 → ℂ) (x : R3)
    (hH : Δ (rytovField k θ φ) x + (k : ℂ) ^ 2 * (1 + η x) * rytovField k θ φ x = 0) :
    η x = riccatiContrast k θ φ x := by
  rw [helmholtz_iff_riccati k hθ hφ] at hH
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk)
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [riccatiContrast, ← hH]
  field_simp

theorem norm_gradSq_le (φ : R3 → ℂ) (x : R3) :
    ‖gradSq φ x‖ ≤ 3 * ‖fderiv ℝ φ x‖ ^ 2 := by
  rw [gradSq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin 3, ‖(fderiv ℝ φ x (stdBasis3 j)) ^ 2‖ ≤ ‖fderiv ℝ φ x‖ ^ 2 := by
    intro j
    rw [norm_pow]
    gcongr
    calc ‖fderiv ℝ φ x (stdBasis3 j)‖ ≤ ‖fderiv ℝ φ x‖ * ‖stdBasis3 j‖ :=
          (fderiv ℝ φ x).le_opNorm _
      _ = ‖fderiv ℝ φ x‖ := by rw [stdBasis3.orthonormal.1 j, mul_one]
  calc ∑ j : Fin 3, ‖(fderiv ℝ φ x (stdBasis3 j)) ^ 2‖
      ≤ ∑ _j : Fin 3, ‖fderiv ℝ φ x‖ ^ 2 := Finset.sum_le_sum fun j _ => hterm j
    _ = 3 * ‖fderiv ℝ φ x‖ ^ 2 := by simp

theorem norm_div_ofReal_sq (z : ℂ) (k : ℝ) : ‖z / (k : ℂ) ^ 2‖ = ‖z‖ / k ^ 2 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Rytov linearization error is quadratic in the phase gradient:**
`|riccatiContrast - rytovContrast| ≤ 3 ‖Dφ(x)‖² / k²` (independent of the size of `φ` itself). -/
theorem norm_riccatiContrast_sub_rytovContrast_le (k : ℝ) (θ : R3) (φ : R3 → ℂ) (x : R3) :
    ‖riccatiContrast k θ φ x - rytovContrast k θ φ x‖ ≤ 3 * ‖fderiv ℝ φ x‖ ^ 2 / k ^ 2 := by
  have h : riccatiContrast k θ φ x - rytovContrast k θ φ x = -gradSq φ x / (k : ℂ) ^ 2 := by
    rw [riccatiContrast, rytovContrast]; ring
  rw [h, norm_div_ofReal_sq, norm_neg]
  exact div_le_div_of_nonneg_right (norm_gradSq_le φ x) (sq_nonneg k)

/-- **Lipschitz stability of the linear Rytov inversion** in the `C²` data:
`|η_R(φ) - η_R(φ')| ≤ (|Δ(φ - φ')(x)| + 2|k| ‖D(φ - φ')(x)‖) / k²`. -/
theorem norm_rytovContrast_sub_le (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {φ φ' : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφ' : ContDiff ℝ 2 φ') (x : R3) :
    ‖rytovContrast k θ φ x - rytovContrast k θ φ' x‖ ≤
      (‖Δ (φ - φ') x‖ + 2 * |k| * ‖fderiv ℝ (φ - φ') x‖) / k ^ 2 := by
  have hΔ : Δ (φ - φ') x = Δ φ x - Δ φ' x := hφ.contDiffAt.laplacian_sub hφ'.contDiffAt
  have hD : fderiv ℝ (φ - φ') x = fderiv ℝ φ x - fderiv ℝ φ' x :=
    fderiv_sub ((hφ.differentiable (by norm_num)) x) ((hφ'.differentiable (by norm_num)) x)
  have h : rytovContrast k θ φ x - rytovContrast k θ φ' x =
      -(Δ (φ - φ') x + 2 * Complex.I * k * fderiv ℝ (φ - φ') x θ) / (k : ℂ) ^ 2 := by
    rw [rytovContrast, rytovContrast, hΔ, hD, sub_apply]; ring
  rw [h, norm_div_ofReal_sq, norm_neg]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (sq_nonneg k)
  gcongr
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by simp, mul_one]
  gcongr
  calc ‖fderiv ℝ (φ - φ') x θ‖ ≤ ‖fderiv ℝ (φ - φ') x‖ * ‖θ‖ := (fderiv ℝ (φ - φ') x).le_opNorm θ
    _ = ‖fderiv ℝ (φ - φ') x‖ := by rw [hθ, mul_one]

/-- **Closed-form Rytov inversion with quadratic-Lipschitz stability.** Let `u = u_inc exp φ`
with `C²` phase `φ` solve `Δu + k²(1 + η) u = 0` at `x`, and let `φ'` be any `C²` measured
phase. The linear Rytov reconstruction `η_R(φ') = -(Δφ' + 2ik θ·∇φ') / k²` satisfies
`|η_R(φ')(x) - η(x)| ≤ (|Δ(φ' - φ)(x)| + 2|k| ‖D(φ' - φ)(x)‖ + 3 ‖Dφ(x)‖²) / k²`. -/
theorem rytov_closedForm_inversion_stability {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1)
    {φ φ' : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (hφ' : ContDiff ℝ 2 φ') (η : R3 → ℂ) (x : R3)
    (hH : Δ (rytovField k θ φ) x + (k : ℂ) ^ 2 * (1 + η x) * rytovField k θ φ x = 0) :
    ‖rytovContrast k θ φ' x - η x‖ ≤
      (‖Δ (φ' - φ) x‖ + 2 * |k| * ‖fderiv ℝ (φ' - φ) x‖ + 3 * ‖fderiv ℝ φ x‖ ^ 2) / k ^ 2 := by
  rw [riccatiContrast_eq_of_helmholtz hk hθ hφ η x hH]
  have hsplit : rytovContrast k θ φ' x - riccatiContrast k θ φ x =
      (rytovContrast k θ φ' x - rytovContrast k θ φ x) +
        (rytovContrast k θ φ x - riccatiContrast k θ φ x) := by ring
  rw [hsplit, add_div]
  refine (norm_add_le _ _).trans (add_le_add (norm_rytovContrast_sub_le k hθ hφ' hφ x) ?_)
  rw [norm_sub_rev]
  exact norm_riccatiContrast_sub_rytovContrast_le k θ φ x

end Inversion

/-! ### Section 4: Large-phase witness separating Rytov from first Born -/

section Witness

/-- Linear phase `x ↦ c ⟨x, θ⟩`. -/
def linPhase (c : ℂ) (θ : R3) (x : R3) : ℂ := c * (⟪x, θ⟫ : ℂ)

theorem linPhase_eq (c : ℂ) (θ : R3) : linPhase c θ = ⇑(linPhaseCLM c θ) := by
  funext x; rw [linPhase, linPhaseCLM_apply]

theorem contDiff_linPhase (c : ℂ) (θ : R3) : ContDiff ℝ 2 (linPhase c θ) := by
  rw [linPhase_eq]; exact (linPhaseCLM c θ).contDiff

theorem riccati_linPhase (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (c : ℂ) (x : R3) :
    Δ (linPhase c θ) x + 2 * Complex.I * k * fderiv ℝ (linPhase c θ) x θ +
        gradSq (linPhase c θ) x = 2 * Complex.I * k * c + c ^ 2 := by
  rw [linPhase_eq, laplacian_clm, gradSq_clm, (linPhaseCLM c θ).fderiv, linPhaseCLM_apply,
    real_inner_self_eq_norm_sq, hθ]
  have hsq := sum_sq_inner_stdBasis3 θ
  rw [hθ] at hsq
  simp_rw [linPhaseCLM_apply, mul_pow, ← Finset.mul_sum]
  simp_rw [real_inner_comm θ] at *
  rw [hsq]
  push_cast
  ring

/-- Exact Rytov phase of a homogeneous medium of contrast `η₀`:
`φ_ex(x) = i k (√(1 + η₀) - 1) ⟨x, θ⟩`. -/
def exactPhase (k η₀ : ℝ) (θ : R3) : R3 → ℂ :=
  linPhase (Complex.I * k * ((Real.sqrt (1 + η₀) - 1 : ℝ) : ℂ)) θ

/-- First Rytov phase of a homogeneous medium: `φ₁(x) = i k (η₀ / 2) ⟨x, θ⟩`. -/
def firstRytovPhase (k η₀ : ℝ) (θ : R3) : R3 → ℂ :=
  linPhase (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) θ

/-- The homogeneous-medium field `u_inc exp φ_ex = exp (i k √(1 + η₀) ⟨x, θ⟩)` solves the
Helmholtz equation `Δu + k²(1 + η₀) u = 0` everywhere (for `η₀ ≥ -1`). -/
theorem helmholtz_exactPhase (k : ℝ) {η₀ : ℝ} (hη₀ : -1 ≤ η₀) {θ : R3} (hθ : ‖θ‖ = 1)
    (x : R3) :
    Δ (rytovField k θ (exactPhase k η₀ θ)) x +
        (k : ℂ) ^ 2 * (1 + (η₀ : ℂ)) * rytovField k θ (exactPhase k η₀ θ) x = 0 := by
  have h := (helmholtz_iff_riccati k hθ (φ := exactPhase k η₀ θ) (contDiff_linPhase _ θ)
    (fun _ => (η₀ : ℂ)) x).mpr
  refine h ?_
  rw [exactPhase, riccati_linPhase k hθ]
  have hs : ((Real.sqrt (1 + η₀) : ℝ) : ℂ) ^ 2 = 1 + η₀ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  push_cast
  linear_combination (k : ℂ) ^ 2 * hs -
    (k : ℂ) ^ 2 * (((Real.sqrt (1 + η₀) : ℝ) : ℂ) ^ 2 - 1) * Complex.I_sq

/-- The first Rytov phase solves the linearized Riccati equation
`2ik θ·∇φ₁ = -k² η₀` with `Δφ₁ = 0`, i.e. the linear Rytov inversion returns `η₀` exactly. -/
theorem rytovContrast_firstRytovPhase {k : ℝ} (hk : k ≠ 0) (η₀ : ℝ) {θ : R3} (hθ : ‖θ‖ = 1)
    (x : R3) : rytovContrast k θ (firstRytovPhase k η₀ θ) x = η₀ := by
  have h := riccati_linPhase k hθ (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) x
  have hg : gradSq (linPhase (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) θ) x =
      (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) ^ 2 := by
    rw [linPhase_eq, gradSq_clm]
    have hsq := sum_sq_inner_stdBasis3 θ
    rw [hθ] at hsq
    simp_rw [linPhaseCLM_apply, mul_pow, ← Finset.mul_sum]
    simp_rw [real_inner_comm θ] at *
    rw [hsq]; push_cast; ring
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [hg] at h
  rw [rytovContrast, firstRytovPhase, show Δ (linPhase (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) θ) x +
      2 * Complex.I * k * fderiv ℝ (linPhase (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) θ) x θ =
      2 * Complex.I * k * (Complex.I * k * ((η₀ / 2 : ℝ) : ℂ)) by linear_combination h]
  field_simp
  push_cast
  rw [Complex.I_sq]
  ring

theorem sqrt_one_add_bounds {η₀ : ℝ} (h0 : 0 ≤ η₀) (h1 : η₀ ≤ 1) :
    |Real.sqrt (1 + η₀) - 1 - η₀ / 2| ≤ η₀ ^ 2 / 8 := by
  have hup : Real.sqrt (1 + η₀) ≤ 1 + η₀ / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg η₀]
  have hlo : 1 + η₀ / 2 - η₀ ^ 2 / 8 ≤ Real.sqrt (1 + η₀) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg η₀, mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0,
      mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0)]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg η₀]

theorem norm_cexp_I_sub_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ ≤ |α - β| := by
  have h : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Large-phase witness.** Homogeneous medium of contrast `0 ≤ η₀ ≤ 1`, unit `θ`, `k, t ≥ 0`,
observation point `x = t θ`. The exact field `u = u_inc exp φ_ex` versus the first Rytov field
`u_R = u_inc exp φ₁` and the first Born field `u_B = u_inc (1 + φ₁)`:
`|u - u_R| ≤ k t η₀² / 8` and `|u - u_B| ≥ k t η₀ / 2 - 1`. -/
theorem rytov_vs_born_witness {k t η₀ : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (h0 : 0 ≤ η₀)
    (h1 : η₀ ≤ 1) {θ : R3} (hθ : ‖θ‖ = 1) :
    ‖rytovField k θ (exactPhase k η₀ θ) (t • θ) -
        rytovField k θ (firstRytovPhase k η₀ θ) (t • θ)‖ ≤ k * t * η₀ ^ 2 / 8 ∧
      k * t * η₀ / 2 - 1 ≤
        ‖rytovField k θ (exactPhase k η₀ θ) (t • θ) -
          planeWaveFun k θ (t • θ) * (1 + firstRytovPhase k η₀ θ (t • θ))‖ := by
  have hin : (⟪t • θ, θ⟫ : ℝ) = t := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hθ]; ring
  set α := k * (Real.sqrt (1 + η₀) - 1) * t
  set β := k * (η₀ / 2) * t
  have hex : exactPhase k η₀ θ (t • θ) = Complex.I * (α : ℂ) := by
    rw [exactPhase, linPhase, hin]; simp only [α]; push_cast; ring
  have hfr : firstRytovPhase k η₀ θ (t • θ) = Complex.I * (β : ℂ) := by
    rw [firstRytovPhase, linPhase, hin]; simp only [β]; push_cast; ring
  have hpw : ‖planeWaveFun k θ (t • θ)‖ = 1 := norm_planeWaveFun k θ _
  refine ⟨?_, ?_⟩
  · rw [rytovField, rytovField, hex, hfr, ← mul_sub, norm_mul, hpw, one_mul]
    refine (norm_cexp_I_sub_le α β).trans ?_
    have hab : α - β = k * t * (Real.sqrt (1 + η₀) - 1 - η₀ / 2) := by
      simp only [α, β]; ring
    rw [hab, abs_mul, abs_of_nonneg (mul_nonneg hk ht)]
    calc k * t * |Real.sqrt (1 + η₀) - 1 - η₀ / 2| ≤ k * t * (η₀ ^ 2 / 8) := by
          gcongr; exact sqrt_one_add_bounds h0 h1
      _ = k * t * η₀ ^ 2 / 8 := by ring
  · rw [rytovField, hex, hfr, ← mul_sub, norm_mul, hpw, one_mul]
    have hβ : β ≤ ‖1 + Complex.I * (β : ℂ)‖ := by
      have := Complex.abs_im_le_norm (1 + Complex.I * (β : ℂ))
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at this
      exact (le_abs_self β).trans this
    have hnorm : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
    have htri := norm_sub_norm_le (1 + Complex.I * (β : ℂ)) (Complex.exp (Complex.I * (α : ℂ)))
    rw [norm_sub_rev] at htri
    have hβ' : β = k * t * η₀ / 2 := by simp only [β]; ring
    rw [hnorm] at htri
    linarith

/-- **Rytov–Born separation.** For every wavenumber `k > 0`, unit `θ` and every `ε, M > 0`
there are a contrast `η₀ ∈ (0, 1]` and a depth `t > 0` such that at `x = t θ` the first Rytov
field is within `ε` of the exact homogeneous-medium field while the first Born field is off by
at least `M`. -/
theorem rytov_separates_born {k : ℝ} (hk : 0 < k) {θ : R3} (hθ : ‖θ‖ = 1) {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) :
    ∃ η₀ t : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < t ∧
      ‖rytovField k θ (exactPhase k η₀ θ) (t • θ) -
          rytovField k θ (firstRytovPhase k η₀ θ) (t • θ)‖ ≤ ε ∧
        M ≤ ‖rytovField k θ (exactPhase k η₀ θ) (t • θ) -
          planeWaveFun k θ (t • θ) * (1 + firstRytovPhase k η₀ θ (t • θ))‖ := by
  set η₀ := min 1 (4 * ε / (M + 1))
  have hpos : 0 < 4 * ε / (M + 1) := by positivity
  have hη0 : 0 < η₀ := lt_min one_pos hpos
  have hη1 : η₀ ≤ 1 := min_le_left _ _
  have hηε : η₀ ≤ 4 * ε / (M + 1) := min_le_right _ _
  set t := 2 * (M + 1) / (k * η₀)
  have ht : 0 < t := by positivity
  have hkt : k * t * η₀ = 2 * (M + 1) := by
    simp only [t]; field_simp
  obtain ⟨hR, hB⟩ := rytov_vs_born_witness hk.le ht.le hη0.le hη1 hθ
  refine ⟨η₀, t, hη0, hη1, ht, hR.trans ?_, le_trans ?_ hB⟩
  · rw [show k * t * η₀ ^ 2 / 8 = (k * t * η₀) * η₀ / 8 by ring, hkt]
    rw [le_div_iff₀ (by linarith)] at hηε
    nlinarith
  · rw [show k * t * η₀ / 2 = (k * t * η₀) / 2 by ring, hkt]
    linarith

end Witness

end MathlibExt.Analysis.Scattering.RytovPhaseUnwrappingTomography
