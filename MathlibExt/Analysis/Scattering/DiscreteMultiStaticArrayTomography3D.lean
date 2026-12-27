/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D

/-!
# Discrete Multistatic Array Tomography in 3D

Track E, rung E5. Works on the literal 3D outgoing Helmholtz Lippmann–Schwinger equation
`u = u₀ᵈ + V_{k,X}(η) u` of `HelmholtzVolumeScattering` (`u₀ᵈ(x) = exp (i k ⟨x, d⟩)`) on a
bounded scatterer `X ⊆ closedBall 0 R`, with far-field pattern
`A_∞(ω, d) = farFieldAmplitude3D k η u_d ω = (k² / 4π) ∫_X e^{-i k ⟨y, ω⟩} η u_d`.
Throughout `q₀ = k² √(R / 2π) ‖η‖₂ < 1` (the explicit Neumann radius), so `‖V‖ ≤ q₀ < 1` and the
total field `u_d` is the unique Neumann solution (`totalField3D`).

## Main results

1. `multistaticMatrix k hR hXsub η hq ω θ : Matrix (Fin M) (Fin N) ℂ`,
   `K_ij = A_∞(ω_i, θ_j)` (receiver directions `ω`, transmitter directions `θ`).
2. `multistaticMatrix_transpose`: **reciprocity** `K(ω, θ)ᵀ = K(-θ, -ω)`, and
   `multistaticMatrix_aligned_isSymm`: the aligned array `K(-θ, θ)` (receiver `i` looks back
   along transmitter `i`) is a **symmetric** matrix. The literal square array `K(θ, θ)` is the
   transpose of `K(-θ, -θ)`; reciprocity alone does not make it symmetric.
3. `multistaticMatrix_eq_born_add_remainder`, `norm_multistaticRemainder_le`,
   `sum_norm_sq_multistaticRemainder_le`, `sum_norm_sq_remainder_mulVec_le`:
   `K = K₁ + R` with `K₁` the first-Born matrix (linear in `η`) and the explicit entrywise,
   Frobenius and operator (`ℓ²→ℓ²`) remainder bounds
   `|R_ij| ≤ ρ := (k² / 4π) √vol(X) ‖η‖₂ q₀ / (1 - q₀)`, `Σ |R_ij|² ≤ M N ρ²`,
   `‖R v‖² ≤ M N ρ² ‖v‖²`. Since `q₀ ∝ ‖η‖₂`, `ρ = O(‖η‖₂²)`.
4. `tikhonovCLM`, `norm_tikhonovCLM_le`, `norm_tikhonov_sub_le_of_source`: regularized
   (Tikhonov) pseudoinverse `R_α = A† (A A† + α)⁻¹` of any bounded operator `A` into a
   finite-dimensional data space: it solves the normal equation `(A†A + α) R_α y = A† y`,
   `‖R_α‖ ≤ 1 / (2√α)`, and under the source condition `x = A† w`,
   `‖R_α y^δ - x‖ ≤ √α ‖w‖ / 2 + ‖y^δ - A x‖ / (2√α)`.
5. `bornArrayCLM`, `multistatic_tikhonov_error_le`: the first-Born multistatic map
   `η ↦ K₁(η)` as a bounded operator `SupportedL2 X → ℓ²(Fin M × Fin N)`; inverting the
   **full nonlinear noisy** multistatic data `K^δ` (`‖K^δ - K‖_F ≤ δ`) by `R_α` gives
   `‖R_α K^δ - η‖ ≤ √α ‖w‖ / 2 + (δ + √(M N) ρ) / (2√α)`: the multiple-scattering remainder
   enters as an explicit model error.
6. `QuadratureMesh`, `norm_quadrature_sub_integral_le`, `tendsto_quadrature_integral`:
   discrete-to-continuous convergence for any finite measure `σ` on `ℝ³` (e.g. surface measure
   on `S²`) and any partition into measurable cells of radius `≤ h` around the array nodes
   (**explicit mesh assumption**): `|Σ_j σ(P_j) f(θ_j) - ∫ f dσ| ≤ L h σ(ℝ³)` for `L`-Lipschitz
   `f`, hence convergence as `h_N → 0`.
7. `dist_farField_transmitter_le`, `dist_farField_receiver_le`: the far-field kernel is
   Lipschitz in the transmitter and receiver direction with explicit constants, so
   `tendsto_discrete_farFieldOperator`: the discrete array response
   `Σ_j σ(P_j) A_∞(ω, θ_j) g(θ_j)` converges to the continuum far-field operator
   `∫ A_∞(ω, θ) g(θ) dσ(θ)` as the mesh `h_N → 0`, for every bounded Lipschitz density `g`.
8. `exists_ball_multistatic_witness`: non-vacuity on `closedBall 0 1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ComplexConjugate RealInnerProductSpace Matrix

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D
open ContinuousLinearMap

/-- Shortcut instance: instance search for `InnerProductSpace ℂ (SupportedL2 X hX)` otherwise
tries unrelated `Lp`-structure instances first, which is slow inside one declaration. -/
local instance instInnerProductSpaceSupportedL2 {X : Set R3} {hX : MeasurableSet X} :
    InnerProductSpace ℂ (SupportedL2 X hX) :=
  Submodule.innerProductSpace _

/-! ### Section 1: Neumann total fields and the multistatic matrix -/

section TotalField

variable (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- The explicit Neumann ratio `q₀ = k² √(R / 2π) ‖η‖₂`, an upper bound for `‖V_{k,X}(η)‖`. -/
def neumannRatio (k R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖

theorem neumannRatio_nonneg (R : ℝ) (η : SupportedL2 X hX) : 0 ≤ neumannRatio k R η := by
  unfold neumannRatio; positivity

theorem norm_volumeOp_le_neumannRatio (η : SupportedL2 X hX) :
    ‖helmholtzVolumeOp k hX hR hXsub η‖ ≤ neumannRatio k R η :=
  norm_helmholtzVolumeOp_le k hX hR hXsub η

theorem norm_volumeOp_lt_one {η : SupportedL2 X hX} (hq : neumannRatio k R η < 1) :
    ‖helmholtzVolumeOp k hX hR hXsub η‖ < 1 :=
  (norm_volumeOp_le_neumannRatio k hR hXsub η).trans_lt hq

/-- The Neumann total field `u_d = (1 - V)⁻¹ u₀ᵈ` for incidence direction `d`. -/
def totalField3D (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) (d : R3) : LInfR3 X :=
  (↑(Units.oneSub (helmholtzVolumeOp k hX hR hXsub η) (norm_volumeOp_lt_one k hR hXsub hq))⁻¹ :
    LInfR3 X →L[ℂ] LInfR3 X) (incidentPlaneWave k d X)

theorem totalField3D_eq (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) (d : R3) :
    totalField3D k hR hXsub η hq d =
      incidentPlaneWave k d X +
        helmholtzVolumeOp k hX hR hXsub η (totalField3D k hR hXsub η hq d) := by
  set V := helmholtzVolumeOp k hX hR hXsub η
  set W := Units.oneSub V (norm_volumeOp_lt_one k hR hXsub hq)
  have hW : (W : LInfR3 X →L[ℂ] LInfR3 X) = 1 - V := Units.val_oneSub V _
  have h1 : (1 - V) ((↑W⁻¹ : LInfR3 X →L[ℂ] LInfR3 X) (incidentPlaneWave k d X)) =
      incidentPlaneWave k d X := by
    rw [← hW, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  rw [sub_apply, one_apply_eq_self] at h1
  change (↑W⁻¹ : LInfR3 X →L[ℂ] LInfR3 X) (incidentPlaneWave k d X) = _
  conv_lhs => rw [← sub_add_cancel ((↑W⁻¹ : LInfR3 X →L[ℂ] LInfR3 X)
    (incidentPlaneWave k d X)) (V ((↑W⁻¹ : LInfR3 X →L[ℂ] LInfR3 X)
      (incidentPlaneWave k d X))), h1]
  rfl

/-- A priori bound for any solution of `u = f + V u` with `‖V‖ ≤ q < 1`: `‖u‖ ≤ ‖f‖ / (1 - q)`. -/
theorem norm_le_of_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E →L[ℂ] E} {q : ℝ} (hV : ‖V‖ ≤ q) (hq : q < 1) {u f : E} (hu : u = f + V u) :
    ‖u‖ ≤ ‖f‖ / (1 - q) := by
  have h1 : ‖u‖ ≤ ‖f‖ + q * ‖u‖ := by
    calc ‖u‖ = ‖f + V u‖ := by rw [← hu]
      _ ≤ ‖f‖ + ‖V u‖ := norm_add_le _ _
      _ ≤ ‖f‖ + q * ‖u‖ := by
        gcongr
        exact (V.le_opNorm u).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg u))
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem norm_totalField3D_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) (d : R3) :
    ‖totalField3D k hR hXsub η hq d‖ ≤ 1 / (1 - neumannRatio k R η) :=
  (norm_le_of_fixedPoint (norm_volumeOp_le_neumannRatio k hR hXsub η) hq
    (totalField3D_eq k hR hXsub η hq d)).trans
    (div_le_div_of_nonneg_right (norm_incidentPlaneWave_le_one k d X)
      (by linarith))

/-- Scattered part `u_d - u₀ᵈ = V u_d` is `O(q₀)`: `‖u_d - u₀ᵈ‖ ≤ q₀ / (1 - q₀)`. -/
theorem norm_totalField3D_sub_incident_le (η : SupportedL2 X hX)
    (hq : neumannRatio k R η < 1) (d : R3) :
    ‖totalField3D k hR hXsub η hq d - incidentPlaneWave k d X‖ ≤
      neumannRatio k R η / (1 - neumannRatio k R η) := by
  have heq : totalField3D k hR hXsub η hq d - incidentPlaneWave k d X =
      helmholtzVolumeOp k hX hR hXsub η (totalField3D k hR hXsub η hq d) := by
    conv_lhs => rw [totalField3D_eq k hR hXsub η hq d]
    abel
  rw [heq]
  calc ‖helmholtzVolumeOp k hX hR hXsub η (totalField3D k hR hXsub η hq d)‖
      ≤ neumannRatio k R η * (1 / (1 - neumannRatio k R η)) :=
        ((helmholtzVolumeOp k hX hR hXsub η).le_opNorm _).trans
          (mul_le_mul (norm_volumeOp_le_neumannRatio k hR hXsub η)
            (norm_totalField3D_le k hR hXsub η hq d) (norm_nonneg _)
            (neumannRatio_nonneg k R η))
    _ = neumannRatio k R η / (1 - neumannRatio k R η) := by ring

end TotalField

/-! ### Section 2: Multistatic matrix, reciprocity and the Born split -/

section Multistatic

variable (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- **Multistatic response matrix** `K_ij = A_∞(ω_i, θ_j)`: receiver direction `ω_i`,
transmitter (incidence) direction `θ_j`, nonlinear (all-order) total field. -/
def multistaticMatrix (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) {M N : ℕ}
    (ω : Fin M → R3) (θ : Fin N → R3) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j => farFieldAmplitude3D k η (totalField3D k hR hXsub η hq (θ j)) (ω i)

/-- **First-Born multistatic matrix**
`(K₁)_ij = (k² / 4π) ∫_X e^{-i k ⟨y, ω_i⟩} η e^{i k ⟨y, θ_j⟩}`, linear in `η`. -/
def bornMatrix (η : SupportedL2 X hX) {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j => farFieldAmplitude3D k η (incidentPlaneWave k (θ j) X) (ω i)

/-- **Multiple-scattering remainder** `R = K - K₁`. -/
def multistaticRemainder (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) {M N : ℕ}
    (ω : Fin M → R3) (θ : Fin N → R3) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j => farFieldAmplitude3D k η
    (totalField3D k hR hXsub η hq (θ j) - incidentPlaneWave k (θ j) X) (ω i)

/-- **Reciprocity of the multistatic matrix:** `K(ω, θ)ᵀ = K(-θ, -ω)`, i.e.
`A_∞(ω_j, θ_i) = A_∞(-θ_i, -ω_j)`. -/
theorem multistaticMatrix_transpose (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    (multistaticMatrix k hR hXsub η hq ω θ)ᵀ =
      multistaticMatrix k hR hXsub η hq (fun j => -θ j) (fun i => -ω i) := by
  ext i j
  simp only [Matrix.transpose_apply, multistaticMatrix, Matrix.of_apply]
  exact farField_reciprocity k hR hXsub η (totalField3D_eq k hR hXsub η hq (θ i))
    (by simpa using totalField3D_eq k hR hXsub η hq (-ω j))

/-- **Aligned array symmetry:** with receiver `i` looking back along transmitter `i`
(`ω_i = -θ_i`), the multistatic matrix is symmetric, `K_ij = K_ji`. -/
theorem multistaticMatrix_aligned_isSymm (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {N : ℕ} (θ : Fin N → R3) :
    (multistaticMatrix k hR hXsub η hq (fun i => -θ i) θ).IsSymm := by
  unfold Matrix.IsSymm
  rw [multistaticMatrix_transpose]
  simp only [neg_neg]

include hXsub in
/-- Far-field amplitude as a function of the field is additive (via the reciprocity pairing). -/
theorem farFieldAmplitude3D_sub (η : SupportedL2 X hX) (u v : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k η u ω - farFieldAmplitude3D k η v ω =
      farFieldAmplitude3D k η (u - v) ω := by
  rw [farFieldAmplitude3D_eq_recipPairing, farFieldAmplitude3D_eq_recipPairing,
    farFieldAmplitude3D_eq_recipPairing, recipPairing_comm η _ (u - v),
    recipPairing_sub_left hXsub, recipPairing_comm η u, recipPairing_comm η v, mul_sub]

/-- `K = K₁ + R`. -/
theorem multistaticMatrix_eq_born_add_remainder (η : SupportedL2 X hX)
    (hq : neumannRatio k R η < 1) {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    multistaticMatrix k hR hXsub η hq ω θ =
      bornMatrix k η ω θ + multistaticRemainder k hR hXsub η hq ω θ := by
  ext i j
  simp only [multistaticMatrix, bornMatrix, multistaticRemainder, Matrix.add_apply,
    Matrix.of_apply]
  rw [← farFieldAmplitude3D_sub k hXsub]
  ring

theorem norm_exp_neg_I_mul_inner (k : ℝ) (y ω : R3) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
  rw [← planeWaveFun_neg_dir, norm_planeWaveFun]

include hXsub in
/-- Explicit far-field bound `|A_∞(ω; η, w)| ≤ (k² / 4π) √vol(X) ‖η‖₂ ‖w‖_∞`. -/
theorem norm_farFieldAmplitude3D_le (η : SupportedL2 X hX) (w : LInfR3 X) (ω : R3) :
    ‖farFieldAmplitude3D k η w ω‖ ≤
      k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ * ‖w‖ := by
  have hXfin : volume X ≠ ⊤ := volume_lt_top_of_subset_closedBall hXsub
  obtain ⟨hint, hbd⟩ := integrable_eta_mul_u_X hXfin η w
  unfold farFieldAmplitude3D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hI : ‖∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((η : L2R 3) y * w y)‖ ≤ ∫ y in X, ‖(η : L2R 3) y * w y‖ := by
    refine norm_integral_le_of_norm_le hint.norm (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_exp_neg_I_mul_inner, one_mul]
  calc k ^ 2 / (4 * Real.pi) * ‖∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((η : L2R 3) y * w y)‖
      ≤ k ^ 2 / (4 * Real.pi) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hI.trans hbd) (by positivity)
    _ = _ := by ring

/-- The explicit multiple-scattering scale
`ρ = (k² / 4π) √vol(X) ‖η‖₂ q₀ / (1 - q₀)`, `q₀ = k² √(R / 2π) ‖η‖₂`. -/
def remainderScale (k R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ *
    (neumannRatio k R η / (1 - neumannRatio k R η))

theorem remainderScale_nonneg (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) :
    0 ≤ remainderScale k R η := by
  unfold remainderScale
  have := neumannRatio_nonneg k R η
  have : 0 < 1 - neumannRatio k R η := by linarith
  positivity

/-- **Entrywise remainder bound** `|R_ij| ≤ ρ`. -/
theorem norm_multistaticRemainder_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) (i : Fin M) (j : Fin N) :
    ‖multistaticRemainder k hR hXsub η hq ω θ i j‖ ≤ remainderScale k R η := by
  simp only [multistaticRemainder, Matrix.of_apply]
  refine (norm_farFieldAmplitude3D_le k hXsub η _ _).trans ?_
  unfold remainderScale
  exact mul_le_mul_of_nonneg_left (norm_totalField3D_sub_incident_le k hR hXsub η hq (θ j))
    (by positivity)

/-- **Frobenius remainder bound** `Σ_ij |R_ij|² ≤ M N ρ²`. -/
theorem sum_norm_sq_multistaticRemainder_le (η : SupportedL2 X hX)
    (hq : neumannRatio k R η < 1) {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    ∑ i, ∑ j, ‖multistaticRemainder k hR hXsub η hq ω θ i j‖ ^ 2 ≤
      (M * N : ℝ) * remainderScale k R η ^ 2 := by
  have h : ∀ i j, ‖multistaticRemainder k hR hXsub η hq ω θ i j‖ ^ 2 ≤
      remainderScale k R η ^ 2 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_multistaticRemainder_le k hR hXsub η hq ω θ i j) 2
  calc ∑ i, ∑ j, ‖multistaticRemainder k hR hXsub η hq ω θ i j‖ ^ 2
      ≤ ∑ _i : Fin M, ∑ _j : Fin N, remainderScale k R η ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (M * N : ℝ) * remainderScale k R η ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Generic `ℓ²` operator bound from a Frobenius bound (Cauchy–Schwarz row by row). -/
theorem sum_norm_sq_mulVec_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (v : Fin N → ℂ) :
    ∑ i, ‖A.mulVec v i‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖A.mulVec v i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  calc ‖A.mulVec v i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **Operator (`ℓ² → ℓ²`) remainder bound** `‖R v‖² ≤ M N ρ² ‖v‖²`. -/
theorem sum_norm_sq_remainder_mulVec_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) (v : Fin N → ℂ) :
    ∑ i, ‖(multistaticRemainder k hR hXsub η hq ω θ).mulVec v i‖ ^ 2 ≤
      (M * N : ℝ) * remainderScale k R η ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
  (sum_norm_sq_mulVec_le _ v).trans (mul_le_mul_of_nonneg_right
    (sum_norm_sq_multistaticRemainder_le k hR hXsub η hq ω θ)
    (Finset.sum_nonneg fun _ _ => by positivity))

end Multistatic

/-! ### Section 3: Tikhonov-regularized pseudoinverse into a finite-dimensional data space -/

section Tikhonov

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem re_inner_self_eq_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq x

/-- Normal operator `A† A + α` on the unknown space. -/
def normalOp (A : H →L[ℂ] F) (α : ℝ) : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint A).comp A + (α : ℂ) • ContinuousLinearMap.id ℂ H

/-- Shifted Gram operator `A A† + α` on the data space. -/
def gramShift (A : H →L[ℂ] F) (α : ℝ) : F →L[ℂ] F :=
  A.comp (ContinuousLinearMap.adjoint A) + (α : ℂ) • ContinuousLinearMap.id ℂ F

theorem normalOp_apply (A : H →L[ℂ] F) (α : ℝ) (z : H) :
    normalOp A α z = ContinuousLinearMap.adjoint A (A z) + (α : ℂ) • z := rfl

theorem gramShift_apply (A : H →L[ℂ] F) (α : ℝ) (w : F) :
    gramShift A α w = A (ContinuousLinearMap.adjoint A w) + (α : ℂ) • w := rfl

/-- **Basic Tikhonov estimate:** any solution of the normal equation `(A† A + α) z = A† y`
satisfies `‖A z‖² + α ‖z‖² ≤ ‖A z‖ ‖y‖`, hence `‖z‖ ≤ ‖y‖ / (2 √α)`. -/
theorem norm_le_of_normalOp_eq (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) {z : H} {y : F}
    (h : normalOp A α z = ContinuousLinearMap.adjoint A y) :
    ‖z‖ ≤ ‖y‖ / (2 * Real.sqrt α) := by
  have hinner : (inner ℂ z (normalOp A α z)) = inner ℂ z (ContinuousLinearMap.adjoint A y) := by
    rw [h]
  rw [normalOp_apply, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right] at hinner
  have hre := congrArg Complex.re hinner
  rw [Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_sq, re_inner_self_eq_sq] at hre
  have hcs : (inner ℂ (A z) y).re ≤ ‖A z‖ * ‖y‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hkey : 4 * α * ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y‖ - 2 * ‖A z‖)]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [le_div_iff₀ (by positivity)]
  have hsq : (‖z‖ * (2 * Real.sqrt α)) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

theorem eq_zero_of_normalOp_eq_zero (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) {z : H}
    (h : normalOp A α z = 0) : z = 0 := by
  have := norm_le_of_normalOp_eq A hα (y := 0) (by rw [h, map_zero])
  rw [norm_zero, zero_div] at this
  exact norm_le_zero_iff.mp this

theorem gramShift_injective (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) :
    Function.Injective (gramShift A α) := by
  intro w w' hw
  rw [← sub_eq_zero]
  set z := w - w'
  have hz : gramShift A α z = 0 := by rw [map_sub, hw, sub_self]
  have hinner : inner ℂ z (gramShift A α z) = 0 := by rw [hz, inner_zero_right]
  rw [gramShift_apply, inner_add_right, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left] at hinner
  have hre := congrArg Complex.re hinner
  rw [Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_sq, re_inner_self_eq_sq,
    Complex.zero_re] at hre
  have h0 : ‖z‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint A z‖, sq_nonneg ‖z‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

variable [FiniteDimensional ℂ F]

/-- `A A† + α` as a linear equivalence of the finite-dimensional data space. -/
def gramShiftEquiv (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) : F ≃ₗ[ℂ] F :=
  LinearEquiv.ofInjectiveEndo ((gramShift A α : F →L[ℂ] F) : F →ₗ[ℂ] F)
    (gramShift_injective A hα)

/-- **Tikhonov-regularized pseudoinverse** `R_α = A† (A A† + α)⁻¹ : F →L[ℂ] H`. -/
def tikhonovCLM (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) : F →L[ℂ] H :=
  (ContinuousLinearMap.adjoint A).comp
    (LinearMap.toContinuousLinearMap ((gramShiftEquiv A hα).symm : F →ₗ[ℂ] F))

/-- `R_α y` solves the Tikhonov normal equation `(A† A + α) R_α y = A† y`. -/
theorem normalOp_tikhonovCLM (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) (y : F) :
    normalOp A α (tikhonovCLM A hα y) = ContinuousLinearMap.adjoint A y := by
  set w := (gramShiftEquiv A hα).symm y
  have hw : gramShift A α w = y := (gramShiftEquiv A hα).apply_symm_apply y
  have ht : tikhonovCLM A hα y = ContinuousLinearMap.adjoint A w := rfl
  rw [ht, normalOp_apply, ← map_smul, ← map_add, ← gramShift_apply, hw]

/-- **Noise amplification of the regularized pseudoinverse:** `‖R_α y‖ ≤ ‖y‖ / (2 √α)`. -/
theorem norm_tikhonovCLM_apply_le (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) (y : F) :
    ‖tikhonovCLM A hα y‖ ≤ ‖y‖ / (2 * Real.sqrt α) :=
  norm_le_of_normalOp_eq A hα (normalOp_tikhonovCLM A hα y)

theorem norm_tikhonovCLM_le (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) :
    ‖tikhonovCLM A hα‖ ≤ 1 / (2 * Real.sqrt α) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [one_div_mul_eq_div]
  exact norm_tikhonovCLM_apply_le A hα y

/-- **Exact Tikhonov bias under the source condition** `x = A† w`:
`R_α (A x) - x = -α R_α w`. -/
theorem tikhonovCLM_apply_sub_of_source (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) {x : H} {w : F}
    (hx : x = ContinuousLinearMap.adjoint A w) :
    tikhonovCLM A hα (A x) - x = -((α : ℂ) • tikhonovCLM A hα w) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  apply eq_zero_of_normalOp_eq_zero A hα
  rw [map_add, map_sub, map_smul, normalOp_tikhonovCLM, normalOp_tikhonovCLM, normalOp_apply,
    ← hx]
  abel

/-- **Tikhonov stability with source condition:** if `x = A† w` and `‖y^δ - A x‖ ≤ δ`, then
`‖R_α y^δ - x‖ ≤ √α ‖w‖ / 2 + δ / (2 √α)`. -/
theorem norm_tikhonov_sub_le_of_source (A : H →L[ℂ] F) {α : ℝ} (hα : 0 < α) {x : H} {w : F}
    (hx : x = ContinuousLinearMap.adjoint A w) {yδ : F} {δ : ℝ} (hδ : ‖yδ - A x‖ ≤ δ) :
    ‖tikhonovCLM A hα yδ - x‖ ≤ Real.sqrt α * ‖w‖ / 2 + δ / (2 * Real.sqrt α) := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsplit : tikhonovCLM A hα yδ - x =
      tikhonovCLM A hα (yδ - A x) + (tikhonovCLM A hα (A x) - x) := by
    rw [map_sub]; abel
  rw [hsplit, tikhonovCLM_apply_sub_of_source A hα hx, ← sub_eq_add_neg]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖tikhonovCLM A hα (yδ - A x)‖ ≤ δ / (2 * Real.sqrt α) :=
    (norm_tikhonovCLM_apply_le A hα _).trans
      (div_le_div_of_nonneg_right hδ (by positivity))
  have h2 : ‖(α : ℂ) • tikhonovCLM A hα w‖ ≤ Real.sqrt α * ‖w‖ / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    calc α * ‖tikhonovCLM A hα w‖ ≤ α * (‖w‖ / (2 * Real.sqrt α)) :=
          mul_le_mul_of_nonneg_left (norm_tikhonovCLM_apply_le A hα w) hα.le
      _ = α / Real.sqrt α * ‖w‖ / 2 := by ring
      _ = Real.sqrt α * ‖w‖ / 2 := by rw [Real.div_sqrt]
  linarith

/-- **A priori parameter choice `α = δ`:** `‖R_δ y^δ - x‖ ≤ √δ (‖w‖ + 1) / 2`. -/
theorem norm_tikhonov_sub_le_sqrt (A : H →L[ℂ] F) {δ : ℝ} (hδ : 0 < δ) {x : H} {w : F}
    (hx : x = ContinuousLinearMap.adjoint A w) {yδ : F} (hyδ : ‖yδ - A x‖ ≤ δ) :
    ‖tikhonovCLM A hδ yδ - x‖ ≤ Real.sqrt δ * (‖w‖ + 1) / 2 := by
  refine (norm_tikhonov_sub_le_of_source A hδ hx hyδ).trans (le_of_eq ?_)
  have : δ / (2 * Real.sqrt δ) = δ / Real.sqrt δ / 2 := by ring
  rw [this, Real.div_sqrt]
  ring

end Tikhonov

/-! ### Section 4: The Born multistatic map and Tikhonov inversion of nonlinear array data -/

section BornArray

variable (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- A multistatic matrix as a vector of `ℓ²(Fin M × Fin N)`, so that `‖·‖` is the Frobenius norm. -/
def arrayVec {M N : ℕ} (K : Matrix (Fin M) (Fin N) ℂ) : EuclideanSpace ℂ (Fin M × Fin N) :=
  WithLp.toLp 2 fun p => K p.1 p.2

theorem arrayVec_sub {M N : ℕ} (K L : Matrix (Fin M) (Fin N) ℂ) :
    arrayVec (K - L) = arrayVec K - arrayVec L := rfl

theorem arrayVec_add {M N : ℕ} (K L : Matrix (Fin M) (Fin N) ℂ) :
    arrayVec (K + L) = arrayVec K + arrayVec L := rfl

/-- `‖arrayVec K‖² = Σ_ij |K_ij|²` (squared Frobenius norm). -/
theorem norm_arrayVec_sq {M N : ℕ} (K : Matrix (Fin M) (Fin N) ℂ) :
    ‖arrayVec K‖ ^ 2 = ∑ i, ∑ j, ‖K i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- **Frobenius remainder bound** `‖R‖_F ≤ √(M N) ρ`. -/
theorem norm_arrayVec_multistaticRemainder_le (η : SupportedL2 X hX)
    (hq : neumannRatio k R η < 1) {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    ‖arrayVec (multistaticRemainder k hR hXsub η hq ω θ)‖ ≤
      Real.sqrt (M * N) * remainderScale k R η := by
  have hρ := remainderScale_nonneg k η hq
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hρ, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_arrayVec_sq]
  exact sum_norm_sq_multistaticRemainder_le k hR hXsub η hq ω θ

include hXsub in
theorem integrable_farField_integrand (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    Integrable (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((η : L2R 3) y * u y)) ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ := volume_lt_top_of_subset_closedBall hXsub
  have hfun : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) =
      planeWaveFun k (-ω) := funext fun y => (planeWaveFun_neg_dir k ω y).symm
  refine (integrable_eta_mul_u_X hXfin η u).1.bdd_mul (c := 1) ?_
    (Eventually.of_forall fun y => (norm_exp_neg_I_mul_inner k y ω).le)
  rw [hfun]
  exact (continuous_planeWaveFun k (-ω)).aestronglyMeasurable

include hXsub in
theorem farFieldAmplitude3D_add_eta (η₁ η₂ : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k (η₁ + η₂) u ω =
      farFieldAmplitude3D k η₁ u ω + farFieldAmplitude3D k η₂ u ω := by
  unfold farFieldAmplitude3D
  rw [← mul_add, ← integral_add (integrable_farField_integrand k hXsub η₁ u ω)
    (integrable_farField_integrand k hXsub η₂ u ω)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3))] with y hy
  change _ * ((((η₁ : L2R 3) + (η₂ : L2R 3)) : L2R 3) y * u y) = _
  rw [hy, Pi.add_apply]
  ring

theorem farFieldAmplitude3D_smul_eta (c : ℂ) (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k (c • η) u ω = c * farFieldAmplitude3D k η u ω := by
  unfold farFieldAmplitude3D
  rw [mul_left_comm c, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
  change _ * (((c • (η : L2R 3)) : L2R 3) y * u y) = _
  rw [hy, Pi.smul_apply, smul_eq_mul]
  ring

include hXsub in
/-- The first-Born multistatic map `η ↦ K₁(η)` as a linear map into `ℓ²(Fin M × Fin N)`. -/
def bornArrayLin {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    SupportedL2 X hX →ₗ[ℂ] EuclideanSpace ℂ (Fin M × Fin N) where
  toFun η := arrayVec (bornMatrix k η ω θ)
  map_add' η₁ η₂ := by
    ext p
    simp only [arrayVec, bornMatrix, Matrix.of_apply, PiLp.toLp_apply, PiLp.add_apply]
    exact farFieldAmplitude3D_add_eta k hXsub η₁ η₂ _ _
  map_smul' c η := by
    ext p
    simp only [arrayVec, bornMatrix, Matrix.of_apply, PiLp.toLp_apply, PiLp.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    exact farFieldAmplitude3D_smul_eta k c η _ _

/-- **Born multistatic operator** `A : SupportedL2 X →L[ℂ] ℓ²(Fin M × Fin N)`,
`‖A η‖ ≤ √(M N) (k² / 4π) √vol(X) ‖η‖₂`. -/
def bornArrayCLM {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) :
    SupportedL2 X hX →L[ℂ] EuclideanSpace ℂ (Fin M × Fin N) :=
  LinearMap.mkContinuous (bornArrayLin k hXsub ω θ)
    (Real.sqrt (M * N) * (k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal)) fun η => by
      change ‖arrayVec (bornMatrix k η ω θ)‖ ≤ _
      have hb : ∀ i j, ‖bornMatrix k η ω θ i j‖ ≤
          k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ := fun i j => by
        simp only [bornMatrix, Matrix.of_apply]
        refine (norm_farFieldAmplitude3D_le k hXsub η _ _).trans ?_
        exact mul_le_of_le_one_right (by positivity) (norm_incidentPlaneWave_le_one k _ X)
      set b := k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖
      have hb0 : 0 ≤ b := by positivity
      have hsum : ∑ i, ∑ j, ‖bornMatrix k η ω θ i j‖ ^ 2 ≤ (M * N : ℝ) * b ^ 2 := by
        calc ∑ i, ∑ j, ‖bornMatrix k η ω θ i j‖ ^ 2
            ≤ ∑ _i : Fin M, ∑ _j : Fin N, b ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
          _ = (M * N : ℝ) * b ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      calc ‖arrayVec (bornMatrix k η ω θ)‖
          = Real.sqrt (‖arrayVec (bornMatrix k η ω θ)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((M * N : ℝ) * b ^ 2) := by
            rw [norm_arrayVec_sq]; exact Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (M * N) * b := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb0]
        _ = _ := by ring

theorem bornArrayCLM_apply {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) (η : SupportedL2 X hX) :
    bornArrayCLM k hXsub ω θ η = arrayVec (bornMatrix k η ω θ) := rfl

/-- **Stable regularized inversion of noisy nonlinear multistatic data.** Let `K^δ` be any
measured matrix with `‖K^δ - K(η)‖_F ≤ δ`, where `K(η)` is the full nonlinear multistatic matrix,
and let `η` satisfy the source condition `η = A† w` for the Born operator `A`. Then the
Tikhonov reconstruction `R_α K^δ` obeys
`‖R_α K^δ - η‖ ≤ √α ‖w‖ / 2 + (δ + √(M N) ρ) / (2 √α)`,
`ρ = (k² / 4π) √vol(X) ‖η‖₂ q₀ / (1 - q₀)` the explicit multiple-scattering scale. -/
theorem multistatic_tikhonov_error_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {M N : ℕ} (ω : Fin M → R3) (θ : Fin N → R3) {w : EuclideanSpace ℂ (Fin M × Fin N)}
    (hsrc : η = ContinuousLinearMap.adjoint (bornArrayCLM k hXsub ω θ) w)
    {Kδ : Matrix (Fin M) (Fin N) ℂ} {δ : ℝ}
    (hδ : ‖arrayVec Kδ - arrayVec (multistaticMatrix k hR hXsub η hq ω θ)‖ ≤ δ)
    {α : ℝ} (hα : 0 < α) :
    ‖tikhonovCLM (bornArrayCLM k hXsub ω θ) hα (arrayVec Kδ) - η‖ ≤
      Real.sqrt α * ‖w‖ / 2 +
        (δ + Real.sqrt (M * N) * remainderScale k R η) / (2 * Real.sqrt α) := by
  refine norm_tikhonov_sub_le_of_source _ hα hsrc ?_
  have hsplit : arrayVec Kδ - bornArrayCLM k hXsub ω θ η =
      (arrayVec Kδ - arrayVec (multistaticMatrix k hR hXsub η hq ω θ)) +
        arrayVec (multistaticRemainder k hR hXsub η hq ω θ) := by
    rw [bornArrayCLM_apply, multistaticMatrix_eq_born_add_remainder, arrayVec_add]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add hδ (norm_arrayVec_multistaticRemainder_le k hR hXsub η hq ω θ))

end BornArray

/-! ### Section 5: Discrete-to-continuous quadrature with an explicit mesh assumption -/

section Quadrature

/-- **Explicit mesh assumption.** A quadrature of mesh `h` for a measure `σ` on `ℝ³`: `n` pairwise
disjoint measurable cells covering `σ`-almost everything, each within distance `h` of its node. -/
structure QuadratureMesh (σ : Measure R3) (n : ℕ) (h : ℝ) where
  /-- Array node (direction) of the `j`-th cell. -/
  node : Fin n → R3
  /-- The `j`-th cell. -/
  cell : Fin n → Set R3
  measurableSet_cell : ∀ j, MeasurableSet (cell j)
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  null_compl : σ (⋃ j, cell j)ᶜ = 0
  mesh : ∀ j, ∀ x ∈ cell j, dist x (node j) ≤ h
  mesh_nonneg : 0 ≤ h

/-- The quadrature sum `Σ_j σ(P_j) f(θ_j)`. -/
def QuadratureMesh.sum {σ : Measure R3} {n : ℕ} {h : ℝ} (Q : QuadratureMesh σ n h)
    (f : R3 → ℂ) : ℂ :=
  ∑ j, (σ.real (Q.cell j) : ℂ) * f (Q.node j)

/-- **Quadrature error:** for `L`-Lipschitz integrable `f`,
`|Σ_j σ(P_j) f(θ_j) - ∫ f dσ| ≤ L h σ(ℝ³)`. -/
theorem norm_quadrature_sub_integral_le {σ : Measure R3} [IsFiniteMeasure σ] {n : ℕ} {h : ℝ}
    (Q : QuadratureMesh σ n h) {f : R3 → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (hint : Integrable f σ) :
    ‖Q.sum f - ∫ x, f x ∂σ‖ ≤ L * h * σ.real Set.univ := by
  have hae : ∀ᵐ x ∂σ, x ∈ ⋃ j, Q.cell j := by
    rw [ae_iff]
    simpa [Set.compl_def] using Q.null_compl
  have hint_eq : ∫ x, f x ∂σ = ∑ j, ∫ x in Q.cell j, f x ∂σ := by
    rw [← integral_iUnion_fintype Q.measurableSet_cell Q.pairwise_disjoint
      (fun j => hint.integrableOn), Measure.restrict_eq_self_of_ae_mem hae]
  have hcell : ∀ j, ‖(σ.real (Q.cell j) : ℂ) * f (Q.node j) - ∫ x in Q.cell j, f x ∂σ‖ ≤
      L * h * σ.real (Q.cell j) := by
    intro j
    have hconst : (σ.real (Q.cell j) : ℂ) * f (Q.node j) = ∫ _ in Q.cell j, f (Q.node j) ∂σ := by
      rw [setIntegral_const, Complex.real_smul]
    rw [hconst, ← integral_sub (integrable_const _) hint.integrableOn]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top σ _) fun x hx => ?_).trans
      (le_of_eq rfl)
    rw [← dist_eq_norm, dist_comm]
    exact (hf x (Q.node j)).trans (mul_le_mul_of_nonneg_left (Q.mesh j x hx) hL)
  have hmeas : ∑ j, σ.real (Q.cell j) ≤ σ.real Set.univ := by
    rw [← measureReal_iUnion_fintype Q.pairwise_disjoint Q.measurableSet_cell]
    exact measureReal_mono (Set.subset_univ _)
  have h0 : 0 ≤ h := Q.mesh_nonneg
  rw [QuadratureMesh.sum, hint_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hcell j).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hmeas (mul_nonneg hL h0)

/-- **Discrete-to-continuous convergence:** for any sequence of quadratures with mesh `h_m → 0`,
`Σ_j σ(P_j) f(θ_j) → ∫ f dσ`. -/
theorem tendsto_quadrature_integral {σ : Measure R3} [IsFiniteMeasure σ] {n : ℕ → ℕ}
    {h : ℕ → ℝ} (Q : ∀ m, QuadratureMesh σ (n m) (h m)) (hh : Tendsto h atTop (𝓝 0))
    {f : R3 → ℂ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
    (hint : Integrable f σ) :
    Tendsto (fun m => (Q m).sum f) atTop (𝓝 (∫ x, f x ∂σ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun m => L * h m * σ.real Set.univ) atTop (𝓝 0) := by
    simpa using (hh.const_mul L).mul_const (σ.real Set.univ)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun m => norm_quadrature_sub_integral_le (Q m) hL hf hint) hlim

end Quadrature

/-! ### Section 6: Lipschitz far-field kernel and convergence of the discrete array operator -/

section FarFieldLipschitz

variable (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem norm_LInf_le_of_ae_bound (u : LInfR3 X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖u x‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

include hXsub in
/-- Plane waves are Lipschitz in the direction on `X ⊆ closedBall 0 R`:
`‖u₀ᵈ - u₀ᵈ'‖_∞ ≤ |k| R ‖d - d'‖`. -/
theorem norm_incidentPlaneWave_sub_le (hXm : MeasurableSet X) (hR : 0 ≤ R) (d d' : R3) :
    ‖incidentPlaneWave k d X - incidentPlaneWave k d' X‖ ≤ |k| * R * ‖d - d'‖ := by
  refine norm_LInf_le_of_ae_bound _ (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (incidentPlaneWave k d X) (incidentPlaneWave k d' X),
    incidentPlaneWave_coeFn k d X, incidentPlaneWave_coeFn k d' X, ae_restrict_mem hXm]
    with x h1 h2 h3 hx
  rw [h1, Pi.sub_apply, h2, h3]
  unfold planeWaveFun
  have e : ∀ v : R3, Complex.I * (k : ℂ) * (⟪x, v⟫ : ℂ) = Complex.I * ((k * ⟪x, v⟫ : ℝ) : ℂ) := by
    intro v; push_cast; ring
  rw [e, e]
  refine (norm_exp_I_mul_sub_le _ _).trans ?_
  rw [← mul_sub, ← inner_sub_right, abs_mul]
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hXsub hx)
  calc |k| * |⟪x, d - d'⟫| ≤ |k| * (‖x‖ * ‖d - d'‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |k| * (R * ‖d - d'‖) := by gcongr
    _ = |k| * R * ‖d - d'‖ := by ring

/-- Total fields are Lipschitz in the incidence direction:
`‖u_d - u_d'‖_∞ ≤ |k| R ‖d - d'‖ / (1 - q₀)`. -/
theorem norm_totalField3D_sub_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    (d d' : R3) :
    ‖totalField3D k hR hXsub η hq d - totalField3D k hR hXsub η hq d'‖ ≤
      |k| * R * ‖d - d'‖ / (1 - neumannRatio k R η) := by
  have hfix : totalField3D k hR hXsub η hq d - totalField3D k hR hXsub η hq d' =
      (incidentPlaneWave k d X - incidentPlaneWave k d' X) +
        helmholtzVolumeOp k hX hR hXsub η
          (totalField3D k hR hXsub η hq d - totalField3D k hR hXsub η hq d') := by
    conv_lhs => rw [totalField3D_eq k hR hXsub η hq d, totalField3D_eq k hR hXsub η hq d']
    rw [map_sub]
    abel
  exact (norm_le_of_fixedPoint (norm_volumeOp_le_neumannRatio k hR hXsub η) hq hfix).trans
    (div_le_div_of_nonneg_right (norm_incidentPlaneWave_sub_le k hXsub hX hR.le d d')
      (by linarith))

include hXsub in
/-- `|∫_X η f g| ≤ √vol(X) ‖η‖₂ ‖f‖_∞ ‖g‖_∞`. -/
theorem norm_recipPairing_le (η : SupportedL2 X hX) (f g : LInfR3 X) :
    ‖recipPairing η f g‖ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖f‖ * ‖g‖ := by
  have hXfin : volume X ≠ ⊤ := volume_lt_top_of_subset_closedBall hXsub
  obtain ⟨hint, hbd⟩ := integrable_eta_mul_u_X hXfin η f
  unfold recipPairing
  calc ‖∫ x in X, (η : L2R 3) x * (f x * g x)‖
      ≤ ∫ x in X, ‖(η : L2R 3) x * f x‖ * ‖g‖ := by
        refine norm_integral_le_of_norm_le (hint.norm.mul_const _) ?_
        filter_upwards [norm_coeFn_le_ae g] with x hx
        rw [show (η : L2R 3) x * (f x * g x) = ((η : L2R 3) x * f x) * g x by ring, norm_mul]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = (∫ x in X, ‖(η : L2R 3) x * f x‖) * ‖g‖ := integral_mul_const _ _
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖f‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

/-- Explicit Lipschitz constant of the far-field kernel in either direction,
`L_A = (k² / 4π) √vol(X) ‖η‖₂ |k| R / (1 - q₀)`. -/
def farFieldLip (k R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ *
    (|k| * R / (1 - neumannRatio k R η))

/-- Explicit sup bound of the far-field kernel, `(k² / 4π) √vol(X) ‖η‖₂ / (1 - q₀)`. -/
def farFieldMax (k R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ * (1 / (1 - neumannRatio k R η))

include hR in
theorem farFieldLip_nonneg (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) :
    0 ≤ farFieldLip k R η := by
  unfold farFieldLip
  have : 0 < 1 - neumannRatio k R η := by linarith
  positivity

theorem farFieldMax_nonneg (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) :
    0 ≤ farFieldMax k R η := by
  unfold farFieldMax
  have : 0 < 1 - neumannRatio k R η := by linarith
  positivity

/-- `|A_∞(ω, θ)| ≤ farFieldMax`. -/
theorem norm_farField_le_max (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    (ω θ : R3) :
    ‖farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω‖ ≤ farFieldMax k R η :=
  (norm_farFieldAmplitude3D_le k hXsub η _ ω).trans
    (mul_le_mul_of_nonneg_left (norm_totalField3D_le k hR hXsub η hq θ) (by positivity))

/-- **Transmitter Lipschitz bound** `|A_∞(ω, θ) - A_∞(ω, θ')| ≤ L_A ‖θ - θ'‖`. -/
theorem dist_farField_transmitter_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    (ω θ θ' : R3) :
    dist (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω)
      (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ') ω) ≤
      farFieldLip k R η * dist θ θ' := by
  rw [dist_eq_norm, farFieldAmplitude3D_sub k hXsub, dist_eq_norm]
  refine (norm_farFieldAmplitude3D_le k hXsub η _ ω).trans ?_
  calc k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ *
        ‖totalField3D k hR hXsub η hq θ - totalField3D k hR hXsub η hq θ'‖
      ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ *
          (|k| * R * ‖θ - θ'‖ / (1 - neumannRatio k R η)) :=
        mul_le_mul_of_nonneg_left (norm_totalField3D_sub_le k hR hXsub η hq θ θ')
          (by positivity)
    _ = farFieldLip k R η * ‖θ - θ'‖ := by unfold farFieldLip; ring

/-- **Receiver Lipschitz bound** `|A_∞(ω, θ) - A_∞(ω', θ)| ≤ L_A ‖ω - ω'‖`. -/
theorem dist_farField_receiver_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    (ω ω' θ : R3) :
    dist (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω)
      (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω') ≤
      farFieldLip k R η * dist ω ω' := by
  set u := totalField3D k hR hXsub η hq θ
  rw [dist_eq_norm, farFieldAmplitude3D_eq_recipPairing, farFieldAmplitude3D_eq_recipPairing,
    ← mul_sub, ← recipPairing_sub_left hXsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), dist_eq_norm]
  have hw := norm_incidentPlaneWave_sub_le k hXsub hX hR.le (-ω) (-ω')
  rw [show -ω - -ω' = -(ω - ω') by abel, norm_neg] at hw
  have hu := norm_totalField3D_le k hR hXsub η hq θ
  have hq1 : 0 < 1 - neumannRatio k R η := by linarith
  calc k ^ 2 / (4 * Real.pi) *
        ‖recipPairing η (incidentPlaneWave k (-ω) X - incidentPlaneWave k (-ω') X) u‖
      ≤ k ^ 2 / (4 * Real.pi) * (Real.sqrt (volume X).toReal * ‖η‖ *
          (|k| * R * ‖ω - ω'‖) * (1 / (1 - neumannRatio k R η))) := by
        refine mul_le_mul_of_nonneg_left ((norm_recipPairing_le hXsub η _ _).trans ?_)
          (by positivity)
        gcongr
    _ = farFieldLip k R η * ‖ω - ω'‖ := by
        unfold farFieldLip
        field_simp

/-- Continuum far-field operator `(F g)(ω) = ∫ A_∞(ω, θ) g(θ) dσ(θ)`. -/
def farFieldOperator (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) (σ : Measure R3)
    (g : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ θ, farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω * g θ ∂σ

/-- Discrete array response `Σ_j σ(P_j) A_∞(ω, θ_j) g(θ_j)` on a quadrature mesh. -/
def discreteFarField (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1) {σ : Measure R3}
    {n : ℕ} {h : ℝ} (Q : QuadratureMesh σ n h) (g : R3 → ℂ) (ω : R3) : ℂ :=
  Q.sum fun θ => farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω * g θ

/-- Lipschitz bound for the product kernel `θ ↦ A_∞(ω, θ) g(θ)`. -/
theorem dist_farField_mul_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {g : R3 → ℂ} {G Lg : ℝ} (hG : ∀ θ, ‖g θ‖ ≤ G) (hg : ∀ θ θ', dist (g θ) (g θ') ≤ Lg * dist θ θ')
    (ω θ θ' : R3) :
    dist (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω * g θ)
      (farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ') ω * g θ') ≤
      (farFieldLip k R η * G + farFieldMax k R η * Lg) * dist θ θ' := by
  set a := farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω
  set a' := farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ') ω
  have h1 : dist a a' ≤ farFieldLip k R η * dist θ θ' :=
    dist_farField_transmitter_le k hR hXsub η hq ω θ θ'
  have h2 : ‖a'‖ ≤ farFieldMax k R η := norm_farField_le_max k hR hXsub η hq ω θ'
  have h3 := hg θ θ'
  rw [dist_eq_norm] at h1 h3 ⊢
  have hsplit : a * g θ - a' * g θ' = (a - a') * g θ + a' * (g θ - g θ') := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG θ)
  have hL0 := farFieldLip_nonneg k hR η hq
  have hM0 := farFieldMax_nonneg k η hq
  calc ‖a - a'‖ * ‖g θ‖ + ‖a'‖ * ‖g θ - g θ'‖
      ≤ (farFieldLip k R η * dist θ θ') * G + farFieldMax k R η * (Lg * dist θ θ') :=
        add_le_add (mul_le_mul h1 (hG θ) (norm_nonneg _) (by positivity))
          (mul_le_mul h2 h3 (norm_nonneg _) hM0)
    _ = _ := by ring

/-- **Discrete-to-continuum error for the array operator:** on any quadrature mesh of size `h`,
`|Σ_j σ(P_j) A_∞(ω, θ_j) g(θ_j) - ∫ A_∞(ω, θ) g(θ) dσ| ≤ (L_A G + A_max L_g) h σ(ℝ³)`. -/
theorem norm_discreteFarField_sub_le (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {σ : Measure R3} [IsFiniteMeasure σ] {n : ℕ} {h : ℝ} (Q : QuadratureMesh σ n h)
    {g : R3 → ℂ} {G Lg : ℝ} (hG : ∀ θ, ‖g θ‖ ≤ G) (hLg : 0 ≤ Lg)
    (hg : ∀ θ θ', dist (g θ) (g θ') ≤ Lg * dist θ θ') (ω : R3) :
    ‖discreteFarField k hR hXsub η hq Q g ω - farFieldOperator k hR hXsub η hq σ g ω‖ ≤
      (farFieldLip k R η * G + farFieldMax k R η * Lg) * h * σ.real Set.univ := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hL : 0 ≤ farFieldLip k R η * G + farFieldMax k R η * Lg :=
    add_nonneg (mul_nonneg (farFieldLip_nonneg k hR η hq) hG0)
      (mul_nonneg (farFieldMax_nonneg k η hq) hLg)
  have hlip := dist_farField_mul_le k hR hXsub η hq hG hg ω
  have hcont : Continuous fun θ =>
      farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω * g θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_, hL⟩) fun x y => hlip x y).continuous
  have hint : Integrable (fun θ =>
      farFieldAmplitude3D k η (totalField3D k hR hXsub η hq θ) ω * g θ) σ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (farFieldMax k R η * G)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_farField_le_max k hR hXsub η hq ω θ) (hG θ) (norm_nonneg _)
      (farFieldMax_nonneg k η hq)
  exact norm_quadrature_sub_integral_le Q hL hlip hint

/-- **Discrete-to-continuous convergence of the multistatic array operator** as the mesh
`h_m → 0`, for every receiver direction `ω` and bounded Lipschitz density `g`. -/
theorem tendsto_discrete_farFieldOperator (η : SupportedL2 X hX) (hq : neumannRatio k R η < 1)
    {σ : Measure R3} [IsFiniteMeasure σ] {n : ℕ → ℕ} {h : ℕ → ℝ}
    (Q : ∀ m, QuadratureMesh σ (n m) (h m)) (hh : Tendsto h atTop (𝓝 0))
    {g : R3 → ℂ} {G Lg : ℝ} (hG : ∀ θ, ‖g θ‖ ≤ G) (hLg : 0 ≤ Lg)
    (hg : ∀ θ θ', dist (g θ) (g θ') ≤ Lg * dist θ θ') (ω : R3) :
    Tendsto (fun m => discreteFarField k hR hXsub η hq (Q m) g ω) atTop
      (𝓝 (farFieldOperator k hR hXsub η hq σ g ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun m => (farFieldLip k R η * G + farFieldMax k R η * Lg) * h m *
      σ.real Set.univ) atTop (𝓝 0) := by
    simpa using (hh.const_mul _).mul_const (σ.real Set.univ)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun m => norm_discreteFarField_sub_le k hR hXsub η hq (Q m) hG hLg hg ω) hlim

end FarFieldLipschitz

/-! ### Section 7: Non-vacuity on the unit ball -/

section BallWitness

/-- The forward first-Born entry of the indicator contrast is `(k² / 4π) vol(X)`. -/
theorem farFieldAmplitude3D_indicator_forward (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) :
    farFieldAmplitude3D k (supportedIndicator X hX hXfin) (incidentPlaneWave k 0 X) 0 =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ((volume.real X : ℝ) : ℂ) := by
  unfold farFieldAmplitude3D
  congr 1
  have hη : ((supportedIndicator X hX hXfin : SupportedL2 X hX) : L2R 3) =
      (memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).toLp
        (X.indicator fun _ => (1 : ℂ)) := rfl
  calc ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, (0 : R3)⟫ : ℂ))) *
        (((supportedIndicator X hX hXfin : SupportedL2 X hX) : L2R 3) y *
          incidentPlaneWave k 0 X y)
      = ∫ _ in X, (1 : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae
            (memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).coeFn_toLp,
          incidentPlaneWave_coeFn k 0 X, ae_restrict_mem hX] with y h1 h2 hy
        rw [hη, h1, h2, Set.indicator_of_mem hy]
        simp [planeWaveFun]
    _ = ((volume.real X : ℝ) : ℂ) := by
        rw [setIntegral_const, Complex.real_smul, mul_one]

/-- Small source elements: if `A x ≠ 0` for some `x`, then for every `K > 0` there is `w` with
`A† w ≠ 0` and `K ‖A† w‖ < 1`. -/
theorem exists_small_source {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : H →L[ℂ] F) {x : H} (hx : 0 < ‖A x‖) {K : ℝ} (hK : 0 < K) :
    ∃ w : F, 0 < ‖ContinuousLinearMap.adjoint A w‖ ∧
      K * ‖ContinuousLinearMap.adjoint A w‖ < 1 := by
  have hw₀ : ContinuousLinearMap.adjoint A (A x) ≠ 0 := by
    intro h
    have hin := ContinuousLinearMap.adjoint_inner_right A x (A x)
    rw [h, inner_zero_right] at hin
    exact (norm_pos_iff.mp hx) (inner_self_eq_zero.mp hin.symm)
  have he : 0 < ‖ContinuousLinearMap.adjoint A (A x)‖ := norm_pos_iff.mpr hw₀
  obtain ⟨t, htdef⟩ : ∃ t : ℝ,
      t = 1 / (2 * (K * ‖ContinuousLinearMap.adjoint A (A x)‖ + 1)) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  refine ⟨(t : ℂ) • A x, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_pos ht he
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, htdef]
    have hpos : 0 < K * ‖ContinuousLinearMap.adjoint A (A x)‖ := mul_pos hK he
    rw [show K * (1 / (2 * (K * ‖ContinuousLinearMap.adjoint A (A x)‖ + 1)) *
        ‖ContinuousLinearMap.adjoint A (A x)‖) = K * ‖ContinuousLinearMap.adjoint A (A x)‖ /
          (2 * (K * ‖ContinuousLinearMap.adjoint A (A x)‖ + 1)) by ring,
      div_lt_one (by positivity)]
    linarith

/-- On the unit ball the single-element forward Born operator is nonzero for `k ≠ 0`. -/
theorem bornArrayCLM_unitBall_ne_zero (k : ℝ) (hk : k ≠ 0) :
    0 < ‖bornArrayCLM k (X := Metric.closedBall (0 : R3) 1) (hX := measurableSet_unitBall) (R := 1)
      (Set.Subset.refl _) (fun _ : Fin 1 => (0 : R3)) (fun _ : Fin 1 => (0 : R3))
      (supportedIndicator (Metric.closedBall (0 : R3) 1) measurableSet_unitBall
        measure_closedBall_lt_top.ne)‖ := by
  have hXpos : 0 < volume (Metric.closedBall (0 : R3) 1) := by
    rw [volume_closedBall_R3 _ zero_le_one]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hXfin : volume (Metric.closedBall (0 : R3) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hc : (0 : ℝ) < k ^ 2 / (4 * Real.pi) := by
    have := pow_pos (abs_pos.mpr hk) 2
    rw [sq_abs] at this
    positivity
  have hvol : 0 < volume.real (Metric.closedBall (0 : R3) 1) :=
    ENNReal.toReal_pos hXpos.ne' hXfin
  have hentry : bornArrayCLM k (X := Metric.closedBall (0 : R3) 1) (hX := measurableSet_unitBall)
      (R := 1) (Set.Subset.refl _) (fun _ : Fin 1 => (0 : R3)) (fun _ : Fin 1 => (0 : R3))
      (supportedIndicator (Metric.closedBall (0 : R3) 1) measurableSet_unitBall
        measure_closedBall_lt_top.ne) ((0 : Fin 1), (0 : Fin 1)) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ((volume.real (Metric.closedBall (0 : R3) 1) : ℝ) : ℂ) := by
    rw [bornArrayCLM_apply]
    exact farFieldAmplitude3D_indicator_forward k measurableSet_unitBall _
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ ((0 : Fin 1), (0 : Fin 1)))
  rw [hentry, norm_pos_iff]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.ofReal_ne_zero.mpr hvol.ne')

theorem neumannRatio_lt_one_of {k R : ℝ} {X : Set R3} {hX : MeasurableSet X}
    {η : SupportedL2 X hX} (h : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1) :
    neumannRatio k R η < 1 := h

/-- `ρ > 0` for every nonzero contrast inside the Neumann radius when `k ≠ 0`, `R > 0`,
`vol(X) > 0`. -/
theorem remainderScale_pos {k R : ℝ} {X : Set R3} {hX : MeasurableSet X} (hR : 0 < R)
    {η : SupportedL2 X hX} (hq : neumannRatio k R η < 1) (hk : k ≠ 0)
    (hvol : 0 < (volume X).toReal) (hη : 0 < ‖η‖) : 0 < remainderScale k R η := by
  have hk2 : 0 < k ^ 2 := by
    have := pow_pos (abs_pos.mpr hk) 2
    rwa [sq_abs] at this
  have hqpos : 0 < neumannRatio k R η := by unfold neumannRatio; positivity
  have h1 : 0 < 1 - neumannRatio k R η := by linarith
  unfold remainderScale
  exact mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hvol)) hη)
    (div_pos hqpos h1)

/-- **Generic source-condition witness:** whenever the Born multistatic operator does not vanish
at some `η₀` and `k ≠ 0`, `vol(X) > 0`, there is a contrast `η = A† w ≠ 0` inside the Neumann
radius with `ρ > 0`. -/
theorem exists_source_contrast (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {M N : ℕ} (ω : Fin M → R3)
    (θ : Fin N → R3) {η₀ : SupportedL2 X hX}
    (hA : 0 < ‖bornArrayCLM k hXsub ω θ η₀‖) (hk : k ≠ 0)
    (hvol : 0 < (volume X).toReal) :
    ∃ (η : SupportedL2 X hX) (_ : neumannRatio k R η < 1)
      (w : EuclideanSpace ℂ (Fin M × Fin N)),
      η ≠ 0 ∧ 0 < remainderScale k R η ∧
      η = ContinuousLinearMap.adjoint (bornArrayCLM k (hX := hX) hXsub ω θ) w := by
  have hk2 : 0 < k ^ 2 := by
    have := pow_pos (abs_pos.mpr hk) 2
    rwa [sq_abs] at this
  have hK : 0 < k ^ 2 * Real.sqrt (R / (2 * Real.pi)) := by positivity
  have h := exists_small_source (bornArrayCLM k hXsub ω θ) hA hK
  exact ⟨_, neumannRatio_lt_one_of h.choose_spec.2, h.choose, norm_pos_iff.mp h.choose_spec.1,
    remainderScale_pos hR (neumannRatio_lt_one_of h.choose_spec.2) hk hvol h.choose_spec.1, rfl⟩

/-- **Non-vacuity witness.** On `X = closedBall 0 1`, for every `k ≠ 0` and the single-element
forward array `ω = θ = 0`, there is a contrast `η ≠ 0` inside the explicit Neumann radius
(`q₀ < 1`), with strictly positive multiple-scattering scale `ρ > 0`, satisfying the source
condition `η = A† w` of `multistatic_tikhonov_error_le`; all results of this file apply to it. -/
theorem exists_ball_multistatic_witness (k : ℝ) (hk : k ≠ 0) :
    ∃ (η : SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_unitBall)
      (_ : neumannRatio k 1 η < 1) (w : EuclideanSpace ℂ (Fin 1 × Fin 1)),
      η ≠ 0 ∧ 0 < remainderScale k 1 η ∧
      η = ContinuousLinearMap.adjoint (bornArrayCLM k (X := Metric.closedBall (0 : R3) 1)
        (hX := measurableSet_unitBall) (R := 1) (Set.Subset.refl _)
        (fun _ : Fin 1 => (0 : R3)) (fun _ : Fin 1 => (0 : R3))) w := by
  have hXpos : 0 < volume (Metric.closedBall (0 : R3) 1) := by
    rw [volume_closedBall_R3 _ zero_le_one]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact exists_source_contrast k one_pos (Set.Subset.refl _) _ _
    (bornArrayCLM_unitBall_ne_zero k hk) hk
    (ENNReal.toReal_pos hXpos.ne' measure_closedBall_lt_top.ne)

end BallWitness

end MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D
