/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Polarized (Vector) 3D Helmholtz–Maxwell Tomography with a `3 × 3` Contrast Tensor

Lifts the scalar closed-form nonlinear diffraction tomography stack (`InverseBornSeries`,
`HelmholtzVolumeScattering`, `DoublyTruncatedNoisyTomography`) to **three-component polarized
fields** scattered by an **anisotropic `3 × 3` contrast tensor** `η = (η_{ij})` with every entry
`η_{ij} ∈ L²(ℝ³)` supported in a bounded measurable scatterer `X ⊆ closedBall 0 R`.

The scatterer is probed by the three polarized plane waves `u₀^{(l)} = e_l · e^{i k ⟨x, θ⟩}`
(`l ∈ Fin 3`). The total field `u = (u_{l,i})` (illumination `l`, component `i`) solves the
**polarized vector Lippmann–Schwinger equation with the scalar outgoing Green kernel**
$$u_{l,i}(x) = \delta_{il}\, e^{i k \langle x, \theta \rangle} +
  k^2 \sum_{j} \int_X \frac{e^{i k \|x - y\|}}{4\pi \|x - y\|}\,
  \eta_{ij}(y)\, u_{l,j}(y)\,dy .$$

## Scope (statement fidelity)

This is the vector Helmholtz model `(Δ + k²(I + η)) u = 0` for `ℂ³`-valued fields. It is **not** the
full electric-field integral equation of Maxwell's equations, whose kernel is the dyadic Green
tensor `(k² I + ∇∇ᵀ) G_k`: the `∇∇ᵀ` part is hypersingular (`O(‖z‖⁻³)`), is not square integrable
near the diagonal, and does not define a bounded operator on `L^∞(X)`, so it lies outside the
`L²`-kernel framework of `HelmholtzVolumeScattering`. The polarized model here is what the
scalar framework carries exactly; it coincides with Maxwell for divergence-free total fields.

## Main definitions

* `Tensor3 A := Fin 3 → Fin 3 → A`: `3 × 3` tensors (contrasts, polarized fields, polarized data),
  with the sup norm.
* `tensorBilin B`: the contraction `(η, u) ↦ (l, i) ↦ ∑ j, B (η i j) (u l j)` of a scalar
  bilinear map, with `‖tensorBilin B‖ ≤ 3 ‖B‖`.
* `polarizedIncident w`: the three polarized incident fields `(l, i) ↦ δ_{il} w`.
* `tensorLeftInv K`: the entrywise lift `(ϕ ↦ (i, j) ↦ K (ϕ j i))` of a scalar left inverse, with
  `‖tensorLeftInv K‖ ≤ ‖K‖`.
* `polarizedSystem V M w`: the polarized Lippmann–Schwinger system built from a scalar one.
* `polarizedHelmholtz3DSystem`: the concrete 3D polarized outgoing Helmholtz system.

## Main theorems

* `polarizedSystem_firstBorn_apply`: the first-Born map of the polarized system is entrywise the
  scalar first-Born map, `K₁(η)_{l,i} = M(η_{il}) w`.
* `polarized_inverseBornSeries_recovers`: abstract exact `O(n²)` polarized Inverse Born recovery.
* `polarizedHelmholtz3D_closedForm_of_contraction` and
  `polarizedHelmholtz3D_closedForm_superResolution`: every component of the total field solves the
  polarized Lippmann–Schwinger equation a.e. on `X`, and the entrywise (componentwise)
  FUP-preconditioned Papoulis–Gerchberg Inverse Born Series recovers the full tensor `η` exactly.
* `polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate` and
  `polarizedHelmholtz3D_fup_doublyTruncated_noisy`: optimal `O(δ)` doubly-truncated recovery
  of the tensor from noisy polarized data, with logarithmic iteration depths.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VectorMaxwellTomography

open MeasureTheory Metric Set
open scoped ENNReal

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-- `3 × 3` tensors with entries in `A` (sup norm). Used for the contrast tensor `η_{ij}`, for
polarized fields `u_{l,i}` (illumination `l`, component `i`) and for polarized data. -/
abbrev Tensor3 (A : Type*) := Fin 3 → Fin 3 → A

/-! ### Section 1: The abstract polarized lift of a scalar Lippmann–Schwinger system -/

section PolarizedLift

variable {𝕜 E₀ U₀ W₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  [NormedAddCommGroup U₀] [NormedSpace 𝕜 U₀]
  [NormedAddCommGroup W₀] [NormedSpace 𝕜 W₀]

/-- Tensor contraction of a scalar bilinear map: `(η, u) ↦ (l, i) ↦ ∑ j, B (η i j) (u l j)`. -/
def tensorContract (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) (η : Tensor3 E₀) (u : Tensor3 U₀) :
    Tensor3 W₀ :=
  fun l i => ∑ j, B (η i j) (u l j)

theorem norm_tensorContract_le (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) (η : Tensor3 E₀) (u : Tensor3 U₀) :
    ‖tensorContract B η u‖ ≤ 3 * ‖B‖ * ‖η‖ * ‖u‖ := by
  have h3 : 0 ≤ 3 * ‖B‖ * ‖η‖ * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h3).2 fun l => (pi_norm_le_iff_of_nonneg h3).2 fun i => ?_
  calc ‖∑ j, B (η i j) (u l j)‖
      ≤ ∑ j, ‖B (η i j) (u l j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖B‖ * ‖η‖ * ‖u‖ := Finset.sum_le_sum fun j _ => by
        calc ‖B (η i j) (u l j)‖
            ≤ ‖B (η i j)‖ * ‖u l j‖ := (B (η i j)).le_opNorm _
          _ ≤ ‖B‖ * ‖η i j‖ * ‖u l j‖ := by gcongr; exact B.le_opNorm _
          _ ≤ ‖B‖ * ‖η‖ * ‖u‖ := by
              gcongr
              · exact (norm_le_pi_norm (η i) j).trans (norm_le_pi_norm η i)
              · exact (norm_le_pi_norm (u l) j).trans (norm_le_pi_norm u l)
    _ = 3 * ‖B‖ * ‖η‖ * ‖u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The polarized bilinear operator `tensorBilin B : Tensor3 E₀ →L Tensor3 U₀ →L Tensor3 W₀`
contracting the contrast tensor against each polarized field, with `‖tensorBilin B‖ ≤ 3 ‖B‖`. -/
def tensorBilin (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) :
    Tensor3 E₀ →L[𝕜] Tensor3 U₀ →L[𝕜] Tensor3 W₀ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (tensorContract B)
      (fun η₁ η₂ u => by
        funext l i
        simp [tensorContract, Finset.sum_add_distrib])
      (fun c η u => by
        funext l i
        simp [tensorContract, Finset.smul_sum])
      (fun η u₁ u₂ => by
        funext l i
        simp [tensorContract, Finset.sum_add_distrib])
      (fun c η u => by
        funext l i
        simp [tensorContract, Finset.smul_sum]))
    (3 * ‖B‖) fun η u => norm_tensorContract_le B η u

theorem tensorBilin_apply (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) (η : Tensor3 E₀) (u : Tensor3 U₀)
    (l i : Fin 3) : tensorBilin B η u l i = ∑ j, B (η i j) (u l j) := rfl

theorem norm_tensorBilin_le (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) : ‖tensorBilin B‖ ≤ 3 * ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- The three polarized incident fields `u₀^{(l)} = e_l · w`, i.e. `(l, i) ↦ δ_{il} w`. -/
def polarizedIncident (w : U₀) : Tensor3 U₀ :=
  fun l i => if i = l then w else 0

theorem norm_polarizedIncident_le (w : U₀) : ‖polarizedIncident w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun l =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_
  unfold polarizedIncident
  split_ifs <;> simp

theorem tensorBilin_polarizedIncident (B : E₀ →L[𝕜] U₀ →L[𝕜] W₀) (η : Tensor3 E₀) (w : U₀)
    (l i : Fin 3) : tensorBilin B η (polarizedIncident w) l i = B (η i l) w := by
  rw [tensorBilin_apply, Finset.sum_eq_single l (fun j _ hj => by simp [polarizedIncident, hj])
    (by simp)]
  simp [polarizedIncident]

/-- Entrywise lift of a scalar (left) inverse to polarized data: `(K ϕ)_{ij} = K (ϕ_{j,i})`
(illumination `j`, component `i`). This is the componentwise preconditioner. -/
def tensorLeftInv (K : W₀ →L[𝕜] E₀) : Tensor3 W₀ →L[𝕜] Tensor3 E₀ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    K.comp ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 3 => W₀) i).comp
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 3 => Fin 3 → W₀) j))

theorem tensorLeftInv_apply (K : W₀ →L[𝕜] E₀) (ϕ : Tensor3 W₀) (i j : Fin 3) :
    tensorLeftInv K ϕ i j = K (ϕ j i) := rfl

theorem norm_tensorLeftInv_le (K : W₀ →L[𝕜] E₀) : ‖tensorLeftInv K‖ ≤ ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun ϕ => ?_
  have h0 : 0 ≤ ‖K‖ * ‖ϕ‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  rw [tensorLeftInv_apply]
  calc ‖K (ϕ j i)‖ ≤ ‖K‖ * ‖ϕ j i‖ := K.le_opNorm _
    _ ≤ ‖K‖ * ‖ϕ‖ := by
        gcongr
        exact (norm_le_pi_norm (ϕ j) i).trans (norm_le_pi_norm ϕ j)

theorem tensorLeftInv_sub (K₁ K₂ : W₀ →L[𝕜] E₀) :
    tensorLeftInv K₁ - tensorLeftInv K₂ = tensorLeftInv (K₁ - K₂) := by
  ext ϕ i j
  simp [tensorLeftInv_apply]

theorem norm_tensorLeftInv_sub_le (K₁ K₂ : W₀ →L[𝕜] E₀) :
    ‖tensorLeftInv K₁ - tensorLeftInv K₂‖ ≤ ‖K₁ - K₂‖ := by
  rw [tensorLeftInv_sub]; exact norm_tensorLeftInv_le _

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]

/-- **Polarized Lippmann–Schwinger system** built from a scalar propagator `V`, a scalar
measurement map `M` and a scalar incident field `w`:
`G(η) u = tensorBilin V η u`, `M(η) u = tensorBilin M η u`, `u₀ = polarizedIncident w`. -/
def polarizedSystem (V : E₀ →L[𝕜] U₀ →L[𝕜] U₀) (M : E₀ →L[𝕜] U₀ →L[𝕜] F₀) (w : U₀) :
    LippmannSchwingerSystem 𝕜 (Tensor3 E₀) (Tensor3 U₀) (Tensor3 F₀) where
  G := tensorBilin V
  M := tensorBilin M
  u₀ := polarizedIncident w

/-- The polarized first-Born map is entrywise the scalar first-Born map:
`K₁(η)_{l,i} = M(η_{il}) w`. -/
theorem polarizedSystem_firstBorn_apply (V : E₀ →L[𝕜] U₀ →L[𝕜] U₀)
    (M : E₀ →L[𝕜] U₀ →L[𝕜] F₀) (w : U₀) (η : Tensor3 E₀) (l i : Fin 3) :
    (polarizedSystem V M w).firstBorn η l i = M (η i l) w :=
  tensorBilin_polarizedIncident M η w l i

/-- A scalar left inverse of the scalar first-Born map lifts entrywise to a left inverse of the
polarized first-Born map. -/
theorem polarizedSystem_leftInverse (V : E₀ →L[𝕜] U₀ →L[𝕜] U₀)
    (M : E₀ →L[𝕜] U₀ →L[𝕜] F₀) (w : U₀) (K : F₀ →L[𝕜] E₀)
    (hK : ∀ x : E₀, K (M x w) = x) (η : Tensor3 E₀) :
    tensorLeftInv K ((polarizedSystem V M w).firstBorn η) = η := by
  funext i j
  rw [tensorLeftInv_apply, polarizedSystem_firstBorn_apply, hK]

/-- **Abstract exact polarized Inverse Born recovery.** If `K` is a scalar left inverse of the
scalar first-Born map with `‖K‖ ≤ κ`, `‖M‖ · ‖w‖ ≤ m` and `‖V‖ ≤ g`, then every contrast tensor `η`
with `3 g ‖η‖ < sharpDataRadius (3 κ m) / 2` is recovered exactly by the `O(n²)` closed-form
Inverse Born Series preconditioned entrywise by `K`. -/
theorem polarized_inverseBornSeries_recovers [CompleteSpace E₀] [CompleteSpace U₀]
    [CompleteSpace F₀] (V : E₀ →L[𝕜] U₀ →L[𝕜] U₀) (M : E₀ →L[𝕜] U₀ →L[𝕜] F₀) (w : U₀)
    (K : F₀ →L[𝕜] E₀) (hK : ∀ x : E₀, K (M x w) = x) {κ m g : ℝ} (hκ : ‖K‖ ≤ κ)
    (hm : ‖M‖ * ‖w‖ ≤ m) (hg : ‖V‖ ≤ g) {η : Tensor3 E₀}
    (hη : 3 * g * ‖η‖ < sharpDataRadius (3 * κ * m) / 2) :
    HasSum ((polarizedSystem V M w).invBornTerm (tensorLeftInv K)
      ((polarizedSystem V M w).forwardMap η)) η := by
  set S := polarizedSystem V M w
  have hκ0 : 0 ≤ κ := (norm_nonneg K).trans hκ
  have hG : ‖S.G‖ ≤ 3 * g := (norm_tensorBilin_le V).trans (by linarith)
  have hr : ‖tensorLeftInv K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ 3 * κ * m := by
    have hM : ‖S.M‖ * ‖S.u₀‖ ≤ 3 * m := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ (3 * ‖M‖) * ‖w‖ :=
            mul_le_mul (norm_tensorBilin_le M) (norm_polarizedIncident_le w) (norm_nonneg _)
              (by positivity)
        _ = 3 * (‖M‖ * ‖w‖) := by ring
        _ ≤ 3 * m := by linarith
    calc ‖tensorLeftInv K‖ * ‖S.M‖ * ‖S.u₀‖ = ‖tensorLeftInv K‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ κ * (3 * m) :=
          mul_le_mul ((norm_tensorLeftInv_le K).trans hκ) hM (by positivity) hκ0
      _ = 3 * κ * m := by ring
  refine S.inverseBornSeries_recovers_of_contrast_bound (tensorLeftInv K)
    (polarizedSystem_leftInverse V M w K hK) ?_
  calc ‖S.G‖ * ‖η‖ ≤ 3 * g * ‖η‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg η)
    _ < sharpDataRadius (3 * κ * m) / 2 := hη
    _ ≤ sharpDataRadius (‖tensorLeftInv K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
        div_le_div_of_nonneg_right (sharpDataRadius_anti (by positivity) hr) zero_le_two

end PolarizedLift

/-! ### Section 2: The concrete 3D polarized outgoing Helmholtz system -/

section PolarizedHelmholtz3D

/-- `0 < √3`: the radius of the ball containing the cube `[-1, 1]³`. -/
theorem sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

/-- **Concrete 3D polarized outgoing Helmholtz Lippmann–Schwinger system** with `3 × 3` contrast
tensor `η_{ij} ∈ SupportedL2 X hX`, polarized fields in `L^∞(X)`, the three polarized incident plane
waves `e_l · e^{i k ⟨x, θ⟩}` and frequency-masked polarized data in `L²(ℝ³)`. -/
def polarizedHelmholtz3DSystem (k : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LippmannSchwingerSystem ℂ (Tensor3 (SupportedL2 X hX)) (Tensor3 (LInfR3 X))
      (Tensor3 (L2R 3)) :=
  polarizedSystem (helmholtzVolumeBilin k hX hR hXsub) (helmholtzMaskedMeasBilin k θ hX hY)
    (incidentPlaneWave k θ X)

theorem norm_polarizedHelmholtz3DSystem_G_le (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖(polarizedHelmholtz3DSystem k θ hX hY hR hXsub).G‖ ≤
      3 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) :=
  (norm_tensorBilin_le _).trans
    (mul_le_mul_of_nonneg_left (norm_helmholtzVolumeBilin_le k hX hR hXsub) (by norm_num))

/-- Every component of the polarized total field solves the polarized 3D Lippmann–Schwinger
volume-integral equation a.e. on `X`, whenever `‖G‖ · ‖η‖ < 1`. -/
theorem polarizedHelmholtz3D_lippmannSchwinger_ae (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : Tensor3 (SupportedL2 X hX)}
    (hη : ‖(polarizedHelmholtz3DSystem k θ hX hY hR hXsub).G‖ * ‖η‖ < 1) (l i : Fin 3) :
    let S := polarizedHelmholtz3DSystem k θ hX hY hR hXsub
    ((S.totalField η l i : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => (if i = l then planeWaveFun k θ x else 0) +
        ∑ j, ((k ^ 2 : ℝ) : ℂ) *
          ∫ y in X, helmholtzGreen3D k (x - y) *
            (((η i j : SupportedL2 X hX) : L2R 3) y * (S.totalField η l j) y) := by
  dsimp only
  set S := polarizedHelmholtz3DSystem k θ hX hY hR hXsub
  have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) := S.lippmannSchwinger_eq hη
  have hVae : ∀ j : Fin 3,
      ((helmholtzVolumeBilin k hX hR hXsub (η i j) (S.totalField η l j) : LInfR3 X) : R3 → ℂ)
        =ᵐ[(volume : Measure R3).restrict X]
        helmholtzVolumeRaw k (η i j) (S.totalField η l j) := fun j => by
    rw [helmholtzVolumeBilin_apply]
    exact helmholtzVolumeOp_coeFn k hX hR hXsub (η i j) (S.totalField η l j)
  have hcomp : S.totalField η l i = (if i = l then incidentPlaneWave k θ X else 0) +
      (helmholtzVolumeBilin k hX hR hXsub (η i 0) (S.totalField η l 0) +
        helmholtzVolumeBilin k hX hR hXsub (η i 1) (S.totalField η l 1) +
        helmholtzVolumeBilin k hX hR hXsub (η i 2) (S.totalField η l 2)) := by
    have h2 : (S.u₀ + S.G η (S.totalField η)) l i =
        polarizedIncident (incidentPlaneWave k θ X) l i +
          ∑ j, helmholtzVolumeBilin k hX hR hXsub (η i j) (S.totalField η l j) := rfl
    refine (congrFun (congrFun hLS l) i).trans (h2.trans ?_)
    simp only [Fin.sum_univ_three]
    rfl
  have hite : ((if i = l then incidentPlaneWave k θ X else 0 : LInfR3 X) : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] fun x => if i = l then planeWaveFun k θ x else 0 := by
    by_cases hil : i = l
    · simp only [hil, ite_true]
      exact incidentPlaneWave_coeFn k θ X
    · simp only [hil, ite_false]
      exact Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := (volume : Measure R3).restrict X)
  rw [hcomp]
  filter_upwards [Lp.coeFn_add (if i = l then incidentPlaneWave k θ X else 0 : LInfR3 X)
      (helmholtzVolumeBilin k hX hR hXsub (η i 0) (S.totalField η l 0) +
        helmholtzVolumeBilin k hX hR hXsub (η i 1) (S.totalField η l 1) +
        helmholtzVolumeBilin k hX hR hXsub (η i 2) (S.totalField η l 2)),
    Lp.coeFn_add (helmholtzVolumeBilin k hX hR hXsub (η i 0) (S.totalField η l 0) +
        helmholtzVolumeBilin k hX hR hXsub (η i 1) (S.totalField η l 1))
      (helmholtzVolumeBilin k hX hR hXsub (η i 2) (S.totalField η l 2)),
    Lp.coeFn_add (helmholtzVolumeBilin k hX hR hXsub (η i 0) (S.totalField η l 0))
      (helmholtzVolumeBilin k hX hR hXsub (η i 1) (S.totalField η l 1)),
    hite, hVae 0, hVae 1, hVae 2] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, Pi.add_apply, h2, h3, h4, h5, h6, h7, Fin.sum_univ_three, helmholtzVolumeRaw]

/-- **Closed-form componentwise super-resolved polarized 3D Helmholtz recovery from a
spatial-spectral contraction.** If `‖P_X P_Y‖ ≤ α < 1`, the entrywise Papoulis–Gerchberg
preconditioner `K = tensorLeftInv K_SR` has `‖K‖ ≤ (1 - α)⁻¹`, is an exact left inverse of the
polarized first-Born map, and every contrast tensor `η` below the explicit threshold
`3 k² √(R / (2π)) ‖η‖ < sharpDataRadius (3 (1 - α)⁻¹) / 2` yields a total field solving the
polarized Lippmann–Schwinger equation a.e. on `X` AND is recovered exactly by the `O(n²)`
closed-form Inverse Born Series. -/
theorem polarizedHelmholtz3D_closedForm_of_contraction (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα : α < 1) :
    let S := polarizedHelmholtz3DSystem k θ hX hY hR hXsub
    let K := tensorLeftInv (papoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hα))
    ‖K‖ ≤ (1 - α)⁻¹ ∧
    (∀ η : Tensor3 (SupportedL2 X hX), K (S.firstBorn η) = η) ∧
    (∀ η : Tensor3 (SupportedL2 X hX),
      3 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ <
        sharpDataRadius (3 * (1 - α)⁻¹) / 2 →
      (∀ l i : Fin 3,
        ((S.totalField η l i : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
          fun x => (if i = l then planeWaveFun k θ x else 0) +
            ∑ j, ((k ^ 2 : ℝ) : ℂ) *
              ∫ y in X, helmholtzGreen3D k (x - y) *
                (((η i j : SupportedL2 X hX) : L2R 3) y * (S.totalField η l j) y)) ∧
      HasSum (S.invBornTerm K (S.forwardMap η)) η) := by
  dsimp only
  have hT := hnorm.trans_lt hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hK0 : ∀ x : SupportedL2 X hX,
      papoulisGerchbergCLM X Y hX hY hT (helmholtzMaskedMeasBilin k θ hX hY x
        (incidentPlaneWave k θ X)) = x := fun x => by
    rw [helmholtzMaskedMeasBilin_incidentPlaneWave]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT x
  have hKn : ‖papoulisGerchbergCLM X Y hX hY hT‖ ≤ (1 - α)⁻¹ :=
    norm_papoulisGerchbergCLM_le X Y hX hY hnorm hα
  refine ⟨(norm_tensorLeftInv_le _).trans hKn,
    polarizedSystem_leftInverse _ _ _ _ hK0, fun η hη => ⟨fun l i => ?_, ?_⟩⟩
  · refine polarizedHelmholtz3D_lippmannSchwinger_ae k θ hX hY hR hXsub ?_ l i
    have hsr_le1 : sharpDataRadius (3 * (1 - α)⁻¹) ≤ 1 := by
      calc sharpDataRadius (3 * (1 - α)⁻¹)
          ≤ sharpDataRadius 0 := sharpDataRadius_anti le_rfl (by positivity)
        _ = 1 := by simp [sharpDataRadius]
    have hlt := (mul_le_mul_of_nonneg_right
      (norm_polarizedHelmholtz3DSystem_G_le k θ hX hY hR hXsub) (norm_nonneg η)).trans_lt hη
    linarith
  · have hm : ‖helmholtzMaskedMeasBilin k θ hX hY‖ * ‖incidentPlaneWave k θ X‖ ≤ 1 := by
      calc ‖helmholtzMaskedMeasBilin k θ hX hY‖ * ‖incidentPlaneWave k θ X‖ ≤ 1 * 1 :=
            mul_le_mul (norm_helmholtzMaskedMeasBilin_le_one k θ hX hY)
              (norm_incidentPlaneWave_le_one k θ X) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h := polarized_inverseBornSeries_recovers (helmholtzVolumeBilin k hX hR hXsub)
      (helmholtzMaskedMeasBilin k θ hX hY) (incidentPlaneWave k θ X)
      (papoulisGerchbergCLM X Y hX hY hT) hK0 hKn hm
      (norm_helmholtzVolumeBilin_le k hX hR hXsub) (η := η)
      (by rw [mul_one]; exact hη)
    exact h

/-- **Zero-abstract-hypothesis closed-form componentwise FUP super-resolved polarized 3D
Helmholtz tomography.** For every porosity `ν > 0` there are `β, C > 0` and `h₀ ∈ (0, 1/100]`
(depending only on `ν`) such that for every scale `h ∈ (0, h₀)`, every `ν`-porous scatterer
`X ⊆ [-1, 1]³`, every `ν`-line-porous unobserved frequency mask `Y ⊆ [-h⁻¹, h⁻¹]³`, every
wavenumber `k` and direction `θ`: the entrywise Papoulis–Gerchberg preconditioner recovers EVERY
`3 × 3` contrast tensor `η` with `3 k² √(√3 / (2π)) ‖η‖ < sharpDataRadius (3 (1 - C h^β)⁻¹) / 2`
exactly from its polarized nonlinear frequency-masked data, and every component of the total field
solves the polarized Lippmann–Schwinger equation a.e. on `X`. -/
theorem polarizedHelmholtz3D_closedForm_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ (k : ℝ) (θ : R3),
          let S := polarizedHelmholtz3DSystem k θ hX hY sqrt_three_pos
            (cube_subset_closedBall_sqrt3 hXcube)
          ∃ K : Tensor3 (L2R 3) →L[ℂ] Tensor3 (SupportedL2 X hX),
          ‖K‖ ≤ (1 - C * h ^ β)⁻¹ ∧
          (∀ η : Tensor3 (SupportedL2 X hX), K (S.firstBorn η) = η) ∧
          (∀ η : Tensor3 (SupportedL2 X hX),
            3 * (k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi))) * ‖η‖ <
              sharpDataRadius (3 * (1 - C * h ^ β)⁻¹) / 2 →
            (∀ l i : Fin 3,
              ((S.totalField η l i : LInfR3 X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
                fun x => (if i = l then planeWaveFun k θ x else 0) +
                  ∑ j, ((k ^ 2 : ℝ) : ℂ) *
                    ∫ y in X, helmholtzGreen3D k (x - y) *
                      (((η i j : SupportedL2 X hX) : L2R 3) y * (S.totalField η l j) y)) ∧
            HasSum (S.invBornTerm K (S.forwardMap η)) η) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, ?_⟩
  intro h X Y hX hY hh hXcube hXpor hYcube hYpor
  have hF := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  refine ⟨hF.2, fun k θ => ?_⟩
  have H := polarizedHelmholtz3D_closedForm_of_contraction k θ hX hY
    sqrt_three_pos (cube_subset_closedBall_sqrt3 hXcube) hF.1 hF.2
  exact ⟨_, H⟩

/-! ### Section 3: Doubly-truncated noisy polarized recovery at the optimal `O(δ)` rate -/

/-- **Polarized 3D Helmholtz doubly-truncated noisy optimal-rate recovery.** Under
`‖P_X P_Y‖ ≤ α` (`0 < α < 1`) and `0 < ρ < 1`, every contrast tensor `η` with
`3 k² √(R / (2π)) ‖η‖ < (ρ / 4) · sharpDataRadius (3 (1 - α)⁻¹)` is recovered at the optimal
linear rate `C_opt δ` from ANY noisy polarized dataset `‖ϕ_δ - Φ(η)‖ ≤ δ` by the purely finite
algorithm: `M(δ) = ⌈log δ / log α⌉` entrywise Papoulis–Gerchberg iterations inside
`N(δ) = max 1 ⌈log δ / log ρ⌉` Inverse Born terms. -/
theorem polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : Tensor3 (SupportedL2 X hX)}
    (hη : 3 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (3 * (1 - α)⁻¹)) :
    let S := polarizedHelmholtz3DSystem k θ hX hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : Tensor3 (L2R 3)), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S
            (tensorLeftInv (papoulisGerchbergTruncCLM X Y hX hY (optimalTruncOrder α δ))) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  dsimp only
  set S := polarizedHelmholtz3DSystem k θ hX hY hR hXsub
  have hT := hnorm.trans_lt hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set K₀ := papoulisGerchbergCLM X Y hX hY hT
  have hK0 : ∀ x : SupportedL2 X hX,
      K₀ (helmholtzMaskedMeasBilin k θ hX hY x (incidentPlaneWave k θ X)) = x := fun x => by
    rw [helmholtzMaskedMeasBilin_incidentPlaneWave]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT x
  have hleft : ∀ x, tensorLeftInv K₀ (S.firstBorn x) = x :=
    polarizedSystem_leftInverse _ _ _ _ hK0
  have hK : ‖tensorLeftInv K₀‖ ≤ (1 - α)⁻¹ :=
    (norm_tensorLeftInv_le _).trans (norm_papoulisGerchbergCLM_le X Y hX hY hnorm hα1)
  have hKM : ∀ M, ‖tensorLeftInv (papoulisGerchbergTruncCLM X Y hX hY M)‖ ≤ (1 - α)⁻¹ :=
    fun M => (norm_tensorLeftInv_le _).trans
      (norm_papoulisGerchbergTruncCLM_le X Y hX hY hnorm hα1 M)
  have hKerr : ∀ M, ‖tensorLeftInv (papoulisGerchbergTruncCLM X Y hX hY M) -
      tensorLeftInv K₀‖ ≤ (1 - α)⁻¹ * α ^ M := fun M => by
    refine (norm_tensorLeftInv_sub_le _ _).trans ?_
    rw [norm_sub_rev]
    exact (norm_papoulisGerchbergCLM_sub_trunc_le X Y hX hY hnorm hα1 M).trans
      (le_of_eq (by ring))
  have hm : ‖S.M‖ * ‖S.u₀‖ ≤ 3 := by
    calc ‖S.M‖ * ‖S.u₀‖ ≤ (3 * 1) * 1 :=
          mul_le_mul ((norm_tensorBilin_le _).trans (mul_le_mul_of_nonneg_left
              (norm_helmholtzMaskedMeasBilin_le_one k θ hX hY) (by norm_num)))
            ((norm_polarizedIncident_le _).trans (norm_incidentPlaneWave_le_one k θ X))
            (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have hr_le : (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ ≤ 3 * (1 - α)⁻¹ := by
    calc (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ = (1 - α)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ (1 - α)⁻¹ * 3 := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr h1α.le)
      _ = 3 * (1 - α)⁻¹ := by ring
  have hη_sys : ‖S.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η‖
        ≤ 3 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_polarizedHelmholtz3DSystem_G_le k θ hX hY hR hXsub)
            (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius (3 * (1 - α)⁻¹) := hη
      _ ≤ (ρ / 4) * sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  exact exists_optimal_linear_rate_doublyTruncated_schedule S (inv_nonneg.mpr h1α.le) hα0 hα1
    (inv_nonneg.mpr h1α.le) hρ0 hρ1 (tensorLeftInv K₀)
    (fun M => tensorLeftInv (papoulisGerchbergTruncCLM X Y hX hY M)) hleft hK hKM hKerr hη_sys

/-- **Zero-abstract-hypothesis Cohen FUP + polarized 3D Helmholtz doubly-truncated noisy
optimal-rate theorem.** Composes the Pillar #6B spatial-spectral contraction with
`polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate`: for porous scatterers and line-porous
masks at subcritical scale, every contrast tensor below the explicit threshold is recovered at
the optimal `O(δ)` rate from noisy polarized data. -/
theorem polarizedHelmholtz3D_fup_doublyTruncated_noisy (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        0 < C * h ^ β ∧ C * h ^ β < 1 ∧
        ∀ (k : ℝ) (θ : R3) {ρ : ℝ}, 0 < ρ → ρ < 1 →
          ∀ (η : Tensor3 (SupportedL2 X hX)),
            3 * (k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi))) * ‖η‖ <
              (ρ / 4) * sharpDataRadius (3 * (1 - C * h ^ β)⁻¹) →
            let S := polarizedHelmholtz3DSystem k θ hX hY sqrt_three_pos
              (cube_subset_closedBall_sqrt3 hXcube)
            ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
              ∀ (δ : ℝ) (ϕ_δ : Tensor3 (L2R 3)), 0 < δ → δ < δ₀ →
                ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
                ‖invBornPartialSum S
                    (tensorLeftInv (papoulisGerchbergTruncCLM X Y hX hY
                      (optimalTruncOrder (C * h ^ β) δ)))
                    ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  have hCh_pos : 0 < C * h ^ β := mul_pos hC (Real.rpow_pos_of_pos hh.1 β)
  exact ⟨hCh_pos, hCh_lt, fun k θ {ρ} hρ0 hρ1 η hη =>
    polarizedHelmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX hY
      sqrt_three_pos (cube_subset_closedBall_sqrt3 hXcube)
      hnorm hCh_pos hCh_lt hρ0 hρ1 hη⟩

end PolarizedHelmholtz3D

end MathlibExt.Analysis.Scattering.VectorMaxwellTomography
