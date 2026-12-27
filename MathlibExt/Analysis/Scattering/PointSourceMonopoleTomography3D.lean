/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-!
# Point-Source (Monopole) Helmholtz Tomography in `ℝ³`

Board side-work rung K3. Monopole point sources `x ↦ G_k(x - y)` with the outgoing 3D Helmholtz
Green function `G_k(z) = e^{ik‖z‖} / (4π‖z‖)` of `HelmholtzVolumeScattering`, illuminating a
bounded measurable contrast `η` on `X ⊆ closedBall 0 R`, with total fields solving the pointwise
Lippmann–Schwinger equation

$$u(x) = f(x) + k^2 \int_X G_k(x - z)\, \eta(z)\, u(z)\, dz .$$

## Main results

* `helmholtzGreen3D_sub_comm`, `lintegral_enorm_green_sub_le`: symmetry and a uniform `L¹(X)`
  bound `∫_X |G_k(z - w)| dw ≤ greenL1Const R` for every `z ∈ X`.
* `totalGreen_reciprocity`: **reciprocity** `G_tot(x, y) = G_tot(y, x)` for any source and
  receiver points whose total fields are bounded on `X` (e.g. points off `closedBall 0 R`), every
  bounded complex contrast (the scalar contrast is a multiplication operator, hence symmetric;
  no conjugation and no smallness needed).
* `norm_sub_le_of_contraction`, `eq_of_contraction`: Lipschitz stability and uniqueness of
  bounded solutions under `k² M greenL1Const R < 1`.
* `norm_farKernel_sub_le`: explicit near-to-far kernel bound
  `‖4πr e^{-ikr} G_k(x - rθ) - e^{-ik⟨x,θ⟩}‖ ≤ (2R + |k|R²)/r` for `‖x‖ ≤ R ≤ r/2`.
* `norm_normalizedTotalField_sub_le`, `tendsto_normalizedTotalField`: **near-to-far limit** of the
  total field: point-source total fields from `-rθ`, normalized, converge to the plane-wave total
  field as `r → ∞`, at rate `O(1/r)`.
* `norm_bornData_sub_le`, `norm_scatteredData_sub_le`: two-sided
  (source and receiver at finite distance `r`) Born and nonlinear point-source data converge to
  `k² 𝓕(1_X η)(k(ω-θ)/2π)` and to the plane-wave scattering amplitude, at rate `O(1/r)`.
* `contrast_ae_eq_of_pointSourceBornData`, `norm_bornRecon_sub_fourier_le`: Born-level
  **recovery** of `1_X η` from finite-distance point-source data (uniqueness a.e., explicit
  closed-form reconstruction of `𝓕(1_X η)(ζ)` with noisy `O(δ + 1/r)` stability).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: Monopole point sources and the Green kernel -/

section Green

/-- Monopole point source at `y`: `x ↦ G_k(x - y)`. -/
def pointSource (k : ℝ) (y x : R3) : ℂ :=
  helmholtzGreen3D k (x - y)

/-- Superposition of finitely many monopoles with strengths `a j` at points `y j`. -/
def monopoleField {n : ℕ} (k : ℝ) (a : Fin n → ℂ) (y : Fin n → R3) (x : R3) : ℂ :=
  ∑ j, a j * pointSource k (y j) x

theorem helmholtzGreen3D_neg (k : ℝ) (z : R3) :
    helmholtzGreen3D k (-z) = helmholtzGreen3D k z := by
  unfold helmholtzGreen3D
  rw [norm_neg]

theorem helmholtzGreen3D_sub_comm (k : ℝ) (x y : R3) :
    helmholtzGreen3D k (x - y) = helmholtzGreen3D k (y - x) := by
  rw [← neg_sub, helmholtzGreen3D_neg]

/-- Free-space reciprocity of a monopole: swapping source and receiver leaves the field. -/
theorem pointSource_comm (k : ℝ) (x y : R3) : pointSource k y x = pointSource k x y :=
  helmholtzGreen3D_sub_comm k x y

theorem norm_pointSource (k : ℝ) (y x : R3) :
    ‖pointSource k y x‖ = (4 * Real.pi * ‖x - y‖)⁻¹ :=
  norm_helmholtzGreen3D k (x - y)

theorem norm_helmholtzGreen3D_le {k δ : ℝ} (hδ : 0 < δ) {z : R3} (hz : δ ≤ ‖z‖) :
    ‖helmholtzGreen3D k z‖ ≤ (4 * Real.pi * δ)⁻¹ := by
  rw [norm_helmholtzGreen3D]
  exact inv_anti₀ (by positivity) (by gcongr)

theorem measurable_pointSource (k : ℝ) (y : R3) : Measurable (pointSource k y) :=
  (measurable_helmholtzGreen3D k).comp (measurable_id.sub measurable_const)

/-- A point at distance `> R` from the origin is at distance `≥ ‖x‖ - R > 0` from `X`. -/
theorem le_norm_sub_of_mem {R : ℝ} {X : Set R3} (hXsub : X ⊆ closedBall (0 : R3) R) {x z : R3}
    (hz : z ∈ X) : ‖x‖ - R ≤ ‖x - z‖ := by
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hz
  have := norm_sub_norm_le x z
  linarith

/-- Uniform `L¹` constant: `vol (closedBall 0 R) + R / (2π)`. -/
def greenL1Const (R : ℝ) : ℝ :=
  4 * Real.pi / 3 * R ^ 3 + R / (2 * Real.pi)

theorem greenL1Const_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ greenL1Const R := by
  unfold greenL1Const; positivity

private theorem enorm_le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with h | h
  · exact h.trans le_self_add
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ 1 + a ^ 2 := le_add_self

theorem volume_le_of_subset_closedBall {R : ℝ} (hR : 0 ≤ R) {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    volume X ≤ ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) :=
  (measure_mono hXsub).trans (volume_closedBall_R3 0 hR).le

theorem volume_lt_top_of_subset_closedBall {R : ℝ} (hR : 0 ≤ R) {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) : volume X < ∞ :=
  (volume_le_of_subset_closedBall hR hXsub).trans_lt ENNReal.ofReal_lt_top

/-- **Uniform `L¹(X)` bound of the singular kernel** for every `z ∈ X`. -/
theorem lintegral_enorm_green_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {z : R3} (hz : z ∈ X) :
    ∫⁻ w in X, ‖helmholtzGreen3D k (z - w)‖ₑ ≤ ENNReal.ofReal (greenL1Const R) := by
  calc ∫⁻ w in X, ‖helmholtzGreen3D k (z - w)‖ₑ
      ≤ ∫⁻ w in X, (1 + ‖helmholtzGreen3D k (z - w)‖ₑ ^ 2) :=
        lintegral_mono fun w => enorm_le_one_add_sq _
    _ = volume X + ∫⁻ w in X, ‖helmholtzGreen3D k (z - w)‖ₑ ^ 2 := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) + ENNReal.ofReal (R / (2 * Real.pi)) :=
        add_le_add (volume_le_of_subset_closedBall hR.le hXsub)
          (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXsub hz)
    _ = ENNReal.ofReal (greenL1Const R) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl

theorem integrableOn_green_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {z : R3} (hz : z ∈ X) :
    IntegrableOn (fun w => helmholtzGreen3D k (z - w)) X := by
  refine ⟨((measurable_helmholtzGreen3D k).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
  exact (lintegral_enorm_green_sub_le k hX hR hXsub hz).trans_lt ENNReal.ofReal_lt_top

theorem integral_norm_green_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {z : R3} (hz : z ∈ X) :
    ∫ w in X, ‖helmholtzGreen3D k (z - w)‖ ≤ greenL1Const R := by
  have hm : AEStronglyMeasurable (fun w => helmholtzGreen3D k (z - w)) (volume.restrict X) :=
    ((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hm]
  exact ENNReal.toReal_le_of_le_ofReal (greenL1Const_nonneg hR.le)
    (lintegral_enorm_green_sub_le k hX hR hXsub hz)

/-- Kernel times a bounded measurable function is integrable on `X`, for `z ∈ X`. -/
theorem integrableOn_green_mul (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {z : R3} (hz : z ∈ X) {h : R3 → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict X)) {C : ℝ} (hC : ∀ w ∈ X, ‖h w‖ ≤ C) :
    IntegrableOn (fun w => helmholtzGreen3D k (z - w) * h w) X :=
  (integrableOn_green_sub k hX hR hXsub hz).mul_bdd hh
    ((ae_restrict_mem hX).mono fun w hw => hC w hw)

/-- `‖∫_X G_k(z - w) h(w) dw‖ ≤ greenL1Const R · C` whenever `‖h‖ ≤ C` on `X` and `z ∈ X`. -/
theorem norm_integral_green_mul_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {z : R3} (hz : z ∈ X) {h : R3 → ℂ}
    {C : ℝ} (hC : ∀ w ∈ X, ‖h w‖ ≤ C) :
    ‖∫ w in X, helmholtzGreen3D k (z - w) * h w‖ ≤ greenL1Const R * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
  calc ‖∫ w in X, helmholtzGreen3D k (z - w) * h w‖
      ≤ ∫ w in X, ‖helmholtzGreen3D k (z - w)‖ * C := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_green_sub k hX hR hXsub hz).norm.mul_const C) ?_
        filter_upwards [ae_restrict_mem hX] with w hw
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg _)
    _ = (∫ w in X, ‖helmholtzGreen3D k (z - w)‖) * C := integral_mul_const C _
    _ ≤ greenL1Const R * C :=
        mul_le_mul_of_nonneg_right (integral_norm_green_sub_le k hX hR hXsub hz) hC0

/-- For an exterior point `R < ‖x‖`, the kernel `G_k(x - ·)` is bounded on `X`. -/
theorem norm_green_sub_le_of_exterior (k : ℝ) {R : ℝ} {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) {x : R3} (hx : R < ‖x‖) {z : R3} (hz : z ∈ X) :
    ‖helmholtzGreen3D k (x - z)‖ ≤ (4 * Real.pi * (‖x‖ - R))⁻¹ :=
  norm_helmholtzGreen3D_le (sub_pos.mpr hx) (le_norm_sub_of_mem hXsub hz)

theorem integrableOn_green_mul_of_exterior (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : R3) R) {x : R3} (hx : R < ‖x‖) {h : R3 → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict X)) {C : ℝ} (hC : ∀ w ∈ X, ‖h w‖ ≤ C) :
    IntegrableOn (fun w => helmholtzGreen3D k (x - w) * h w) X := by
  have hconst : IntegrableOn (fun _ : R3 => (4 * Real.pi * (‖x‖ - R))⁻¹ * C) X :=
    integrableOn_const (volume_lt_top_of_subset_closedBall hR hXsub).ne
  refine Integrable.mono' hconst ?_ ?_
  · exact (((measurable_helmholtzGreen3D k).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict).mul hh
  · filter_upwards [ae_restrict_mem hX] with w hw
    rw [norm_mul]
    exact mul_le_mul (norm_green_sub_le_of_exterior k hXsub hx hw) (hC w hw) (norm_nonneg _)
      (by have := sub_pos.mpr hx; positivity)

end Green
/-! ### Section 2: Lippmann–Schwinger total fields and reciprocity -/

section Reciprocity

/-- `u` solves the pointwise Lippmann–Schwinger equation with incident field `f` and contrast `η`
on `X`, at **every** point of `ℝ³`. -/
def IsLSSolution (k : ℝ) (X : Set R3) (η f u : R3 → ℂ) : Prop :=
  ∀ x, u x = f x + (k : ℂ) ^ 2 * ∫ z in X, helmholtzGreen3D k (x - z) * (η z * u z)

/-- The volume potential `V[h](x) = ∫_X G_k(x - z) h(z) dz`. -/
def volPot (k : ℝ) (X : Set R3) (h : R3 → ℂ) (x : R3) : ℂ :=
  ∫ z in X, helmholtzGreen3D k (x - z) * h z

theorem enorm_le_ofReal_of_norm_le {a : ℂ} {P : ℝ} (h : ‖a‖ ≤ P) : ‖a‖ₑ ≤ ENNReal.ofReal P := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- A bounded a.e.-strongly measurable function is integrable on a bounded `X`. -/
theorem integrableOn_of_norm_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {h : R3 → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict X)) {C : ℝ} (hC : ∀ w ∈ X, ‖h w‖ ≤ C) :
    IntegrableOn h X := by
  have hconst : IntegrableOn (fun _ : R3 => C) X :=
    integrableOn_const (volume_lt_top_of_subset_closedBall hR hXsub).ne
  refine Integrable.mono' hconst hh ?_
  filter_upwards [ae_restrict_mem hX] with w hw
  exact hC w hw

theorem measurable_volPot_integrand (k : ℝ) {h : R3 → ℂ} (hh : Measurable h) :
    Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2) * h p.2) :=
  ((measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)).mul
    (hh.comp measurable_snd)

theorem stronglyMeasurable_volPot (k : ℝ) (X : Set R3) {h : R3 → ℂ} (hh : Measurable h) :
    StronglyMeasurable (volPot k X h) :=
  (measurable_volPot_integrand k hh).stronglyMeasurable.integral_prod_right'

/-- Uniform bound of the volume potential on `X`. -/
theorem norm_volPot_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {h : R3 → ℂ} {C : ℝ}
    (hC : ∀ w ∈ X, ‖h w‖ ≤ C) {z : R3} (hz : z ∈ X) :
    ‖volPot k X h z‖ ≤ greenL1Const R * C :=
  norm_integral_green_mul_le k hX hR hXsub hz hC

/-- The double-layer integrand `G_k(z - w) p(w) q(z)` is integrable on `X × X`. -/
theorem integrable_doubleKernel (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {p q : R3 → ℂ} (hp : Measurable p)
    (hq : Measurable q) {P Q : ℝ} (hP : ∀ w ∈ X, ‖p w‖ ≤ P) (hQ : ∀ w ∈ X, ‖q w‖ ≤ Q) :
    Integrable (Function.uncurry fun z w => helmholtzGreen3D k (z - w) * p w * q z)
      ((volume.restrict X).prod (volume.restrict X)) := by
  refine ⟨(((measurable_volPot_integrand k hp).mul
    (hq.comp measurable_fst))).aestronglyMeasurable, ?_⟩
  have hfin : volume X < ∞ := volume_lt_top_of_subset_closedBall hR.le hXsub
  unfold HasFiniteIntegral
  calc ∫⁻ zw, ‖Function.uncurry (fun z w => helmholtzGreen3D k (z - w) * p w * q z) zw‖ₑ
        ∂((volume.restrict X).prod (volume.restrict X))
      ≤ ∫⁻ z in X, ∫⁻ w in X, ‖helmholtzGreen3D k (z - w) * p w * q z‖ₑ :=
        lintegral_prod_le _
    _ ≤ ∫⁻ _z in X, ENNReal.ofReal (greenL1Const R) * ENNReal.ofReal (P * Q) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with z hz
        calc ∫⁻ w in X, ‖helmholtzGreen3D k (z - w) * p w * q z‖ₑ
            ≤ ∫⁻ w in X, ‖helmholtzGreen3D k (z - w)‖ₑ * ENNReal.ofReal (P * Q) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem hX] with w hw
              rw [eNorm_mul, eNorm_mul, mul_assoc]
              gcongr
              have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP w hw)
              rw [ENNReal.ofReal_mul hP0]
              exact mul_le_mul' (enorm_le_ofReal_of_norm_le (hP w hw))
                (enorm_le_ofReal_of_norm_le (hQ z hz))
          _ = (∫⁻ w in X, ‖helmholtzGreen3D k (z - w)‖ₑ) * ENNReal.ofReal (P * Q) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (greenL1Const R) * ENNReal.ofReal (P * Q) := by
              gcongr
              exact lintegral_enorm_green_sub_le k hX hR hXsub hz
    _ = (ENNReal.ofReal (greenL1Const R) * ENNReal.ofReal (P * Q)) * volume X := by
        rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top) hfin

/-- **Symmetry of the double layer:** `∫_X V[η p] η q = ∫_X V[η q] η p`. -/
theorem integral_volPot_mul_symm (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {p q : R3 → ℂ} (hp : Measurable p)
    (hq : Measurable q) {P Q : ℝ} (hP : ∀ w ∈ X, ‖p w‖ ≤ P) (hQ : ∀ w ∈ X, ‖q w‖ ≤ Q) :
    ∫ z in X, volPot k X p z * q z = ∫ z in X, volPot k X q z * p z := by
  have hint := integrable_doubleKernel k hX hR hXsub hq hp hQ hP
  calc ∫ z in X, volPot k X p z * q z
      = ∫ z in X, ∫ w in X, helmholtzGreen3D k (z - w) * p w * q z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [volPot]
        rw [← integral_mul_const]
    _ = ∫ w in X, ∫ z in X, helmholtzGreen3D k (w - z) * q z * p w := by
        rw [integral_integral_swap hint]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only
        rw [helmholtzGreen3D_sub_comm k z w]
        ring
    _ = ∫ z in X, volPot k X q z * p z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [volPot]
        rw [← integral_mul_const]

/-- **Reciprocity of the total Green function.** If `u_x, u_y` are total fields of the monopoles
at `x, y` that are measurable and bounded on `X` (true for points off `closedBall 0 R`), then
`G_tot(x, y) := u_y(x) = u_x(y) =: G_tot(y, x)`. The contrast is any bounded measurable complex
function (scalar contrasts act by multiplication, so are symmetric); no smallness is assumed. -/
theorem totalGreen_reciprocity (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) {x y : R3} {ux uy : R3 → ℂ}
    (hux : Measurable ux) (huy : Measurable uy) {B : ℝ} (hBx : ∀ z ∈ X, ‖ux z‖ ≤ B)
    (hBy : ∀ z ∈ X, ‖uy z‖ ≤ B) (hsx : IsLSSolution k X η (pointSource k x) ux)
    (hsy : IsLSSolution k X η (pointSource k y) uy) :
    uy x = ux y := by
  have hpx : ∀ w ∈ X, ‖η w * ux w‖ ≤ M * B := fun w hw => by
    rw [norm_mul]; exact mul_le_mul (hη w hw) (hBx w hw) (norm_nonneg _)
      ((norm_nonneg _).trans (hη w hw))
  have hpy : ∀ w ∈ X, ‖η w * uy w‖ ≤ M * B := fun w hw => by
    rw [norm_mul]; exact mul_le_mul (hη w hw) (hBy w hw) (norm_nonneg _)
      ((norm_nonneg _).trans (hη w hw))
  have key : ∀ (a : R3) (ua ub : R3 → ℂ), Measurable ua → Measurable ub →
      (∀ w ∈ X, ‖η w * ua w‖ ≤ M * B) → (∀ w ∈ X, ‖ub w‖ ≤ B) → (∀ w ∈ X, ‖ua w‖ ≤ B) →
      IsLSSolution k X η (pointSource k a) ua →
      ∫ z in X, helmholtzGreen3D k (a - z) * (η z * ub z) =
        (∫ z in X, ua z * (η z * ub z)) -
          (k : ℂ) ^ 2 * ∫ z in X, volPot k X (fun w => η w * ua w) z * (η z * ub z) := by
    intro a ua ub hua hub hpa hBb hBa hsa
    have hpb : ∀ w ∈ X, ‖η w * ub w‖ ≤ M * B := fun w hw => by
      rw [norm_mul]; exact mul_le_mul (hη w hw) (hBb w hw) (norm_nonneg _)
        ((norm_nonneg _).trans (hη w hw))
    have hGa : ∀ z, helmholtzGreen3D k (a - z) =
        ua z - (k : ℂ) ^ 2 * volPot k X (fun w => η w * ua w) z := fun z => by
      rw [hsa z, pointSource, helmholtzGreen3D_sub_comm k a z]; simp only [volPot]; ring
    have hi1 : IntegrableOn (fun z => ua z * (η z * ub z)) X := by
      refine integrableOn_of_norm_le hX hR.le hXsub
        (hua.mul (hηm.mul hub)).aestronglyMeasurable (C := B * (M * B)) fun w hw => ?_
      rw [norm_mul]; exact mul_le_mul (hBa w hw) (hpb w hw) (norm_nonneg _)
        ((norm_nonneg _).trans (hBa w hw))
    have hi2 : IntegrableOn
        (fun z => volPot k X (fun w => η w * ua w) z * (η z * ub z)) X := by
      refine integrableOn_of_norm_le hX hR.le hXsub
        ((stronglyMeasurable_volPot k X (hηm.mul hua)).aestronglyMeasurable.mul
          (hηm.mul hub).aestronglyMeasurable) (C := greenL1Const R * (M * B) * (M * B))
        fun w hw => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_volPot_le k hX hR hXsub hpa hw) (hpb w hw)
        (norm_nonneg _) (mul_nonneg (greenL1Const_nonneg hR.le)
          ((norm_nonneg _).trans (hpa w hw)))
    calc ∫ z in X, helmholtzGreen3D k (a - z) * (η z * ub z)
        = ∫ z in X, (ua z * (η z * ub z) - (k : ℂ) ^ 2 *
            (volPot k X (fun w => η w * ua w) z * (η z * ub z))) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [hGa z]; ring
      _ = _ := by rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul]
  have e1 := hsy x
  have e2 := hsx y
  rw [key x ux uy hux huy hpx hBy hBx hsx] at e1
  rw [key y uy ux huy hux hpy hBx hBy hsy] at e2
  have hsym := integral_volPot_mul_symm k hX hR hXsub (hηm.mul hux) (hηm.mul huy) hpx hpy
  have hc : ∫ z in X, ux z * (η z * uy z) = ∫ z in X, uy z * (η z * ux z) :=
    integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have hs2 : ∫ z in X, volPot k X (fun w => η w * ux w) z * (η z * uy z) =
      ∫ z in X, volPot k X (fun w => η w * uy w) z * (η z * ux z) := hsym
  rw [e1, e2, hc, hs2, pointSource, pointSource, helmholtzGreen3D_sub_comm k x y]

end Reciprocity
/-! ### Section 3: Stability and uniqueness under a contraction condition -/

section Stability

/-- Contraction factor `q = k² M ‖G_k‖_{L¹-unif}`. -/
def contractionFactor (k M R : ℝ) : ℝ :=
  k ^ 2 * M * greenL1Const R

theorem IsLSSolution.const_mul {k : ℝ} {X : Set R3} {η f u : R3 → ℂ}
    (hs : IsLSSolution k X η f u) (c : ℂ) :
    IsLSSolution k X η (fun x => c * f x) (fun x => c * u x) := by
  intro x
  have hfun : (fun z => helmholtzGreen3D k (x - z) * (η z * (c * u z))) =
      fun z => c * (helmholtzGreen3D k (x - z) * (η z * u z)) := by
    funext z; ring
  simp only
  rw [hfun, integral_const_mul, hs x]
  ring

/-- Difference identity of two solutions on `X`. -/
theorem IsLSSolution.sub_eq (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) {f g u v : R3 → ℂ} (hu : Measurable u) (hv : Measurable v) {B : ℝ}
    (hBu : ∀ z ∈ X, ‖u z‖ ≤ B) (hBv : ∀ z ∈ X, ‖v z‖ ≤ B) (hsu : IsLSSolution k X η f u)
    (hsv : IsLSSolution k X η g v) {z : R3} (hz : z ∈ X) :
    u z - v z = (f z - g z) + (k : ℂ) ^ 2 * volPot k X (fun w => η w * (u w - v w)) z := by
  have hb : ∀ {h : R3 → ℂ}, (∀ w ∈ X, ‖h w‖ ≤ B) → ∀ w ∈ X, ‖η w * h w‖ ≤ M * B :=
    fun {h} hh w hw => by
      rw [norm_mul]; exact mul_le_mul (hη w hw) (hh w hw) (norm_nonneg _)
        ((norm_nonneg _).trans (hη w hw))
  have i1 : IntegrableOn (fun w => helmholtzGreen3D k (z - w) * (η w * u w)) X :=
    integrableOn_green_mul k hX hR hXsub hz (hηm.mul hu).aestronglyMeasurable (hb hBu)
  have i2 : IntegrableOn (fun w => helmholtzGreen3D k (z - w) * (η w * v w)) X :=
    integrableOn_green_mul k hX hR hXsub hz (hηm.mul hv).aestronglyMeasurable (hb hBv)
  have hfun : (fun w => helmholtzGreen3D k (z - w) * (η w * (u w - v w))) =
      fun w => helmholtzGreen3D k (z - w) * (η w * u w) -
        helmholtzGreen3D k (z - w) * (η w * v w) := by
    funext w; ring
  rw [hsu z, hsv z, volPot]
  simp only [hfun]
  rw [integral_sub i1 i2]
  ring

/-- **Lipschitz stability:** under `q = k² M greenL1Const R < 1`, bounded measurable solutions
with incident fields `ε`-close on `X` are `ε / (1 - q)`-close on `X`. -/
theorem norm_sub_le_of_contraction (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) (hq : contractionFactor k M R < 1) {f g u v : R3 → ℂ}
    (hu : Measurable u) (hv : Measurable v) {B : ℝ} (hBu : ∀ z ∈ X, ‖u z‖ ≤ B)
    (hBv : ∀ z ∈ X, ‖v z‖ ≤ B) (hsu : IsLSSolution k X η f u) (hsv : IsLSSolution k X η g v)
    {ε : ℝ} (hε : ∀ z ∈ X, ‖f z - g z‖ ≤ ε) :
    ∀ z ∈ X, ‖u z - v z‖ ≤ ε / (1 - contractionFactor k M R) := by
  intro z0 hz0
  set q := contractionFactor k M R with hqdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hη z0 hz0)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε z0 hz0)
  have hq0 : 0 ≤ q := by
    rw [hqdef, contractionFactor]
    exact mul_nonneg (mul_nonneg (sq_nonneg k) hM0) (greenL1Const_nonneg hR.le)
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have step : ∀ D : ℝ, (∀ w ∈ X, ‖u w - v w‖ ≤ D) → ∀ z ∈ X, ‖u z - v z‖ ≤ ε + q * D := by
    intro D hD z hz
    have hbd : ∀ w ∈ X, ‖η w * (u w - v w)‖ ≤ M * D := fun w hw => by
      rw [norm_mul]; exact mul_le_mul (hη w hw) (hD w hw) (norm_nonneg _) hM0
    rw [IsLSSolution.sub_eq k hX hR hXsub hηm hη hu hv hBu hBv hsu hsv hz]
    refine (norm_add_le _ _).trans (add_le_add (hε z hz) ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc k ^ 2 * ‖volPot k X (fun w => η w * (u w - v w)) z‖
        ≤ k ^ 2 * (greenL1Const R * (M * D)) :=
          mul_le_mul_of_nonneg_left (norm_volPot_le k hX hR hXsub hbd hz) (sq_nonneg k)
      _ = q * D := by rw [hqdef, contractionFactor]; ring
  have hind : ∀ n : ℕ, ∀ z ∈ X, ‖u z - v z‖ ≤ ε / (1 - q) + q ^ n * (2 * B) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hpos : 0 ≤ ε / (1 - q) := div_nonneg hε0 h1q.le
      calc ‖u z - v z‖ ≤ ‖u z‖ + ‖v z‖ := norm_sub_le _ _
        _ ≤ 2 * B := by linarith [hBu z hz, hBv z hz]
        _ ≤ ε / (1 - q) + q ^ 0 * (2 * B) := by rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      intro z hz
      refine (step _ ih z hz).trans (le_of_eq ?_)
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => ε / (1 - q) + q ^ n * (2 * B)) atTop
      (𝓝 (ε / (1 - q) + 0 * (2 * B))) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const _)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hind n z0 hz0

/-- **Uniqueness:** under the contraction condition, solutions with the same incident field
agree on `X`, hence everywhere. -/
theorem eq_of_contraction (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) (hq : contractionFactor k M R < 1) {f u v : R3 → ℂ}
    (hu : Measurable u) (hv : Measurable v) {B : ℝ} (hBu : ∀ z ∈ X, ‖u z‖ ≤ B)
    (hBv : ∀ z ∈ X, ‖v z‖ ≤ B) (hsu : IsLSSolution k X η f u) (hsv : IsLSSolution k X η f v) :
    u = v := by
  have hEq : ∀ z ∈ X, u z = v z := fun z hz => by
    have h := norm_sub_le_of_contraction k hX hR hXsub hηm hη hq hu hv hBu hBv hsu hsv
      (ε := 0) (fun w _ => by simp) z hz
    rw [zero_div] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  funext x
  rw [hsu x, hsv x]
  congr 2
  refine setIntegral_congr_fun hX fun z hz => ?_
  simp only [hEq z hz]

end Stability

/-! ### Section 4: Near-to-far kernel asymptotics -/

section FarKernel

/-- Far-field normalization `4π r e^{-ikr}`. -/
def farNorm (k r : ℝ) : ℂ :=
  ((4 * Real.pi * r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))

theorem norm_farNorm (k : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖farNorm k r‖ = 4 * Real.pi * r := by
  unfold farNorm
  have harg : -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Far-field rate constant `2R + |k| R²`. -/
def farConst (k R : ℝ) : ℝ :=
  2 * R + |k| * R ^ 2

theorem farConst_nonneg (k : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ farConst k R := by
  unfold farConst; positivity

theorem norm_ofReal_mul_expI_sub_expI_le (a φ ψ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ)‖ ≤
      |a - 1| + |φ - ψ| := by
  have he : Complex.exp (Complex.I * ψ) * Complex.exp (Complex.I * ((φ - ψ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * φ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : (a : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ) =
      ((a - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * φ) +
        Complex.exp (Complex.I * ψ) * (Complex.exp (Complex.I * ((φ - ψ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, he]; push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-- **Explicit near-to-far kernel bound:** for a unit direction `θ`, `‖x‖ ≤ R` and `r ≥ 2R`,
`‖4πr e^{-ikr} G_k(x - rθ) - e^{-ik⟨x,θ⟩}‖ ≤ (2R + |k|R²)/r`. -/
theorem norm_farKernel_sub_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r) (hr0 : 0 < r)
    {θ : R3} (hθ : ‖θ‖ = 1) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖farNorm k r * helmholtzGreen3D k (x - r • θ) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ)))‖ ≤ farConst k R / r := by
  set d := ‖x - r • θ‖ with hd
  set c := ⟪x, θ⟫ with hc
  have hrθ : ‖r • θ‖ = r := by rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  have hdlo : r - ‖x‖ ≤ d := by
    have := norm_sub_norm_le (r • θ) x
    rw [hrθ, norm_sub_rev] at this; exact this
  have hdhi : d ≤ r + ‖x‖ := by
    have := norm_sub_le x (r • θ); rw [hrθ] at this; linarith
  have hd0 : 0 < d := by linarith [norm_nonneg x]
  have hd2 : d ^ 2 = r ^ 2 - 2 * r * c + ‖x‖ ^ 2 := by
    rw [hd, @norm_sub_sq_real, real_inner_smul_right, hrθ, ← hc]; ring
  have hcx : |c| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x θ; rwa [hθ, mul_one] at this
  have hcx' : c ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg c) hcx 2
  have hc_le : c ≤ ‖x‖ := (le_abs_self c).trans hcx
  -- phase error `|d - (r - c)| ≤ R² / r`
  have hprod : (d - (r - c)) * (d + (r - c)) = ‖x‖ ^ 2 - c ^ 2 := by
    have : (d - (r - c)) * (d + (r - c)) = d ^ 2 - (r - c) ^ 2 := by ring
    rw [this, hd2]; ring
  have hsum : r ≤ d + (r - c) := by linarith
  have hnum : ‖x‖ ^ 2 - c ^ 2 ≤ R ^ 2 := by
    have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [sq_nonneg c]
  have hds0 : 0 ≤ d - (r - c) := by
    by_contra hneg
    push Not at hneg
    have : (d - (r - c)) * (d + (r - c)) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have hphase : |d - (r - c)| ≤ R ^ 2 / r := by
    rw [abs_of_nonneg hds0, le_div_iff₀ hr0]
    calc (d - (r - c)) * r ≤ (d - (r - c)) * (d + (r - c)) :=
          mul_le_mul_of_nonneg_left hsum hds0
      _ ≤ R ^ 2 := by rw [hprod]; exact hnum
  -- amplitude error `|r/d - 1| ≤ 2R / r`
  have hamp : |r / d - 1| ≤ 2 * R / r := by
    rw [div_sub_one hd0.ne', abs_div, abs_of_pos hd0, div_le_div_iff₀ hd0 hr0]
    have h1 : |r - d| ≤ R := by
      rw [abs_le]; constructor <;> linarith
    calc |r - d| * r ≤ R * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ ≤ R * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hR
      _ = 2 * R * d := by ring
  -- rewrite the normalized kernel as `(r/d) e^{ik(d - r)}`
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  have hK : farNorm k r * helmholtzGreen3D k (x - r • θ) =
      ((r / d : ℝ) : ℂ) * Complex.exp (Complex.I * ((k * (d - r) : ℝ) : ℂ)) := by
    unfold farNorm helmholtzGreen3D
    rw [← hd]
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (d : ℂ)) =
          Complex.exp (Complex.I * ((k * (d - r) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]
    push_cast
    field_simp
  have hT : Complex.exp (-(Complex.I * (k : ℂ) * (c : ℂ))) =
      Complex.exp (Complex.I * ((-(k * c) : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hK, hT]
  refine (norm_ofReal_mul_expI_sub_expI_le _ _ _).trans ?_
  have hph : |k * (d - r) - -(k * c)| ≤ |k| * (R ^ 2 / r) := by
    have : k * (d - r) - -(k * c) = k * (d - (r - c)) := by ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_left hphase (abs_nonneg k)
  calc |r / d - 1| + |k * (d - r) - -(k * c)| ≤ 2 * R / r + |k| * (R ^ 2 / r) :=
        add_le_add hamp hph
    _ = farConst k R / r := by unfold farConst; ring

/-- Receiver-side form: `‖4πr e^{-ikr} G_k(rω - z) - e^{-ik⟨z,ω⟩}‖ ≤ (2R + |k|R²)/r`. -/
theorem norm_farKernel_receiver_sub_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {ω : R3} (hω : ‖ω‖ = 1) {z : R3} (hz : ‖z‖ ≤ R) :
    ‖farNorm k r * helmholtzGreen3D k (r • ω - z) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω⟫ : ℂ)))‖ ≤ farConst k R / r := by
  rw [helmholtzGreen3D_sub_comm]
  exact norm_farKernel_sub_le k hR hr hr0 hω hz

/-- Source-side form: a monopole at `-rθ`, normalized, approaches the plane wave `e^{ik⟨x,θ⟩}`. -/
theorem norm_farSource_sub_planeWave_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {θ : R3} (hθ : ‖θ‖ = 1) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖farNorm k r * pointSource k (-(r • θ)) x - planeWaveFun k θ x‖ ≤ farConst k R / r := by
  have hθ' : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
  have h := norm_farKernel_sub_le k hR hr hr0 hθ' hx
  have h1 : pointSource k (-(r • θ)) x = helmholtzGreen3D k (x - r • -θ) := by
    rw [pointSource, smul_neg]
  have h2 : planeWaveFun k θ x = Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, -θ⟫ : ℂ))) := by
    rw [planeWaveFun, inner_neg_right]; push_cast; ring_nf
  rw [h1, h2]
  exact h

theorem norm_farSource_le (k : ℝ) {R r : ℝ} (hR : 0 ≤ R) (hr : 2 * R ≤ r) (hr0 : 0 < r)
    {θ : R3} (hθ : ‖θ‖ = 1) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖farNorm k r * pointSource k (-(r • θ)) x‖ ≤ 1 + farConst k R / r := by
  have h := norm_farSource_sub_planeWave_le k hR hr hr0 hθ hx
  have h1 : ‖planeWaveFun k θ x‖ = 1 := norm_planeWaveFun k θ x
  calc ‖farNorm k r * pointSource k (-(r • θ)) x‖
      ≤ ‖planeWaveFun k θ x‖ + ‖farNorm k r * pointSource k (-(r • θ)) x - planeWaveFun k θ x‖ :=
        norm_le_insert' _ _
    _ ≤ 1 + farConst k R / r := by rw [h1]; linarith

end FarKernel

/-! ### Section 5: Near-to-far limit of the total field -/

section NearToFar

/-- **Near-to-far limit, explicit rate.** Under the contraction condition, the normalized total
field of the monopole at `-rθ` is `O(1/r)`-close on `X` to the plane-wave total field `u_θ`. -/
theorem norm_normalizedTotalField_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) (hq : contractionFactor k M R < 1) {r : ℝ} (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {θ : R3} (hθ : ‖θ‖ = 1) {ur uθ : R3 → ℂ} (hur : Measurable ur)
    (huθ : Measurable uθ) {B : ℝ} (hBr : ∀ z ∈ X, ‖farNorm k r * ur z‖ ≤ B)
    (hBθ : ∀ z ∈ X, ‖uθ z‖ ≤ B) (hsr : IsLSSolution k X η (pointSource k (-(r • θ))) ur)
    (hsθ : IsLSSolution k X η (planeWaveFun k θ) uθ) :
    ∀ z ∈ X, ‖farNorm k r * ur z - uθ z‖ ≤
      farConst k R / r / (1 - contractionFactor k M R) := by
  refine norm_sub_le_of_contraction k hX hR hXsub hηm hη hq (measurable_const.mul hur) huθ
    hBr hBθ (hsr.const_mul (farNorm k r)) hsθ fun z hz => ?_
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hz
  exact norm_farSource_sub_planeWave_le k hR.le hr hr0 hθ hzR

/-- **Near-to-far limit** `r → ∞`: normalized point-source total fields converge to the
plane-wave total field at every point of `X`. -/
theorem tendsto_normalizedTotalField (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) (hq : contractionFactor k M R < 1) {θ : R3} (hθ : ‖θ‖ = 1)
    {U : ℝ → R3 → ℂ} {uθ : R3 → ℂ} (hU : ∀ r, Measurable (U r)) (huθ : Measurable uθ)
    (hUB : ∀ r, ∃ B, ∀ z ∈ X, ‖U r z‖ ≤ B) {Bθ : ℝ} (hBθ : ∀ z ∈ X, ‖uθ z‖ ≤ Bθ)
    (hsU : ∀ r, IsLSSolution k X η (pointSource k (-(r • θ))) (U r))
    (hsθ : IsLSSolution k X η (planeWaveFun k θ) uθ) {z : R3} (hz : z ∈ X) :
    Tendsto (fun r => farNorm k r * U r z) atTop (𝓝 (uθ z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ => farConst k R * r⁻¹ / (1 - contractionFactor k M R)) atTop
      (𝓝 (farConst k R * 0 / (1 - contractionFactor k M R))) :=
    (tendsto_inv_atTop_zero.const_mul _).div_const _
  rw [mul_zero, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 * R), eventually_gt_atTop 0] with r hr hr0
  obtain ⟨B, hB⟩ := hUB r
  have h := norm_normalizedTotalField_sub_le k hX hR hXsub hηm hη hq hr hr0 hθ (hU r) huθ
    (B := max (‖farNorm k r‖ * B) Bθ)
    (fun w hw => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg _)).trans (le_max_left _ _))
    (fun w hw => (hBθ w hw).trans (le_max_right _ _)) (hsU r) hsθ z hz
  simpa [div_eq_mul_inv] using h

end NearToFar

/-! ### Section 6: Two-sided finite-distance point-source data -/

section Data

/-- Born point-source data: source `y`, receiver `x`, `k² ∫_X G_k(x - z) η(z) G_k(z - y) dz`. -/
def bornPS (k : ℝ) (X : Set R3) (η : R3 → ℂ) (x y : R3) : ℂ :=
  (k : ℂ) ^ 2 * ∫ z in X, helmholtzGreen3D k (x - z) * (η z * pointSource k y z)

/-- Normalized two-sided Born data: receiver `rω`, source `-rθ`. -/
def bornData (k : ℝ) (X : Set R3) (η : R3 → ℂ) (r : ℝ) (ω θ : R3) : ℂ :=
  farNorm k r ^ 2 * bornPS k X η (r • ω) (-(r • θ))

/-- The Born far-field limit `k² ∫_X e^{-ik⟨z, ω - θ⟩} η(z) dz`. -/
def bornLimit (k : ℝ) (X : Set R3) (η : R3 → ℂ) (ω θ : R3) : ℂ :=
  (k : ℂ) ^ 2 * ∫ z in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω - θ⟫ : ℂ))) * η z

/-- **Monopole witness:** in the forward direction the Born limit is `k²` times the total contrast
(the monopole moment). -/
theorem bornLimit_self (k : ℝ) (X : Set R3) (η : R3 → ℂ) (ω : R3) :
    bornLimit k X η ω ω = (k : ℂ) ^ 2 * ∫ z in X, η z := by
  simp [bornLimit]

theorem measurable_farKernel_receiver (k r : ℝ) (ω : R3) :
    Measurable fun z : R3 => farNorm k r * helmholtzGreen3D k (r • ω - z) :=
  measurable_const.mul ((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id))

theorem measurable_farExp (k : ℝ) (v : R3) :
    Measurable fun z : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, v⟫ : ℂ))) := by
  fun_prop

theorem norm_farExp (k : ℝ) (z v : R3) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, v⟫ : ℂ)))‖ = 1 := by
  have harg : -(Complex.I * (k : ℂ) * (⟪z, v⟫ : ℂ)) = ((-(k * ⟪z, v⟫)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- **Born near-to-far, explicit rate:** two-sided finite-distance Born point-source data
approach the Born far-field limit at rate `O(1/r)`. -/
theorem norm_bornData_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) {r : ℝ} (hr : 2 * R ≤ r) (hr0 : 0 < r) {ω θ : R3}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖bornData k X η r ω θ - bornLimit k X η ω θ‖ ≤
      k ^ 2 * (M * (farConst k R / r * (2 + farConst k R / r)) * volume.real X) := by
  set e := farConst k R / r with he
  have he0 : 0 ≤ e := div_nonneg (farConst_nonneg k hR.le) hr0.le
  set K1 : R3 → ℂ := fun z => farNorm k r * helmholtzGreen3D k (r • ω - z)
  set K2 : R3 → ℂ := fun z => farNorm k r * pointSource k (-(r • θ)) z
  set E1 : R3 → ℂ := fun z => Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω⟫ : ℂ)))
  have hmemR : ∀ z ∈ X, ‖z‖ ≤ R := fun z hz => by
    simpa [mem_closedBall, dist_zero_right] using hXsub hz
  have hK1 : ∀ z ∈ X, ‖K1 z - E1 z‖ ≤ e := fun z hz =>
    norm_farKernel_receiver_sub_le k hR.le hr hr0 hω (hmemR z hz)
  have hK2 : ∀ z ∈ X, ‖K2 z - planeWaveFun k θ z‖ ≤ e := fun z hz =>
    norm_farSource_sub_planeWave_le k hR.le hr hr0 hθ (hmemR z hz)
  have hK2b : ∀ z ∈ X, ‖K2 z‖ ≤ 1 + e := fun z hz =>
    norm_farSource_le k hR.le hr hr0 hθ (hmemR z hz)
  have hE1 : ∀ z ∈ X, ‖E1 z‖ ≤ 1 := fun z _ => (norm_farExp k z ω).le
  have hK1b : ∀ z ∈ X, ‖K1 z‖ ≤ 1 + e := fun z hz => by
    have := norm_le_insert' (K1 z) (E1 z); linarith [hK1 z hz, hE1 z hz]
  have hprod : ∀ z, E1 z * planeWaveFun k θ z =
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω - θ⟫ : ℂ))) := fun z => by
    simp only [E1, planeWaveFun]
    rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
  have hD : bornData k X η r ω θ = (k : ℂ) ^ 2 * ∫ z in X, K1 z * (η z * K2 z) := by
    simp only [bornData, bornPS, K1, K2]
    rw [← mul_assoc, mul_comm (farNorm k r ^ 2), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  have hL : bornLimit k X η ω θ =
      (k : ℂ) ^ 2 * ∫ z in X, E1 z * (η z * planeWaveFun k θ z) := by
    simp only [bornLimit]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← hprod z]; ring
  have hmK1 : Measurable K1 := measurable_farKernel_receiver k r ω
  have hmK2 : Measurable K2 := measurable_const.mul (measurable_pointSource k _)
  have hmE1 : Measurable E1 := measurable_farExp k ω
  have hmP : Measurable (planeWaveFun k θ) := (continuous_planeWaveFun k θ).measurable
  have hb : ∀ {a b c : R3 → ℂ} {A C : ℝ}, (∀ z ∈ X, ‖a z‖ ≤ A) → (∀ z ∈ X, ‖c z‖ ≤ C) →
      ∀ z ∈ X, ‖a z * (η z * c z)‖ ≤ A * (M * C) := fun {a b c A C} ha hc z hz => by
    rw [norm_mul, norm_mul]
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (ha z hz)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hη z hz)
    exact mul_le_mul (ha z hz) (mul_le_mul (hη z hz) (hc z hz) (norm_nonneg _) hM0)
      (by positivity) hA0
  have i1 : IntegrableOn (fun z => K1 z * (η z * K2 z)) X :=
    integrableOn_of_norm_le hX hR.le hXsub (hmK1.mul (hηm.mul hmK2)).aestronglyMeasurable
      (hb (b := K1) hK1b hK2b)
  have i2 : IntegrableOn (fun z => E1 z * (η z * planeWaveFun k θ z)) X :=
    integrableOn_of_norm_le hX hR.le hXsub (hmE1.mul (hηm.mul hmP)).aestronglyMeasurable
      (hb (b := K1) hE1 (fun z _ => (norm_planeWaveFun k θ z).le))
  rw [hD, hL, ← mul_sub, ← integral_sub i1 i2, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  refine norm_setIntegral_le_of_norm_le_const
    (volume_lt_top_of_subset_closedBall hR.le hXsub) fun z hz => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hη z hz)
  have hsplit : K1 z * (η z * K2 z) - E1 z * (η z * planeWaveFun k θ z) =
      η z * ((K1 z - E1 z) * K2 z + E1 z * (K2 z - planeWaveFun k θ z)) := by ring
  rw [hsplit, norm_mul]
  refine mul_le_mul (hη z hz) ?_ (norm_nonneg _) hM0
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (K1 z - E1 z), norm_mul (E1 z)]
  calc ‖K1 z - E1 z‖ * ‖K2 z‖ + ‖E1 z‖ * ‖K2 z - planeWaveFun k θ z‖
      ≤ e * (1 + e) + 1 * e :=
        add_le_add (mul_le_mul (hK1 z hz) (hK2b z hz) (norm_nonneg _) he0)
          (mul_le_mul (hE1 z hz) (hK2 z hz) (norm_nonneg _) zero_le_one)
    _ = e * (2 + e) := by ring

theorem tendsto_bornData (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) {ω θ : R3} (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    Tendsto (fun r => bornData k X η r ω θ) atTop (𝓝 (bornLimit k X η ω θ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := farConst k R
  have hlim : Tendsto (fun r : ℝ => k ^ 2 * (M * (c * r⁻¹ * (2 + c * r⁻¹)) * volume.real X))
      atTop (𝓝 (k ^ 2 * (M * (c * 0 * (2 + c * 0)) * volume.real X))) := by
    have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
    exact ((((h0.mul (tendsto_const_nhds.add h0)).const_mul M).mul_const _).const_mul _)
  simp only [mul_zero, zero_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 * R), eventually_gt_atTop 0] with r hr hr0
  simpa [div_eq_mul_inv] using norm_bornData_sub_le k hX hR hXsub hηm hη hr hr0 hω hθ

/-- Normalized two-sided nonlinear scattered data `(4πre^{-ikr})² (u_r(rω) - G_k(rω + rθ))`,
for the total field `u_r` of the monopole at `-rθ`. -/
def scatteredData (k r : ℝ) (ur : R3 → ℂ) (ω θ : R3) : ℂ :=
  farNorm k r ^ 2 * (ur (r • ω) - pointSource k (-(r • θ)) (r • ω))

/-- The plane-wave scattering amplitude `k² ∫_X e^{-ik⟨z,ω⟩} η(z) u_θ(z) dz`. -/
def scatteringAmplitude (k : ℝ) (X : Set R3) (η uθ : R3 → ℂ) (ω : R3) : ℂ :=
  (k : ℂ) ^ 2 * ∫ z in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω⟫ : ℂ))) * (η z * uθ z)

/-- **Nonlinear near-to-far, explicit rate:** under the contraction condition the normalized
two-sided nonlinear point-source data approach the plane-wave scattering amplitude:
`‖D_r - A‖ ≤ k² M vol(X) (e (B + e') + e')` with `e = (2R + |k|R²)/r`, `e' = e / (1 - q)`. -/
theorem norm_scatteredData_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) (hq : contractionFactor k M R < 1) {r : ℝ} (hr : 2 * R ≤ r)
    (hr0 : 0 < r) {ω θ : R3} (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) {ur uθ : R3 → ℂ}
    (hur : Measurable ur) (huθ : Measurable uθ) {B B' : ℝ}
    (hBr : ∀ z ∈ X, ‖farNorm k r * ur z‖ ≤ B') (hBθ : ∀ z ∈ X, ‖uθ z‖ ≤ B)
    (hsr : IsLSSolution k X η (pointSource k (-(r • θ))) ur)
    (hsθ : IsLSSolution k X η (planeWaveFun k θ) uθ) :
    ‖scatteredData k r ur ω θ - scatteringAmplitude k X η uθ ω‖ ≤
      k ^ 2 * (M * (farConst k R / r * (B + farConst k R / r / (1 - contractionFactor k M R)) +
        farConst k R / r / (1 - contractionFactor k M R)) * volume.real X) := by
  set e := farConst k R / r with he
  set e' := e / (1 - contractionFactor k M R) with he'
  have he0 : 0 ≤ e := div_nonneg (farConst_nonneg k hR.le) hr0.le
  set W : R3 → ℂ := fun z => farNorm k r * ur z
  set K1 : R3 → ℂ := fun z => farNorm k r * helmholtzGreen3D k (r • ω - z)
  set E1 : R3 → ℂ := fun z => Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, ω⟫ : ℂ)))
  have hmemR : ∀ z ∈ X, ‖z‖ ≤ R := fun z hz => by
    simpa [mem_closedBall, dist_zero_right] using hXsub hz
  have hW : ∀ z ∈ X, ‖W z - uθ z‖ ≤ e' := by
    have hBB : ∀ z ∈ X, ‖W z‖ ≤ max B' B := fun z hz => (hBr z hz).trans (le_max_left _ _)
    have hBB' : ∀ z ∈ X, ‖uθ z‖ ≤ max B' B := fun z hz => (hBθ z hz).trans (le_max_right _ _)
    exact norm_normalizedTotalField_sub_le k hX hR hXsub hηm hη hq hr hr0 hθ hur huθ hBB hBB'
      hsr hsθ
  have hWb : ∀ z ∈ X, ‖W z‖ ≤ B + e' := fun z hz => by
    have := norm_le_insert' (W z) (uθ z); linarith [hW z hz, hBθ z hz]
  have hK1 : ∀ z ∈ X, ‖K1 z - E1 z‖ ≤ e := fun z hz =>
    norm_farKernel_receiver_sub_le k hR.le hr hr0 hω (hmemR z hz)
  have hE1 : ∀ z ∈ X, ‖E1 z‖ ≤ 1 := fun z _ => (norm_farExp k z ω).le
  have hK1b : ∀ z ∈ X, ‖K1 z‖ ≤ 1 + e := fun z hz => by
    have := norm_le_insert' (K1 z) (E1 z); linarith [hK1 z hz, hE1 z hz]
  have hD : scatteredData k r ur ω θ = (k : ℂ) ^ 2 * ∫ z in X, K1 z * (η z * W z) := by
    simp only [scatteredData, K1, W]
    rw [hsr (r • ω), add_sub_cancel_left, ← mul_assoc, mul_comm (farNorm k r ^ 2), mul_assoc,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  have hmK1 : Measurable K1 := measurable_farKernel_receiver k r ω
  have hmW : Measurable W := measurable_const.mul hur
  have hmE1 : Measurable E1 := measurable_farExp k ω
  have hb : ∀ {a c : R3 → ℂ} {A C : ℝ}, (∀ z ∈ X, ‖a z‖ ≤ A) → (∀ z ∈ X, ‖c z‖ ≤ C) →
      ∀ z ∈ X, ‖a z * (η z * c z)‖ ≤ A * (M * C) := fun {a c A C} ha hc z hz => by
    rw [norm_mul, norm_mul]
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (ha z hz)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hη z hz)
    exact mul_le_mul (ha z hz) (mul_le_mul (hη z hz) (hc z hz) (norm_nonneg _) hM0)
      (by positivity) hA0
  have i1 : IntegrableOn (fun z => K1 z * (η z * W z)) X :=
    integrableOn_of_norm_le hX hR.le hXsub (hmK1.mul (hηm.mul hmW)).aestronglyMeasurable
      (hb hK1b hWb)
  have i2 : IntegrableOn (fun z => E1 z * (η z * uθ z)) X :=
    integrableOn_of_norm_le hX hR.le hXsub (hmE1.mul (hηm.mul huθ)).aestronglyMeasurable
      (hb hE1 hBθ)
  rw [hD, scatteringAmplitude, ← mul_sub, ← integral_sub i1 i2, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  refine norm_setIntegral_le_of_norm_le_const
    (volume_lt_top_of_subset_closedBall hR.le hXsub) fun z hz => ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hη z hz)
  have hsplit : K1 z * (η z * W z) - E1 z * (η z * uθ z) =
      η z * ((K1 z - E1 z) * W z + E1 z * (W z - uθ z)) := by ring
  rw [hsplit, norm_mul]
  refine mul_le_mul (hη z hz) ?_ (norm_nonneg _) hM0
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (K1 z - E1 z), norm_mul (E1 z)]
  calc ‖K1 z - E1 z‖ * ‖W z‖ + ‖E1 z‖ * ‖W z - uθ z‖ ≤ e * (B + e') + 1 * e' :=
        add_le_add (mul_le_mul (hK1 z hz) (hWb z hz) (norm_nonneg _) he0)
          (mul_le_mul (hE1 z hz) (hW z hz) (norm_nonneg _) zero_le_one)
    _ = e * (B + e') + e' := by ring

end Data

/-! ### Section 7: Born-level recovery from finite-distance point-source data -/

section Recovery

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-- The Born far-field integral is the Fourier transform of the zero-extended contrast at
`(k / 2π) v`. -/
theorem integral_farExp_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : R3 → ℂ)
    (v : R3) :
    ∫ z in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪z, v⟫ : ℂ))) * η z =
      𝓕 (X.indicator η) ((k / (2 * Real.pi)) • v) := by
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_smul_right]
    congr 1
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  · simp [Set.indicator_of_notMem hx]

theorem bornLimit_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : R3 → ℂ)
    (ω θ : R3) :
    bornLimit k X η ω θ = (k : ℂ) ^ 2 * 𝓕 (X.indicator η) ((k / (2 * Real.pi)) • (ω - θ)) := by
  rw [bornLimit, integral_farExp_eq_fourier k hX]

/-- Every frequency is reached by backscatter: `ζ = (k/2π)(ω - θ)` with `k = π‖ζ‖`,
`ω = ζ/‖ζ‖`, `θ = -ω`. -/
theorem backscatter_eq {ζ : R3} (hζ : ζ ≠ 0) :
    ((Real.pi * ‖ζ‖) / (2 * Real.pi)) • (‖ζ‖⁻¹ • ζ - -(‖ζ‖⁻¹ • ζ)) = ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
  have : Real.pi * ‖ζ‖ / (2 * Real.pi) * 2 * ‖ζ‖⁻¹ = 1 := by
    field_simp
  rw [this, one_smul]

theorem norm_inv_norm_smul {ζ : R3} (hζ : ζ ≠ 0) : ‖‖ζ‖⁻¹ • ζ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ)]

theorem integrable_indicator_of_bdd {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) : Integrable (X.indicator η) :=
  (integrableOn_of_norm_le hX hR hXsub hηm.aestronglyMeasurable hη).integrable_indicator hX

theorem memLp_two_indicator_of_bdd {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) : MemLp (X.indicator η) 2 volume := by
  have : IsFiniteMeasure (volume.restrict X) :=
    isFiniteMeasure_restrict.mpr (volume_lt_top_of_subset_closedBall hR hXsub).ne
  refine (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr
    (MemLp.of_bound hηm.aestronglyMeasurable M ?_)
  filter_upwards [ae_restrict_mem hX] with z hz
  exact hη z hz

/-- **Fourier uniqueness** for bounded contrasts on bounded `X`: equal Fourier transforms of the
zero extensions force equality a.e. on `ℝ³`. -/
theorem indicator_ae_eq_of_fourier_eq {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η₁ η₂ : R3 → ℂ} (hm₁ : Measurable η₁)
    (hm₂ : Measurable η₂) {M : ℝ} (hη₁ : ∀ z ∈ X, ‖η₁ z‖ ≤ M) (hη₂ : ∀ z ∈ X, ‖η₂ z‖ ≤ M)
    (hF : ∀ ζ, 𝓕 (X.indicator η₁) ζ = 𝓕 (X.indicator η₂) ζ) :
    X.indicator η₁ =ᵐ[volume] X.indicator η₂ := by
  have h1i := integrable_indicator_of_bdd hX hR hXsub hm₁ hη₁
  have h2i := integrable_indicator_of_bdd hX hR hXsub hm₂ hη₂
  have h1L := memLp_two_indicator_of_bdd hX hR hXsub hm₁ hη₁
  have h2L := memLp_two_indicator_of_bdd hX hR hXsub hm₂ hη₂
  have hLp_fourier_eq : (𝓕 (h1L.toLp (X.indicator η₁)) : L2R 3) =
      𝓕 (h2L.toLp (X.indicator η₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd (d := 3) h1i h1L, fourier_ae_eq_L2_Rd (d := 3) h2i h2L]
      with ζ h1 h2
    rw [← h1, ← h2, hF ζ]
  have hLp_eq : h1L.toLp (X.indicator η₁) = h2L.toLp (X.indicator η₂) :=
    (Lp.fourierTransformₗᵢ (Rd 3) ℂ).injective hLp_fourier_eq
  filter_upwards [h1L.coeFn_toLp, h2L.coeFn_toLp, Lp.ext_iff.mp hLp_eq] with x hx1 hx2 hxeq
  rw [← hx1, ← hx2, hxeq]

/-- **Born point-source tomography: uniqueness.** If two bounded contrasts on `X` produce the
same two-sided finite-distance Born point-source data (receiver `rω`, source `-rθ`) for all
large `r`, every `k > 0` and all unit `ω, θ`, then their zero extensions agree a.e. on `ℝ³`. -/
theorem contrast_ae_eq_of_pointSourceBornData {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η₁ η₂ : R3 → ℂ} (hm₁ : Measurable η₁)
    (hm₂ : Measurable η₂) {M : ℝ} (hη₁ : ∀ z ∈ X, ‖η₁ z‖ ≤ M) (hη₂ : ∀ z ∈ X, ‖η₂ z‖ ≤ M)
    (hdata : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ∀ᶠ r : ℝ in atTop,
      bornPS k X η₁ (r • ω) (-(r • θ)) = bornPS k X η₂ (r • ω) (-(r • θ))) :
    X.indicator η₁ =ᵐ[volume] X.indicator η₂ := by
  have hlim : ∀ k : ℝ, 0 < k → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      𝓕 (X.indicator η₁) ((k / (2 * Real.pi)) • (ω - θ)) =
        𝓕 (X.indicator η₂) ((k / (2 * Real.pi)) • (ω - θ)) := by
    intro k hk ω θ hω hθ
    have t1 := tendsto_bornData k hX hR hXsub hm₁ hη₁ hω hθ
    have t2 := tendsto_bornData k hX hR hXsub hm₂ hη₂ hω hθ
    have hev : (fun r => bornData k X η₁ r ω θ) =ᶠ[atTop] fun r => bornData k X η₂ r ω θ := by
      filter_upwards [hdata k hk ω θ hω hθ] with r hr
      simp only [bornData, hr]
    have heq := tendsto_nhds_unique (t1.congr' hev) t2
    rw [bornLimit_eq_fourier k hX, bornLimit_eq_fourier k hX] at heq
    have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
    exact mul_left_cancel₀ hk2 heq
  refine indicator_ae_eq_of_fourier_eq hX hR.le hXsub hm₁ hm₂ hη₁ hη₂ fun ζ => ?_
  by_cases hζ : ζ = 0
  · set e : R3 := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have := hlim 1 one_pos e e he he
    rw [sub_self, smul_zero] at this
    rw [hζ]
    exact this
  · have h := hlim (Real.pi * ‖ζ‖) (by positivity) (‖ζ‖⁻¹ • ζ) (-(‖ζ‖⁻¹ • ζ))
      (norm_inv_norm_smul hζ) (by rw [norm_neg, norm_inv_norm_smul hζ])
    rwa [backscatter_eq hζ] at h

/-- **Closed-form Born reconstruction with noisy stability.** For `ζ ≠ 0`, backscatter data at
`k = π‖ζ‖`, `ω = ζ/‖ζ‖`, `θ = -ω`, measured with error `δ` at distance `r ≥ 2R`, give
`𝓕(1_X η)(ζ)` up to `δ / k² + M vol(X) e (2 + e)`, `e = (2R + |k|R²)/r`. -/
theorem norm_bornRecon_sub_fourier_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : R3 → ℂ} (hηm : Measurable η) {M : ℝ}
    (hη : ∀ z ∈ X, ‖η z‖ ≤ M) {ζ : R3} (hζ : ζ ≠ 0) {r : ℝ} (hr : 2 * R ≤ r) (hr0 : 0 < r)
    {D : ℂ} {δ : ℝ}
    (hD : ‖D - bornData (Real.pi * ‖ζ‖) X η r (‖ζ‖⁻¹ • ζ) (-(‖ζ‖⁻¹ • ζ))‖ ≤ δ) :
    ‖((((Real.pi * ‖ζ‖) : ℝ) : ℂ) ^ 2)⁻¹ * D - 𝓕 (X.indicator η) ζ‖ ≤
      δ / (Real.pi * ‖ζ‖) ^ 2 + M * (farConst (Real.pi * ‖ζ‖) R / r *
        (2 + farConst (Real.pi * ‖ζ‖) R / r)) * volume.real X := by
  set k := Real.pi * ‖ζ‖ with hkdef
  have hk : 0 < k := by positivity
  have hk2 : (0 : ℝ) < k ^ 2 := by positivity
  have hk2C : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hB := norm_bornData_sub_le k hX hR hXsub hηm hη hr hr0 (norm_inv_norm_smul hζ)
    (by rw [norm_neg, norm_inv_norm_smul hζ]) (ω := ‖ζ‖⁻¹ • ζ)
  rw [bornLimit_eq_fourier k hX, backscatter_eq hζ] at hB
  have hsplit : ((k : ℂ) ^ 2)⁻¹ * D - 𝓕 (X.indicator η) ζ =
      ((k : ℂ) ^ 2)⁻¹ * (D - bornData k X η r (‖ζ‖⁻¹ • ζ) (-(‖ζ‖⁻¹ • ζ))) +
        ((k : ℂ) ^ 2)⁻¹ * (bornData k X η r (‖ζ‖⁻¹ • ζ) (-(‖ζ‖⁻¹ • ζ)) -
          (k : ℂ) ^ 2 * 𝓕 (X.indicator η) ζ) := by
    have hc : ((k : ℂ) ^ 2)⁻¹ * ((k : ℂ) ^ 2 * 𝓕 (X.indicator η) ζ) = 𝓕 (X.indicator η) ζ := by
      rw [← mul_assoc, inv_mul_cancel₀ hk2C, one_mul]
    rw [mul_sub, mul_sub, hc]
    ring
  have hnk : ‖((k : ℂ) ^ 2)⁻¹‖ = (k ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hnk, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hD hk2.le
  · rw [norm_mul, hnk, inv_mul_le_iff₀ hk2]
    exact hB

end Recovery

/-! ### Section 8: Nonvacuity -/

section Witness

/-- With zero contrast every incident field is its own total field. -/
theorem isLSSolution_zero (k : ℝ) (X : Set R3) (f : R3 → ℂ) : IsLSSolution k X 0 f f := by
  intro x; simp

theorem contractionFactor_zero (k R : ℝ) : contractionFactor k 0 R = 0 := by
  simp [contractionFactor]

/-- The hypotheses of the near-to-far theorem are satisfiable: zero contrast, the monopole at
`-rθ` and the plane wave, all bounded on `X` for `r > R`. -/
theorem nearToFar_witness (k : ℝ) {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {r : ℝ} (hr : 2 * R ≤ r) (hr0 : 0 < r) {θ : R3}
    (hθ : ‖θ‖ = 1) :
    IsLSSolution k X 0 (pointSource k (-(r • θ))) (pointSource k (-(r • θ))) ∧
      IsLSSolution k X 0 (planeWaveFun k θ) (planeWaveFun k θ) ∧
      contractionFactor k 0 R < 1 ∧
      (∀ z ∈ X, ‖farNorm k r * pointSource k (-(r • θ)) z‖ ≤ 1 + farConst k R / r) ∧
      ∀ z ∈ X, ‖planeWaveFun k θ z‖ ≤ 1 + farConst k R / r := by
  refine ⟨isLSSolution_zero k X _, isLSSolution_zero k X _, by
    rw [contractionFactor_zero]; exact one_pos, fun z hz => ?_, fun z _ => ?_⟩
  · exact norm_farSource_le k hR.le hr hr0 hθ (by
      simpa [mem_closedBall, dist_zero_right] using hXsub hz)
  · rw [norm_planeWaveFun]
    have := div_nonneg (farConst_nonneg k hR.le) hr0.le
    linarith

end Witness

end MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D
