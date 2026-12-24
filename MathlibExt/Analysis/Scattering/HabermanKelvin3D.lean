/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLocalSource3D
public import MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# The Kelvin transform for `-Δv + q_a v = 0`, `a ∈ L³`

Let `I` be the inversion in the sphere of radius `r` about `p` and `μ(y) = r / |y - p|`. The weak
form of `-Δv + q_a v = 0`, `q_a = div a + ‖a‖²`, factorises as `∫ ⟪∇v - v a, ∇φ - φ a⟫ = 0`. With
`v* = μ (v ∘ I)`, `φ* = μ (φ ∘ I)` and
`a*(y) = μ(y)² R_y a(I y) - (y - p)/|y - p|²`, `R_y` the reflection in the plane normal to `y - p`,
one has `∇v* - v* a* = μ³ R_y (∇v - v a)(I y)`, and `μ⁶` is the Jacobian of `I`. So the equation is
invariant, for every vector field `a`, not only for gradients.

## Main results (0 hypotheses)

* `integral_kelvin`: the change of variables `∫ F = ∫ μ⁶ (F ∘ I)`.
* `gradient_kel`: the chain rule, in the form `∇(μ (ψ ∘ I)) = kelD ψ ∇ψ`.
* `hasWeakGrad_kel`: the weak chain rule for `v ∈ H¹` supported in a spherical shell about `p`.
* `habLocSol_kelvin`: the transform of a local solution is a local solution.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanKelvin3D

open MeasureTheory Filter Topology Metric Set Real EuclideanGeometry
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanLocalSource3D
open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the inversion and its Jacobian -/

section Jac

/-- `μ(y) = r / |y - p|`. -/
def kmu (p : R3) (r : ℝ) (y : R3) : ℝ := r / dist y p

/-- The reflection in the plane normal to `y - p`, written out. -/
def krefl (p y w : R3) : R3 := w - (2 * inner ℝ (y - p) w / ‖y - p‖ ^ 2) • (y - p)

variable {p : R3} {r : ℝ}

theorem krefl_eq (p y w : R3) : krefl p y w = (ℝ ∙ (y - p))ᗮ.reflection w := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, krefl]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [neg_sub, mul_div_assoc, mul_smul, ofNat_smul_eq_nsmul]

theorem inner_krefl_krefl (p y u w : R3) : inner ℝ (krefl p y u) (krefl p y w) = inner ℝ u w := by
  rw [krefl_eq, krefl_eq, LinearIsometryEquiv.inner_map_map]

theorem norm_krefl (p y w : R3) : ‖krefl p y w‖ = ‖w‖ := by
  rw [krefl_eq, LinearIsometryEquiv.norm_map]

theorem inner_krefl_left (p y u w : R3) : inner ℝ (krefl p y u) w = inner ℝ u (krefl p y w) := by
  simp only [krefl, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u (y - p)]
  ring

theorem krefl_sub (p y u w : R3) : krefl p y (u - w) = krefl p y u - krefl p y w := by
  simp only [krefl_eq, map_sub]

theorem krefl_smul (p y w : R3) (c : ℝ) : krefl p y (c • w) = c • krefl p y w := by
  simp only [krefl_eq, map_smul]

theorem kmu_pos (hr : 0 < r) {y : R3} (hy : y ≠ p) : 0 < kmu p r y :=
  div_pos hr (dist_pos.mpr hy)

theorem inversion_ne (hr : 0 < r) {y : R3} (hy : y ≠ p) : inversion p r y ≠ p := fun h =>
  hy ((inversion_eq_center hr.ne').mp h)

theorem kmu_inversion (hr : 0 < r) {y : R3} (hy : y ≠ p) :
    kmu p r (inversion p r y) * kmu p r y = 1 := by
  have := (dist_pos.mpr hy).ne'
  rw [kmu, kmu, dist_inversion_center]; field_simp

theorem hasFDerivAt_inv {y : R3} (hy : y ≠ p) :
    HasFDerivAt (inversion p r)
      ((kmu p r y) ^ 2 • ((ℝ ∙ (y - p))ᗮ.reflection : R3 →L[ℝ] R3)) y :=
  hasFDerivAt_inversion hy

theorem abs_det_inv (hr : 0 < r) (y : R3) :
    |((kmu p r y) ^ 2 • ((ℝ ∙ (y - p))ᗮ.reflection : R3 →L[ℝ] R3)).det| = kmu p r y ^ 6 := by
  have h0 : 0 ≤ kmu p r y := div_nonneg hr.le dist_nonneg
  have h1 : |LinearMap.det ((ℝ ∙ (y - p))ᗮ.reflection.toLinearEquiv : R3 →ₗ[ℝ] R3)| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact (ℝ ∙ (y - p))ᗮ.reflection.toLinearIsometry.normDet_eq_one
  change |LinearMap.det ((kmu p r y) ^ 2 • ((ℝ ∙ (y - p))ᗮ.reflection.toLinearEquiv
    : R3 →ₗ[ℝ] R3))| = _
  rw [LinearMap.det_smul, abs_mul, h1, finrank_euclideanSpace, Fintype.card_fin, mul_one,
    abs_of_nonneg (by positivity)]
  ring

theorem image_compl (hr : 0 < r) : inversion p r '' {p}ᶜ = {p}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact inversion_ne hr hy
  · intro hx; exact ⟨inversion p r x, inversion_ne hr hx, inversion_inversion p hr.ne' x⟩

theorem restrict_compl (p : R3) : (volume : Measure R3).restrict {p}ᶜ = volume :=
  Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])

/-- `∫⁻ g = ∫⁻ μ⁶ (g ∘ I)`. -/
theorem lintegral_kelvin (hr : 0 < r) (g : R3 → ℝ≥0∞) :
    ∫⁻ x, g x = ∫⁻ y, ENNReal.ofReal (kmu p r y ^ 6) * g (inversion p r y) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure R3)
    (measurableSet_singleton p).compl
    (fun y hy => (hasFDerivAt_inv (r := r) hy).hasFDerivWithinAt)
    (inversion_injective p hr.ne').injOn g
  rw [image_compl hr, restrict_compl] at h
  rw [h]; simp only [abs_det_inv hr]

/-- **Change of variables**: `∫ F = ∫ μ⁶ (F ∘ I)`. -/
theorem integral_kelvin (hr : 0 < r) (g : R3 → ℝ) :
    ∫ x, g x = ∫ y, kmu p r y ^ 6 * g (inversion p r y) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    (measurableSet_singleton p).compl
    (fun y hy => (hasFDerivAt_inv (r := r) hy).hasFDerivWithinAt)
    (inversion_injective p hr.ne').injOn g
  rw [image_compl hr, restrict_compl] at h
  rw [h]; simp only [abs_det_inv hr, smul_eq_mul]

theorem measurable_kmu : Measurable (kmu p r) :=
  measurable_const.div (measurable_id.dist measurable_const)

theorem measurable_inv : Measurable (inversion p r) :=
  (((measurable_kmu (p := p) (r := r)).pow_const 2).smul (measurable_id.sub measurable_const)).add
    measurable_const

theorem quasi_inv (hr : 0 < r) : QuasiMeasurePreserving (inversion p r) volume volume := by
  refine ⟨measurable_inv.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply measurable_inv hN]
  have h := lintegral_kelvin (p := p) hr (N.indicator 1)
  rw [lintegral_indicator_one hN, h0, eq_comm, lintegral_eq_zero_iff (by
    exact (measurable_kmu.pow_const 6).ennreal_ofReal.mul
      ((measurable_one.indicator hN).comp measurable_inv))] at h
  refine measure_mono_null (t := {y | ¬ (ENNReal.ofReal (kmu p r y ^ 6) *
    N.indicator 1 (inversion p r y) = 0)} ∪ {p}) (fun y hy => ?_) ?_
  · by_cases hyp : y = p
    · exact Or.inr hyp
    · left
      have := kmu_pos hr hyp
      simp only [mem_ofPred_eq, mul_eq_zero, not_or, ENNReal.ofReal_eq_zero, not_le]
      exact ⟨by positivity, by simp [indicator_of_mem (show inversion p r y ∈ N from hy)]⟩
  · refine measure_union_null h (by simp)

end Jac

/-! ## Section 2: `L^q` bounds -/

section Bounds

variable {p : R3} {r : ℝ}

/-- `f` lives in the shell `c ≤ |x - p| ≤ M`. -/
def InShell {E : Type*} [Zero E] (p : R3) (c M : ℝ) (f : R3 → E) : Prop :=
  ∀ x, ¬ (c ≤ dist x p ∧ dist x p ≤ M) → f x = 0

theorem kmu_eq (hr : 0 < r) (y : R3) : kmu p r y = dist (inversion p r y) p / r := by
  rw [kmu, dist_inversion_center]
  by_cases h : dist y p = 0
  · simp [h]
  · field_simp

/-- On the preimage of the shell, `c / r ≤ μ ≤ M / r`. -/
theorem kmu_bounds (hr : 0 < r) {c M : ℝ} {y : R3} (h1 : c ≤ dist (inversion p r y) p)
    (h2 : dist (inversion p r y) p ≤ M) : c / r ≤ kmu p r y ∧ kmu p r y ≤ M / r := by
  rw [kmu_eq hr]; exact ⟨by gcongr, by gcongr⟩

/-- `∫⁻ ‖f ∘ I‖^q ≤ (r/c)⁶ ∫⁻ ‖f‖^q` for `f` in a shell. -/
theorem lintegral_comp_inv_le {E : Type*} [NormedAddCommGroup E] (hr : 0 < r) {c M : ℝ}
    (hc : 0 < c) {f : R3 → E} (hf : InShell p c M f) {q : ℝ} (hq : 0 < q) :
    ∫⁻ y, ‖f (inversion p r y)‖ₑ ^ q ≤
      ENNReal.ofReal ((r / c) ^ 6) * ∫⁻ x, ‖f x‖ₑ ^ q := by
  rw [lintegral_kelvin (p := p) hr (fun x => ‖f x‖ₑ ^ q),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases h : c ≤ dist (inversion p r y) p ∧ dist (inversion p r y) p ≤ M
  · have hb := (kmu_bounds hr h.1 h.2).1
    beta_reduce
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ?_)
    calc (1 : ℝ) = r / c * (c / r) := by field_simp
      _ ≤ _ := by gcongr
  · beta_reduce
    rw [hf _ h, eNorm_zero, ENNReal.zero_rpow_of_pos hq]; exact zero_le

theorem memLp_comp_inv {E : Type*} [NormedAddCommGroup E] (hr : 0 < r) {c M : ℝ}
    (hc : 0 < c) {f : R3 → E} (hf : InShell p c M f) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (hfL : MemLp f q volume) : MemLp (fun y => f (inversion p r y)) q volume := by
  have hm : AEStronglyMeasurable (fun y => f (inversion p r y)) volume :=
    hfL.aestronglyMeasurable.comp_quasiMeasurePreserving (quasi_inv hr)
  refine memLp_iff.2 ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqt hm).2 ?_)
  exact (lintegral_comp_inv_le hr hc hf (ENNReal.toReal_pos hq0 hqt)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hqt hfL.eLpNorm_lt_top))

theorem aesm_krefl {w : R3 → R3} (hw : AEStronglyMeasurable w volume) :
    AEStronglyMeasurable (fun y => krefl p y (w y)) volume := by
  have h1 : AEStronglyMeasurable (fun y : R3 => y - p) volume :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun y => 2 * inner ℝ (y - p) (w y) / ‖y - p‖ ^ 2) volume :=
    ((h1.inner hw).const_mul 2).div₀ (h1.norm.pow 2)
  exact hw.sub (h2.smul h1)

end Bounds

/-! ## Section 3: the transform of a smooth function -/

section Smooth

variable {p : R3} {r : ℝ}

/-- `∇μ = μ b`. -/
def kb (p y : R3) : R3 := -(‖y - p‖ ^ 2)⁻¹ • (y - p)

/-- `μ (v ∘ I)`. -/
def kel (p : R3) (r : ℝ) (v : R3 → ℝ) (y : R3) : ℝ := kmu p r y * v (inversion p r y)

/-- The gradient of `kel v`. -/
def kelD (p : R3) (r : ℝ) (v : R3 → ℝ) (dv : R3 → R3) (y : R3) : R3 :=
  kmu p r y ^ 3 • krefl p y (dv (inversion p r y)) + kel p r v y • kb p y

theorem norm_kb (p y : R3) : ‖kb p y‖ = (dist y p)⁻¹ := by
  rw [kb, neg_smul, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm, dist_eq_norm]
  by_cases h : ‖y - p‖ = 0
  · simp [h]
  · field_simp

theorem hasFDerivAt_kmu {y : R3} (hy : y ≠ p) :
    HasFDerivAt (kmu p r) (innerSL ℝ (kmu p r y • kb p y)) y := by
  have hN : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have h1 : HasFDerivAt (fun x : R3 => ‖x - p‖ ^ 2) (2 • innerSL ℝ (y - p)) y := by
    simpa using ((hasFDerivAt_id y).sub_const p).norm_sq
  have h2 := h1.sqrt (by positivity)
  have h3 : (fun x : R3 => √(‖x - p‖ ^ 2)) = fun x => dist x p := by
    funext x; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  rw [h3] at h2
  have h4 := (hasDerivAt_inv (dist_pos.mpr hy).ne').comp_hasFDerivAt y h2
  have h5 := h4.const_mul r
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_fderiv ?_
  · simp [kmu, div_eq_mul_inv]
  · ext w
    rw [Real.sqrt_sq hN.le]
    simp only [kb, kmu, dist_eq_norm, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp

/-- **The chain rule**. -/
theorem hasGradientAt_kel {ψ : R3 → ℝ} {y : R3} (hy : y ≠ p)
    (hψ : DifferentiableAt ℝ ψ (inversion p r y)) :
    HasGradientAt (kel p r ψ) (kelD p r ψ (gradient ψ) y) y := by
  have h1 := hψ.hasGradientAt.hasFDerivAt.comp y (hasFDerivAt_inv (r := r) hy)
  have h2 := (hasFDerivAt_kmu (r := r) hy).mul h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext w
  have e : ((ℝ ∙ (y - p))ᗮ.reflection : R3 →L[ℝ] R3) w = krefl p y w := (krefl_eq p y w).symm
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, e,
    kelD, kel, inner_add_left, real_inner_smul_left, real_inner_smul_right, smul_eq_mul,
    inner_krefl_left, Function.comp_apply]
  ring

theorem contDiffAt_inv {y : R3} (hy : y ≠ p) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (inversion p r) y :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy

theorem contDiffAt_kmu {y : R3} (hy : y ≠ p) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kmu p r) y :=
  contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hy) (dist_pos.mpr hy).ne'

theorem isCompact_image_inv {K : Set R3} (hK : IsCompact K) (hp : p ∉ K) :
    IsCompact (inversion p r '' K) :=
  hK.image_of_continuousOn fun _ hy =>
    (contDiffAt_inv (r := r) (ne_of_mem_of_not_mem hy hp)).continuousAt.continuousWithinAt

theorem support_kel_subset (hr : 0 < r) (φ : R3 → ℝ) :
    Function.support (kel p r φ) ⊆ inversion p r '' tsupport φ := by
  intro y hy
  exact ⟨inversion p r y, subset_tsupport φ fun h => hy (by simp [kel, h]),
    inversion_inversion p hr.ne' y⟩

theorem tsupport_kel_subset (hr : 0 < r) {φ : R3 → ℝ} (hφc : HasCompactSupport φ)
    (hp : p ∉ tsupport φ) : tsupport (kel p r φ) ⊆ inversion p r '' tsupport φ :=
  closure_minimal (support_kel_subset hr φ) (isCompact_image_inv hφc hp).isClosed

theorem hasCompactSupport_kel (hr : 0 < r) {φ : R3 → ℝ} (hφc : HasCompactSupport φ)
    (hp : p ∉ tsupport φ) : HasCompactSupport (kel p r φ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_image_inv hφc hp)
    (support_kel_subset hr φ)

theorem notMem_tsupport_kel (hr : 0 < r) {φ : R3 → ℝ} (hφc : HasCompactSupport φ)
    (hp : p ∉ tsupport φ) : p ∉ tsupport (kel p r φ) := fun h => by
  obtain ⟨y, hy, hyp⟩ := tsupport_kel_subset hr hφc hp h
  exact hp ((inversion_eq_center hr.ne').mp hyp ▸ hy)

theorem contDiff_kel (hr : 0 < r) {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hp : p ∉ tsupport φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kel p r φ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = p
  · subst hy
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (notMem_tsupport_kel hr hφc hp))
  · exact (contDiffAt_kmu hy).mul (hφ.contDiffAt.comp y (contDiffAt_inv hy))

theorem gradient_kel (hr : 0 < r) {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hp : p ∉ tsupport φ) (y : R3) :
    gradient (kel p r φ) y = kelD p r φ (gradient φ) y := by
  by_cases hy : y = p
  · subst hy
    rw [gradient_of_notMem_tsupport (notMem_tsupport_kel hr hφc hp)]
    simp [kelD, kel, kmu]
  · exact (hasGradientAt_kel hy (hφ.differentiable (by simp) _)).gradient

theorem kel_kel (hr : 0 < r) {φ : R3 → ℝ} {y : R3} (hy : y ≠ p) :
    kel p r (kel p r φ) y = φ y := by
  rw [kel, kel, inversion_inversion p hr.ne', ← mul_assoc, mul_comm (kmu p r y),
    kmu_inversion hr hy, one_mul]

end Smooth

/-! ## Section 4: the weak chain rule -/

section Weak

variable {p : R3} {r : ℝ}

theorem measurable_inner' {f g : R3 → R3} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => inner ℝ (f x) (g x) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

/-- The closed shell. -/
def shell (p : R3) (c M : ℝ) : Set R3 := {x | c ≤ dist x p ∧ dist x p ≤ M}

theorem isClosed_shell (p : R3) (c M : ℝ) : IsClosed (shell p c M) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

theorem isCompact_shell (p : R3) (c M : ℝ) : IsCompact (shell p c M) :=
  (isCompact_closedBall p M).of_isClosed_subset (isClosed_shell p c M) fun _ hx => hx.2

theorem center_notMem_shell {c M : ℝ} (hc : 0 < c) : p ∉ shell p c M := fun h => by
  have := h.1; rw [dist_self] at this; linarith

theorem InShell.tsupport_subset {E : Type*} [Zero E] {c M : ℝ} {f : R3 → E}
    (hf : InShell p c M f) : tsupport f ⊆ shell p c M :=
  closure_minimal (fun x hx => by by_contra h; exact hx (hf x h)) (isClosed_shell p c M)

/-- A bounded measurable function supported in the shell is in `L²`. -/
theorem memLp_shell {E : Type*} [NormedAddCommGroup E] {c M K : ℝ} {F : R3 → E}
    (hF : AEStronglyMeasurable F volume) (h0 : InShell p c M F)
    (hK : ∀ x ∈ shell p c M, ‖F x‖ ≤ K) (q : ℝ≥0∞) : MemLp F q volume := by
  refine MemLp.mono' (g := (shell p c M).indicator fun _ => K)
    (memLp_indicator_const q (isClosed_shell p c M).measurableSet.nullMeasurableSet K
      (Or.inr (isCompact_shell p c M).measure_lt_top.ne)) hF (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ shell p c M
  · rw [indicator_of_mem hx]; exact hK x hx
  · rw [indicator_of_notMem hx, h0 x hx, norm_zero]

/-- The scalar weight of the transposed weak gradient identity. -/
def dualP (p : R3) (r : ℝ) (g : R3 → ℝ) (e x : R3) : ℝ :=
  kmu p r x ^ 6 * (kmu p r (inversion p r x) *
    (fderiv ℝ g (inversion p r x) e + inner ℝ (kb p (inversion p r x)) e * g (inversion p r x)))

/-- The vector weight of the transposed weak gradient identity. -/
def dualH (p : R3) (r : ℝ) (g : R3 → ℝ) (e x : R3) : R3 :=
  (kmu p r x ^ 6 * (kmu p r (inversion p r x) ^ 3 * g (inversion p r x))) •
    krefl p (inversion p r x) e

/-- The weak gradient identity, transposed to the original variables. -/
theorem integral_kel_eq (hr : 0 < r) (v : R3 → ℝ) (dv : R3 → R3) (g : R3 → ℝ) (e : R3) :
    ∫ y, (kel p r v y * fderiv ℝ g y e + inner ℝ (kelD p r v dv y) e * g y) =
      ∫ x, (v x * dualP p r g e x + inner ℝ (dv x) (dualH p r g e x)) := by
  rw [integral_kelvin (p := p) hr]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [kel, kelD, inversion_inversion p hr.ne', dualP, dualH, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, inner_krefl_left]
  ring

theorem measurable_kb : Measurable (kb p) := by
  unfold kb
  exact (((measurable_id.sub measurable_const).norm.pow_const 2).inv.neg).smul
    (measurable_id.sub measurable_const)

theorem dist_inv_center (y : R3) : dist (inversion p r y) p = r ^ 2 / dist y p := by
  rw [dist_inversion_center]

theorem kmu_inv_eq (hr : 0 < r) (x : R3) : kmu p r (inversion p r x) = dist x p / r := by
  rw [kmu_eq hr, inversion_inversion p hr.ne']

theorem dual_memLp (hr : 0 < r) {c M : ℝ} (hc : 0 < c) {g : R3 → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (e : R3) :
    MemLp ((shell p c M).indicator (dualP p r g e)) 2 volume ∧
      MemLp ((shell p c M).indicator (dualH p r g e)) 2 volume := by
  obtain ⟨A, hA⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨B, hB⟩ := (continuous_fderiv_apply hg e).bounded_above_of_compact_support
    (hasCompactSupport_fderiv_apply hgc e)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hms := (isClosed_shell p c M).measurableSet
  have mI : Measurable (inversion p r) := measurable_inv
  have mk : Measurable (kmu p r) := measurable_kmu
  have mg : Measurable fun x => g (inversion p r x) := hg.continuous.measurable.comp mI
  have mP : Measurable (dualP p r g e) := by
    unfold dualP
    exact (mk.pow_const 6).mul ((mk.comp mI).mul
      (((continuous_fderiv_apply hg e).measurable.comp mI).add
        ((measurable_inner' (measurable_kb.comp mI) measurable_const).mul mg)))
  have mH : Measurable (dualH p r g e) := by
    unfold dualH krefl
    have m1 : Measurable fun x => inversion p r x - p := mI.sub measurable_const
    exact ((mk.pow_const 6).mul (((mk.comp mI).pow_const 3).mul mg)).smul
      (measurable_const.sub ((((measurable_inner' m1 measurable_const).const_mul 2).div
        (m1.norm.pow_const 2)).smul m1))
  have key : ∀ x ∈ shell p c M, 0 ≤ kmu p r x ∧ kmu p r x ≤ r / c ∧
      0 ≤ kmu p r (inversion p r x) ∧ kmu p r (inversion p r x) ≤ M / r ∧
      ‖kb p (inversion p r x)‖ ≤ M / r ^ 2 := by
    intro x hx
    have hd : 0 < dist x p := hc.trans_le hx.1
    refine ⟨div_nonneg hr.le hd.le, div_le_div_of_nonneg_left hr.le hc hx.1, ?_, ?_, ?_⟩
    · rw [kmu_inv_eq hr]; positivity
    · rw [kmu_inv_eq hr]; exact div_le_div_of_nonneg_right hx.2 hr.le
    · rw [norm_kb, dist_inv_center, inv_div]; exact div_le_div_of_nonneg_right hx.2 (by positivity)
  constructor
  · refine memLp_shell (p := p) (c := c) (M := M)
      (K := (r / c) ^ 6 * (M / r * (B + M / r ^ 2 * ‖e‖ * A)))
      (mP.indicator hms).aestronglyMeasurable
      (fun x hx => indicator_of_notMem hx _) (fun x hx => ?_) 2
    obtain ⟨h1, h2, h3, h4, h5⟩ := key x hx
    have h6 : ‖inner ℝ (kb p (inversion p r x)) e‖ ≤ M / r ^ 2 * ‖e‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
    have hM0 : 0 ≤ M / r := h3.trans h4
    have hM1 : 0 ≤ M / r ^ 2 := (norm_nonneg _).trans h5
    rw [indicator_of_mem hx, dualP, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg h1,
      Real.norm_of_nonneg h3]
    have h7 : ‖fderiv ℝ g (inversion p r x) e + inner ℝ (kb p (inversion p r x)) e *
        g (inversion p r x)‖ ≤ B + M / r ^ 2 * ‖e‖ * A := by
      refine (norm_add_le _ _).trans (add_le_add (hB _) ?_)
      rw [norm_mul]; exact mul_le_mul h6 (hA _) (norm_nonneg _) (by positivity)
    gcongr
  · refine memLp_shell (p := p) (c := c) (M := M)
      (K := (r / c) ^ 6 * ((M / r) ^ 3 * A) * ‖e‖) (mH.indicator hms).aestronglyMeasurable
      (fun x hx => indicator_of_notMem hx _) (fun x hx => ?_) 2
    obtain ⟨h1, h2, h3, h4, h5⟩ := key x hx
    have hM0 : 0 ≤ M / r := h3.trans h4
    rw [indicator_of_mem hx, dualH, norm_smul, norm_krefl, norm_mul, norm_mul, norm_pow, norm_pow,
      Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
    gcongr
    exact hA _

/-- `kel v` and `kelD v dv` are in `L²`. -/
theorem kel_memLp (hr : 0 < r) {c M : ℝ} (hc : 0 < c) {v : R3 → ℝ} {dv : R3 → R3}
    (hv : MemLp v 2 volume) (hdv : MemLp dv 2 volume) (hvS : InShell p c M v)
    (hdvS : InShell p c M dv) :
    MemLp (kel p r v) 2 volume ∧ MemLp (kelD p r v dv) 2 volume := by
  have hvI := memLp_comp_inv hr hc hvS (by norm_num) (by norm_num) hv
  have hdI := memLp_comp_inv hr hc hdvS (by norm_num) (by norm_num) hdv
  have mk : Measurable (kmu p r) := measurable_kmu
  have h1 : MemLp (kel p r v) 2 volume := by
    refine hvI.of_le_mul (c := M / r)
      (mk.aestronglyMeasurable.mul hvI.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    by_cases h : inversion p r y ∈ shell p c M
    · have hb := kmu_bounds hr h.1 h.2
      rw [kel, norm_mul, Real.norm_of_nonneg ((by positivity : 0 ≤ c / r).trans hb.1)]
      exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
    · simp [kel, hvS _ h]
  refine ⟨h1, MemLp.add ?_ ?_⟩
  · refine hdI.of_le_mul (c := (M / r) ^ 3) ((mk.pow_const 3).aestronglyMeasurable.smul
      (aesm_krefl hdI.aestronglyMeasurable)) (Eventually.of_forall fun y => ?_)
    by_cases h : inversion p r y ∈ shell p c M
    · have hb := kmu_bounds hr h.1 h.2
      have h0 := (by positivity : 0 ≤ c / r).trans hb.1
      rw [norm_smul, norm_krefl, norm_pow, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb.2 3) (norm_nonneg _)
    · rw [norm_smul, norm_krefl, hdvS _ h]; simp
  · refine h1.of_le_mul (c := M / r ^ 2) (h1.aestronglyMeasurable.smul
      measurable_kb.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    by_cases h : inversion p r y ∈ shell p c M
    · rw [norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 := h.2
      rw [dist_inv_center] at h2
      rw [norm_kb, le_div_iff₀ (by positivity), inv_mul_eq_div]; exact h2
    · simp [kel, hvS _ h]

/-- **The weak chain rule** for the Kelvin transform. -/
theorem hasWeakGrad_kel (hr : 0 < r) {c M : ℝ} (hc : 0 < c) {v : R3 → ℝ} {dv : R3 → R3}
    (hv : MemLp v 2 volume) (hdv : MemLp dv 2 volume) (hvS : InShell p c M v)
    (hdvS : InShell p c M dv) (hw : HasWeakGrad v dv) :
    HasWeakGrad (kel p r v) (kelD p r v dv) := by
  intro g hg hgc e
  obtain ⟨hP, hH⟩ := dual_memLp (p := p) (r := r) (c := c / 2) (M := M + 1) hr (by linarith)
    hg hgc e
  set P := (shell p (c / 2) (M + 1)).indicator (dualP p r g e)
  set H := (shell p (c / 2) (M + 1)).indicator (dualH p r g e)
  -- localisation
  have hloc : ∀ (w : R3 → ℝ) (dw : R3 → R3), InShell p (c / 2) (M + 1) w →
      InShell p (c / 2) (M + 1) dw →
      ∫ x, (w x * dualP p r g e x + inner ℝ (dw x) (dualH p r g e x)) =
        ∫ x, (w x * P x + inner ℝ (dw x) (H x)) := by
    intro w dw h1 h2
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ shell p (c / 2) (M + 1)
    · simp only [P, H, indicator_of_mem hx]
    · simp only [h1 x hx, h2 x hx, zero_mul, inner_zero_left]
  have hsub : ∀ {E : Type} [Zero E] (f : R3 → E), InShell p c M f →
      InShell p (c / 2) (M + 1) f := fun f hf x hx => hf x fun h =>
    hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have hvc : HasCompactSupport v :=
    (isCompact_shell p c M).of_isClosed_subset (isClosed_tsupport v) hvS.tsupport_subset
  have hvl := hv.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdvl := hdv.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hO : IsOpen {x : R3 | c / 2 < dist x p ∧ dist x p < M + 1} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hev := eventually_tsupport_molT_subset hvc hO (hvS.tsupport_subset.trans
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hvL := eventually_memLp_of_L2 (fun n =>
    (contDiff_molT (bumpSeq n) hvl).continuous.aestronglyMeasurable) hv
    (tendsto_lintegral_molT_sub hv)
  -- the identity for mollified functions
  have hid : ∀ᶠ n in atTop, (∫ x, molT (bumpSeq n) v x * P x) +
      ∫ x, inner ℝ (molG (bumpSeq n) dv x) (H x) = 0 := by
    filter_upwards [hev, eventually_memLp_molG hdv, hvL] with n hn hnG hnT
    set ψ := molT (bumpSeq n) v
    have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_molT _ hvl
    have hψc : HasCompactSupport ψ := hasCompactSupport_molT _ hvc
    have hpψ : p ∉ tsupport ψ := fun h => by
      have := (hn h).1; rw [dist_self] at this; linarith
    have hgr : gradient ψ = molG (bumpSeq n) dv := funext fun x => gradient_molT hvl hdvl hw n x
    have hψS : InShell p (c / 2) (M + 1) ψ := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(hn h).1.le, (hn h).2.le⟩
    have hGS : InShell p (c / 2) (M + 1) (gradient ψ) := fun x hx =>
      gradient_of_notMem_tsupport fun h => hx ⟨(hn h).1.le, (hn h).2.le⟩
    have hk := contDiff_kel (p := p) hr hψ hψc hpψ
    have hkc := hasCompactSupport_kel (p := p) hr hψc hpψ
    have h1 := hasWeakGrad_of_C1 (hk.of_le (by simp)) hkc g hg hgc e
    have hG' : gradient (kel p r ψ) = kelD p r ψ (gradient ψ) :=
      funext (gradient_kel hr hψ hψc hpψ)
    rw [hG'] at h1
    have h2 := integral_kel_eq (p := p) hr ψ (gradient ψ) g e
    obtain ⟨hk2, hD2⟩ := kel_memLp (p := p) hr (by linarith : 0 < c / 2) hnT (hgr ▸ hnG) hψS hGS
    rw [integral_add (integrable_mul_of_memLp_two hk2
        ((continuous_fderiv_apply hg e).memLp_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hgc e)))
      (integrable_mul_of_memLp_two (memLp_inner_const hD2 e)
        (hg.continuous.memLp_of_hasCompactSupport hgc)), h1, neg_add_cancel,
      hloc _ _ hψS hGS, integral_add (integrable_mul_of_memLp_two hnT hP)
        (integrable_inner_of_memLp (hgr ▸ hnG) hH), hgr] at h2
    exact h2.symm
  -- the limit
  have hl1 : Tendsto (fun n => ∫ x, molT (bumpSeq n) v x * P x) atTop (𝓝 (∫ x, v x * P x)) :=
    tendsto_integral_mul_of_L2 (H := fun _ => P) (B := fun x => |P x|) (fun n =>
      (contDiff_molT (bumpSeq n) hvl).continuous.aestronglyMeasurable) hv
      (tendsto_lintegral_molT_sub hv) (fun _ => hP.aestronglyMeasurable) hP.norm
      (fun _ => Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hl2 := tendsto_integral_inner_molG hH hdv
  have h0 := tendsto_nhds_unique (hl1.add hl2)
    (tendsto_const_nhds.congr' (hid.mono fun n hn => hn.symm))
  obtain ⟨hk2, hD2⟩ := kel_memLp (p := p) hr hc hv hdv hvS hdvS
  have h3 := integral_kel_eq (p := p) hr v dv g e
  rw [hloc _ _ (hsub _ hvS) (hsub _ hdvS), integral_add (integrable_mul_of_memLp_two hv hP)
    (integrable_inner_of_memLp hdv hH), h0, integral_add (integrable_mul_of_memLp_two hk2
      ((continuous_fderiv_apply hg e).memLp_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hgc e)))
    (integrable_mul_of_memLp_two (memLp_inner_const hD2 e)
      (hg.continuous.memLp_of_hasCompactSupport hgc))] at h3
  exact eq_neg_of_add_eq_zero_left h3

end Weak

/-! ## Section 5: the equation -/

section Equation

variable {p : R3} {r : ℝ}

/-- The transformed vector field, cut off to the preimage of the shell. -/
def kelA (p : R3) (r c M : ℝ) (a : R3 → R3) : R3 → R3 :=
  (inversion p r ⁻¹' shell p c M).indicator fun y =>
    kmu p r y ^ 2 • krefl p y (a (inversion p r y)) + kb p y

theorem measurable_kelA {c M : ℝ} {a : R3 → R3} (ha : Measurable a) :
    Measurable (kelA p r c M a) := by
  refine Measurable.indicator ?_ (measurable_inv (isClosed_shell p c M).measurableSet)
  have m1 : Measurable fun y : R3 => y - p := measurable_id.sub measurable_const
  have m2 : Measurable fun y => a (inversion p r y) := ha.comp measurable_inv
  unfold krefl
  exact ((measurable_kmu.pow_const 2).smul (m2.sub ((((measurable_inner' m1 m2).const_mul 2).div
    (m1.norm.pow_const 2)).smul m1))).add measurable_kb

/-- The preimage of the shell is in a shell. -/
theorem preimage_shell_subset (hr : 0 < r) {c M : ℝ} (hc : 0 < c) :
    inversion p r ⁻¹' shell p c M ⊆ shell p (r ^ 2 / M) (r ^ 2 / c) := by
  intro y hy
  have h1 : c ≤ dist (inversion p r y) p := hy.1
  have h2 : dist (inversion p r y) p ≤ M := hy.2
  have hd : 0 < dist (inversion p r y) p := hc.trans_le h1
  have h3 : dist y p = r ^ 2 / dist (inversion p r y) p := by
    rw [← dist_inv_center, inversion_inversion p hr.ne']
  refine ⟨?_, ?_⟩ <;> rw [h3]
  · exact div_le_div_of_nonneg_left (by positivity) hd h2
  · exact div_le_div_of_nonneg_left (by positivity) hc h1

theorem hasCompactSupport_kelA (hr : 0 < r) {c M : ℝ} (hc : 0 < c) (a : R3 → R3) :
    HasCompactSupport (kelA p r c M a) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_shell p (r ^ 2 / M) (r ^ 2 / c)) fun y hy => preimage_shell_subset hr hc ?_
  by_contra h; exact hy (indicator_of_notMem h _)

theorem memLp_kelA (hr : 0 < r) {c M : ℝ} (hc : 0 < c) {a : R3 → R3} (ha : Measurable a)
    (ha3 : MemLp a 3 volume) : MemLp (kelA p r c M a) 3 volume := by
  have hms := (isClosed_shell p c M).measurableSet
  have hpre := (measurable_inv (p := p) (r := r)) hms
  have hsh : InShell p c M ((shell p c M).indicator a) := fun x hx => indicator_of_notMem hx _
  have h1 := memLp_comp_inv hr hc hsh (by norm_num) (by norm_num)
    (ha3.indicator hms.nullMeasurableSet)
  have h2 : MemLp ((inversion p r ⁻¹' shell p c M).indicator (kb p)) 3 volume := by
    refine memLp_shell (p := p) (c := r ^ 2 / M) (M := r ^ 2 / c) (K := |M| / r ^ 2)
      (measurable_kb.indicator hpre).aestronglyMeasurable
      (fun x hx => indicator_of_notMem (fun h => hx (preimage_shell_subset hr hc h)) _)
      (fun x _ => ?_) 3
    by_cases hx : x ∈ inversion p r ⁻¹' shell p c M
    · have h3 : dist (inversion p r x) p ≤ M := hx.2
      rw [indicator_of_mem hx, norm_kb]
      rw [dist_inv_center] at h3
      rw [le_div_iff₀ (by positivity), inv_mul_eq_div]; exact h3.trans (le_abs_self M)
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  refine (h1.norm.const_mul ((M / r) ^ 2)).add h2.norm |>.mono'
    (measurable_kelA ha).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ inversion p r ⁻¹' shell p c M
  · have hy' : inversion p r y ∈ shell p c M := hy
    have hb := kmu_bounds hr hy'.1 hy'.2
    have h0 := (by positivity : 0 ≤ c / r).trans hb.1
    simp only [kelA, Pi.add_apply, indicator_of_mem hy, indicator_of_mem hy']
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, norm_krefl, norm_pow, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb.2 2) (norm_nonneg _)
  · rw [kelA, indicator_of_notMem hy, norm_zero]
    simp only [Pi.add_apply]; positivity

/-- On the preimage of the shell the covariant derivative transforms by `μ³ R`. -/
theorem covariant_eq {c M : ℝ} {a : R3 → R3} (v : R3 → ℝ) (dv : R3 → R3) {y : R3}
    (hy : y ∈ inversion p r ⁻¹' shell p c M) :
    kelD p r v dv y - kel p r v y • kelA p r c M a y =
      kmu p r y ^ 3 •
        krefl p y (dv (inversion p r y) - v (inversion p r y) • a (inversion p r y)) := by
  rw [kelA, indicator_of_mem hy, kelD, krefl_sub, krefl_smul, kel, smul_add, smul_sub, smul_smul,
    smul_smul]
  have e : kmu p r y * v (inversion p r y) * kmu p r y ^ 2 =
    kmu p r y ^ 3 * v (inversion p r y) := by ring
  rw [e]; abel

/-- The weak integrand is the product of the covariant derivatives. -/
theorem integrand_eq (a : R3 → R3) (v φ : R3 → ℝ) (dv dφ : R3 → R3) (x : R3) :
    inner ℝ (dv x) (dφ x) +
        (‖a x‖ ^ 2 * (v x * φ x) - inner ℝ (φ x • dv x + v x • dφ x) (a x)) =
      inner ℝ (dv x - v x • a x) (dφ x - φ x • a x) := by
  simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (dφ x) (a x)]
  ring

/-- **Kelvin transform of a local solution**: if `v`, `∇v` live in a shell about `p ∉ G` and `v`
solves `-Δv + q_a v = 0` in `G`, then `μ (v ∘ I)` solves the transformed equation in `I⁻¹ G`. -/
theorem habLocSol_kelvin (hr : 0 < r) {c M : ℝ} (hc : 0 < c) {G : Set R3} (hpG : p ∉ G)
    {a : R3 → R3} (ha : Measurable a) (ha3 : MemLp a 3 volume) {v : R3 → ℝ} {dv : R3 → R3}
    (hvS : InShell p c M v) (hdvS : InShell p c M dv) (hv2 : MemLp v 2 volume)
    (hdv2 : MemLp dv 2 volume) (hva : MemLp (fun x => v x • a x) 2 volume)
    (hs : HabLocSol G a (fun _ => 0) v dv) :
    HabLocSol (inversion p r ⁻¹' G) (kelA p r c M a) (fun _ => 0) (kel p r v)
      (kelD p r v dv) := by
  obtain ⟨hk, hD⟩ := kel_memLp (p := p) hr hc hv2 hdv2 hvS hdvS
  have hoff : ∀ y, y ∉ inversion p r ⁻¹' shell p c M → kel p r v y = 0 ∧ kelD p r v dv y = 0 := by
    intro y hy
    have h1 : v (inversion p r y) = 0 := hvS _ hy
    have h2 : dv (inversion p r y) = 0 := hdvS _ hy
    have h3 : kel p r v y = 0 := by rw [kel, h1, mul_zero]
    exact ⟨h3, by rw [kelD, h2, h3]; simp [krefl]⟩
  -- the product `v* a*`
  have hcov : MemLp (fun y => kelD p r v dv y - kel p r v y • kelA p r c M a y) 2 volume := by
    have hF : MemLp (fun x => dv x - v x • a x) 2 volume := hdv2.sub hva
    have hFS : InShell p c M fun x => dv x - v x • a x := fun x hx => by
      simp [hvS x hx, hdvS x hx]
    have hFI := memLp_comp_inv hr hc hFS (by norm_num) (by norm_num) hF
    refine hFI.of_le_mul (c := (M / r) ^ 3) (hD.aestronglyMeasurable.sub
      (hk.aestronglyMeasurable.smul (measurable_kelA ha).aestronglyMeasurable))
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ inversion p r ⁻¹' shell p c M
    · have hy' : inversion p r y ∈ shell p c M := hy
      have hb := kmu_bounds hr hy'.1 hy'.2
      have h0 := (by positivity : 0 ≤ c / r).trans hb.1
      rw [covariant_eq v dv hy, norm_smul, norm_krefl, norm_pow, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb.2 3) (norm_nonneg _)
    · rw [(hoff y hy).1, (hoff y hy).2, zero_smul, sub_zero, norm_zero]
      rw [show dv (inversion p r y) - v (inversion p r y) • a (inversion p r y) = 0 from hFS _ hy,
        norm_zero, mul_zero]
  have hkA : MemLp (fun y => kel p r v y • kelA p r c M a y) 2 volume :=
    (hD.sub hcov).ae_eq (Eventually.of_forall fun y => by simp)
  have hA2 : MemLp (kelA p r c M a) 2 volume :=
    (memLp_kelA hr hc ha ha3).mono_exponent_of_measure_support_ne_top
      (s := tsupport (kelA p r c M a)) (fun y hy => image_eq_zero_of_notMem_tsupport hy)
      (hasCompactSupport_kelA hr hc a).measure_lt_top.ne (by norm_num)
  have hV : ∀ {w : R3 → R3}, MemLp w 2 volume → MemL2LocV w := fun {w} hw ψ hψ hψc => by
    obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
    exact hw.of_le_mul (c := C) (hψ.aestronglyMeasurable.smul hw.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  refine
    { lv := hk.locallyIntegrable (by norm_num)
      ldv := hD.locallyIntegrable (by norm_num)
      v2 := MemLp.memL2Loc hk
      dv2 := hV hD
      va2 := hV hkA
      laa := ((integrable_inner_of_memLp hkA hA2).congr
        (Eventually.of_forall fun y => ?_)).locallyIntegrable
      ldva := (integrable_inner_of_memLp hD hA2).locallyIntegrable
      lva := hkA.locallyIntegrable (by norm_num)
      lf := locallyIntegrable_const 0
      weak := hasWeakGrad_kel hr hc hv2 hdv2 hvS hdvS hs.weak
      eq := fun φ hφ hφc hφG => ?_ }
  · simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  -- the equation
  have hpφ : p ∉ tsupport φ := fun h => hpG (by
    have := hφG h
    rwa [mem_preimage, inversion_self] at this)
  have hφ'c := hasCompactSupport_kel (p := p) hr hφc hpφ
  have hφ's := contDiff_kel (p := p) hr hφ hφc hpφ
  have hpφ' := notMem_tsupport_kel (p := p) hr hφc hpφ
  have hφ'G : tsupport (kel p r φ) ⊆ G := (tsupport_kel_subset hr hφc hpφ).trans
    (image_subset_iff.mpr hφG)
  have h0 := hs.eq _ hφ's hφ'c hφ'G
  simp only [zero_mul, integral_zero] at h0 ⊢
  rw [← h0]
  refine Eq.trans ?_ (integral_kelvin (p := p) hr _).symm
  have hne : ∀ᵐ y : R3 ∂volume, y ≠ p := by simp [ae_iff]
  refine integral_congr_ae (hne.mono fun y hy => ?_)
  beta_reduce
  rw [integrand_eq, integrand_eq]
  by_cases hyS : y ∈ inversion p r ⁻¹' shell p c M
  · have hφk : kel p r (kel p r φ) = φ := by
      funext z
      by_cases hz : z = p
      · subst hz
        rw [image_eq_zero_of_notMem_tsupport hpφ]; simp [kel, kmu]
      · exact kel_kel hr hz
    have hg : gradient φ y = kelD p r (kel p r φ) (gradient (kel p r φ)) y := by
      rw [← gradient_kel hr hφ's hφ'c hpφ', hφk]
    have hv : φ y = kel p r (kel p r φ) y := by rw [hφk]
    rw [hg, hv, covariant_eq v dv hyS, covariant_eq (kel p r φ) _ hyS, real_inner_smul_left,
      real_inner_smul_right, inner_krefl_krefl]
    ring
  · rw [(hoff y hyS).1, (hoff y hyS).2, hvS _ hyS, hdvS _ hyS]
    simp

end Equation

end MathlibExt.Analysis.Scattering.HabermanKelvin3D
