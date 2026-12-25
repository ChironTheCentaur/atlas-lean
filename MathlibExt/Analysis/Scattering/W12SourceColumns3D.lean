/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingOps3D
public import MathlibExt.Analysis.InnerProductSpace.HSCalculus
import Mathlib

/-!
# Hilbert–Schmidt bounds of the source operators by their columns (RC1 PT4d-src, step (a))

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, the source estimates (3.8). The sources
`C⁺ = srcPlus`, `C⁻ = srcMinus` (`W12PairingOps3D`) are operators `L²(S(a^⊥), dσ) → L²(ℝ³)`
whose "column" at the angle `θ` is the source applied to the plane wave `e^{i⟪k(θ),·⟫}`.
This file proves, without any Fourier analysis,

  `‖C⁺‖²_{𝔖₂} ≤ ∫⁻ θ, ‖col θ‖² dσ(θ)`

for an explicit column `col θ ∈ L²(ℝ³)` (`besselBound_srcPlus`, `besselBound_srcMinus`).

## Route

* `IsColRep A col`: `col` is weakly measurable and bounded, and `⟪w, A g⟫ = ∫ ⟪w, col θ⟫ g(θ) dσ`.
* Closed under `T ∘L ·`, `+`, `-`, `•`, finite sums; base case: kernel operators with a jointly
  continuous kernel (Fubini), so the extension operators `extOp`, `extDOp` have columns.
* `opOfForm₂ (coefForm₂ c L₁ L₂) = L₂† ∘ c ∘ L₁`, and `opOfForm₂` is additive, so
  `opSrc (formRSrc …)` has columns.
* Bessel through the adjoint: `A† w = (θ ↦ ⟪col θ, w⟫)`, and Bessel's inequality in `L²(ℝ³)` at
  each `θ` (`besselBound_of_colRep`).

## Scope

Not done here: the Plancherel identity `‖col θ‖² = ∫ |ŝ_θ|² |p_ζ(ξ + k(θ))|⁻¹` (step (b)), the
kernel majorant from `formRSrc` (step (c)) and the `τ`/direction averages (`W12SourceBound3D`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12SourceColumns3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: column representations -/

section Columns

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- `A : L²(σ) → K` has the columns `col : ℝ → K`: weakly measurable, bounded, and
`⟪w, A g⟫ = ∫ ⟪w, col θ⟫ g(θ) dσ`. -/
structure IsColRep (A : Weights →L[ℂ] K) (col : ℝ → K) : Prop where
  meas : ∀ w, AEStronglyMeasurable (fun θ => ⟪w, col θ⟫_ℂ) circleMeasure
  bdd : ∃ C, ∀ θ, ‖col θ‖ ≤ C
  rep : ∀ w g, ⟪w, A g⟫_ℂ = ∫ θ, ⟪w, col θ⟫_ℂ * g θ ∂circleMeasure

theorem integrable_col {col : ℝ → K}
    (hm : ∀ w, AEStronglyMeasurable (fun θ => ⟪w, col θ⟫_ℂ) circleMeasure)
    {C : ℝ} (hC : ∀ θ, ‖col θ‖ ≤ C) (w : K) (g : Weights) :
    Integrable (fun θ => ⟪w, col θ⟫_ℂ * g θ) circleMeasure := by
  refine Integrable.mono' ((integrable_of_L2 g).norm.const_mul (‖w‖ * C))
    ((hm w).mul (Lp.aestronglyMeasurable g)) (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (hC θ) (norm_nonneg _)

theorem IsColRep.integrable {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col) (w : K)
    (g : Weights) : Integrable (fun θ => ⟪w, col θ⟫_ℂ * g θ) circleMeasure := by
  obtain ⟨C, hC⟩ := h.bdd
  exact integrable_col h.meas hC w g

theorem IsColRep.comp {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col)
    (T : K →L[ℂ] K') : IsColRep (T ∘L A) (fun θ => T (col θ)) := by
  refine ⟨fun w => ?_, ?_, fun w g => ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_inner_left] using h.meas (ContinuousLinearMap.adjoint T w)
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖T‖ * C, fun θ => (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC θ) (norm_nonneg _))⟩
  · rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, h.rep]
    simp only [ContinuousLinearMap.adjoint_inner_left]

theorem IsColRep.add {A B : Weights →L[ℂ] K} {colA colB : ℝ → K} (hA : IsColRep A colA)
    (hB : IsColRep B colB) : IsColRep (A + B) (fun θ => colA θ + colB θ) := by
  refine ⟨fun w => ?_, ?_, fun w g => ?_⟩
  · refine ((hA.meas w).add (hB.meas w)).congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only [Pi.add_apply, inner_add_right]
  · obtain ⟨C, hC⟩ := hA.bdd
    obtain ⟨D, hD⟩ := hB.bdd
    exact ⟨C + D, fun θ => (norm_add_le _ _).trans (add_le_add (hC θ) (hD θ))⟩
  · rw [add_apply, inner_add_right, hA.rep, hB.rep,
      ← integral_add (hA.integrable w g) (hB.integrable w g)]
    simp only [inner_add_right, add_mul]

theorem IsColRep.smul {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col) (c : ℂ) :
    IsColRep (c • A) (fun θ => c • col θ) := by
  refine ⟨fun w => ?_, ?_, fun w g => ?_⟩
  · simpa only [inner_smul_right] using (h.meas w).const_mul c
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨‖c‖ * C, fun θ => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC θ) (norm_nonneg _)⟩
  · rw [smul_apply, inner_smul_right, h.rep, ← integral_const_mul]
    simp only [inner_smul_right, mul_assoc]

theorem IsColRep.neg {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col) :
    IsColRep (-A) (fun θ => -col θ) := by
  refine ⟨fun w => ?_, ?_, fun w g => ?_⟩
  · refine (h.meas w).neg.congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only [Pi.neg_apply, inner_neg_right]
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun θ => by rw [norm_neg]; exact hC θ⟩
  · rw [neg_apply, inner_neg_right, h.rep, ← integral_neg]
    simp only [inner_neg_right, neg_mul]

theorem IsColRep.sub {A B : Weights →L[ℂ] K} {colA colB : ℝ → K} (hA : IsColRep A colA)
    (hB : IsColRep B colB) : IsColRep (A - B) (fun θ => colA θ - colB θ) := by
  have := hA.add hB.neg
  simp only [← sub_eq_add_neg] at this
  exact this

theorem isColRep_zero : IsColRep (0 : Weights →L[ℂ] K) (fun _ => 0) :=
  ⟨fun w => by simpa using aestronglyMeasurable_const, ⟨0, fun θ => by simp⟩,
    fun w g => by simp⟩

theorem IsColRep.sum {ι : Type*} (s : Finset ι) {A : ι → Weights →L[ℂ] K} {col : ι → ℝ → K}
    (h : ∀ i ∈ s, IsColRep (A i) (col i)) :
    IsColRep (∑ i ∈ s, A i) (fun θ => ∑ i ∈ s, col i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isColRep_zero (K := K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsColRep.congr {A B : Weights →L[ℂ] K} {colA colB : ℝ → K} (h : IsColRep A colA)
    (hAB : A = B) (hc : ∀ θ, colA θ = colB θ) : IsColRep B colB := by
  have : colA = colB := funext hc
  subst hAB this
  exact h

end Columns

/-! ## Section 2: Bessel bound from the columns -/

section Bessel

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem memLp_colFun {col : ℝ → K}
    (hm : ∀ w, AEStronglyMeasurable (fun θ => ⟪w, col θ⟫_ℂ) circleMeasure)
    {C : ℝ} (hC : ∀ θ, ‖col θ‖ ≤ C) (w : K) :
    MemLp (fun θ => ⟪col θ, w⟫_ℂ) 2 circleMeasure := by
  have hm' : AEStronglyMeasurable (fun θ => ⟪col θ, w⟫_ℂ) circleMeasure := by
    have := (hm w).star
    refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only [Pi.star_apply, RCLike.star_def, inner_conj_symm]
  refine MemLp.of_bound hm' (C * ‖w‖) (Filter.Eventually.of_forall fun θ => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC θ) (norm_nonneg _))

/-- The adjoint of an operator with columns: `A† w = (θ ↦ ⟪col θ, w⟫)`. -/
theorem adjoint_eq_colFun {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col)
    {C : ℝ} (hC : ∀ θ, ‖col θ‖ ≤ C) (w : K) :
    ContinuousLinearMap.adjoint A w = (memLp_colFun h.meas hC w).toLp _ := by
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, h.rep, ← integral_conj,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_colFun h.meas hC w).coeFn_toLp] with θ hθ
  rw [hθ, RCLike.inner_apply, map_mul, inner_conj_symm, mul_comm]

theorem norm_sq_adjoint_eq {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col)
    {C : ℝ} (hC : ∀ θ, ‖col θ‖ ≤ C) (w : K) :
    ‖ContinuousLinearMap.adjoint A w‖ ^ 2 = ∫ θ, ‖⟪col θ, w⟫_ℂ‖ ^ 2 ∂circleMeasure := by
  rw [adjoint_eq_colFun h hC w]
  set f : Weights := (memLp_colFun h.meas hC w).toLp _
  have h1 : (((‖f‖ ^ 2 : ℝ)) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ⟪f, f⟫_ℂ = ∫ θ, (((‖⟪col θ, w⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) ∂circleMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_colFun h.meas hC w).coeFn_toLp] with θ hθ
    rw [hθ, RCLike.inner_apply, RCLike.mul_conj]
    push_cast; rfl
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h1.trans h2

/-- **Bessel bound from the columns**: `∑ ‖A vⱼ‖² ≤ ∫⁻ ‖col θ‖² dσ` (sharp form). -/
theorem besselBound_of_colRep {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col) :
    BesselBound A (∫⁻ θ, ‖col θ‖ₑ ^ 2 ∂circleMeasure).toReal := by
  obtain ⟨C, hC⟩ := h.bdd
  have hfin : ∫⁻ θ, ‖col θ‖ₑ ^ 2 ∂circleMeasure ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂circleMeasure) ?_
      (lintegral_mono fun θ => ?_)
    · simp
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC θ) 2)
  have hadj : BesselBound (ContinuousLinearMap.adjoint A)
      (∫⁻ θ, ‖col θ‖ₑ ^ 2 ∂circleMeasure).toReal := by
    intro n w hw
    simp_rw [norm_sq_adjoint_eq h hC]
    have hi : ∀ j, Integrable (fun θ => ‖⟪col θ, w j⟫_ℂ‖ ^ 2) circleMeasure := fun j =>
      (memLp_colFun h.meas hC (w j)).integrable_norm_pow (by norm_num)
    rw [← integral_finsetSum _ fun j _ => hi j]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (integrable_finsetSum _ fun j _ => hi j).aestronglyMeasurable]
    refine ENNReal.toReal_mono hfin (lintegral_mono fun θ => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := hw.sum_inner_products_le (x := col θ) (s := Finset.univ)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hb
    rw [← inner_conj_symm, Complex.norm_conj]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using besselBound_adjoint hadj

/-- Crude form: `∑ ‖A vⱼ‖² ≤ C²` for columns bounded by `C`. -/
theorem besselBound_of_colRep_le {A : Weights →L[ℂ] K} {col : ℝ → K} (h : IsColRep A col)
    {C : ℝ} (hC : ∀ θ, ‖col θ‖ ≤ C) : BesselBound A (C ^ 2) := by
  refine besselBound_mono (besselBound_of_colRep h) ?_
  have : ∫⁻ θ, ‖col θ‖ₑ ^ 2 ∂circleMeasure ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂circleMeasure := by
    refine lintegral_mono fun θ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC θ) 2)
  rw [lintegral_const, measure_univ, mul_one] at this
  simpa [ENNReal.toReal_ofReal (sq_nonneg C)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top this

end Bessel

/-! ## Section 3: kernel operators have columns -/

section KernelCols

variable {Kr : R3 → ℝ → ℂ} {κ : R3 → ℝ} {B : ℝ}

theorem memLp_kerSlice (hK : IsL2Kernel Kr κ B circleMeasure) (θ : ℝ) :
    MemLp (fun x => Kr x θ) 2 volume :=
  hK.memLp.of_le (hK.cont θ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg x)]; exact hK.le x θ)

/-- The column `θ` of a kernel operator: the slice `K(·, θ) ∈ L²(ℝ³)`. -/
def kerCol (hK : IsL2Kernel Kr κ B circleMeasure) (θ : ℝ) : L2 :=
  (memLp_kerSlice hK θ).toLp _

theorem inner_kerCol (hK : IsL2Kernel Kr κ B circleMeasure) (w : L2) (θ : ℝ) :
    ⟪w, kerCol hK θ⟫_ℂ = ∫ x, conj (w x) * Kr x θ := by
  rw [kerCol, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_kerSlice hK θ).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

theorem integrable_w_kappa (hK : IsL2Kernel Kr κ B circleMeasure) (w : L2) :
    Integrable (fun x => ‖w x‖ * κ x) volume := by
  have := (Lp.memLp w).norm.integrable_mul hK.memLp
  exact this

theorem isColRep_kerOp (hK : IsL2Kernel Kr κ B circleMeasure)
    (hKc : Continuous fun p : R3 × ℝ => Kr p.1 p.2) : IsColRep (kerOp hK) (kerCol hK) := by
  have hcont : ∀ w : L2, Continuous fun θ => ⟪w, kerCol hK θ⟫_ℂ := by
    intro w
    simp_rw [inner_kerCol]
    refine continuous_of_dominated (bound := fun x => ‖w x‖ * κ x)
      (fun θ => (Lp.aestronglyMeasurable w).star.mul (hK.cont θ).aestronglyMeasurable)
      (fun θ => Filter.Eventually.of_forall fun x => ?_) (integrable_w_kappa hK w)
      (Filter.Eventually.of_forall fun x => continuous_const.mul
        (hKc.comp (Continuous.prodMk continuous_const continuous_id)))
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hK.le x θ) (norm_nonneg _)
  refine ⟨fun w => (hcont w).aestronglyMeasurable,
    ⟨(eLpNorm κ 2 volume).toReal, fun θ => ?_⟩, fun w g => ?_⟩
  · rw [kerCol, Lp.norm_toLp]
    refine ENNReal.toReal_mono hK.memLp.eLpNorm_ne_top
      (eLpNorm_mono_ae (hK.cont θ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg x)]; exact hK.le x θ
  · -- Fubini
    have hint : Integrable (Function.uncurry fun x θ => conj (w x) * (Kr x θ * g θ))
        (volume.prod circleMeasure) := by
      refine Integrable.mono' ((integrable_w_kappa hK w).mul_prod (integrable_of_L2 g).norm) ?_
        (Filter.Eventually.of_forall fun p => ?_)
      · exact ((Lp.aestronglyMeasurable w).star.comp_fst).mul
          (hKc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_snd)
      · simp only [Function.uncurry, norm_mul, Complex.norm_conj]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK.le _ _) (norm_nonneg _))
          (norm_nonneg _)
    rw [MeasureTheory.L2.inner_def]
    have e1 : ∫ x, ⟪(w : R3 → ℂ) x, (kerOp hK g : R3 → ℂ) x⟫_ℂ =
        ∫ x, ∫ θ, conj (w x) * (Kr x θ * g θ) ∂circleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_kerOp hK g] with x hx
      rw [hx, RCLike.inner_apply, kerFun, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
    rw [e1, integral_integral_swap hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    rw [inner_kerCol, ← integral_mul_const]
    congr 1; ext x; ring

/-- The plane-wave kernel is jointly continuous. -/
theorem continuous_planeKer {χ : R3 → ℂ} (hχ : Continuous χ) {k : ℝ → R3} (hk : Continuous k)
    {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous fun p : R3 × ℝ => planeKer χ k c p.1 p.2 := by
  unfold planeKer
  exact ((hχ.comp continuous_fst).mul (hc.comp continuous_snd)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hk.comp continuous_snd).inner continuous_fst))))

/-- The column `θ` of `extOp`: `χ e^{i⟪k(θ),·⟫}`. -/
def extCol {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ) (F : HabFrame)
    (e3 : R3) : ℝ → L2 :=
  kerCol (isL2Kernel_planeKer hχ hχc (continuous_circleFreq τ F e3) (c := fun _ => (1 : ℂ))
    continuous_const (C := 1) (fun _ => by simp)).choose_spec

theorem isColRep_extOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) (e3 : R3) : IsColRep (extOp hχ hχc τ F e3) (extCol hχ hχc τ F e3) :=
  isColRep_kerOp _ (continuous_planeKer hχ (continuous_circleFreq τ F e3) continuous_const)

/-- The column `θ` of `extDOp v`: `χ i⟪k(θ), v⟫ e^{i⟪k(θ),·⟫}`. -/
def extDCol {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ) (F : HabFrame)
    {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) : ℝ → L2 :=
  kerCol (isL2Kernel_planeKer hχ hχc (continuous_circleFreq τ F e3)
    (c := fun θ => Complex.I * (inner ℝ (circleFreq τ F e3 θ) v : ℝ))
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_circleFreq τ F e3).inner continuous_const)))
    (C := 3 * |τ| * ‖v‖) (fun θ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact norm_inner_circleFreq_le τ F he3 v θ)).choose_spec

theorem isColRep_extDOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) :
    IsColRep (extDOp hχ hχc τ F he3 v) (extDCol hχ hχc τ F he3 v) :=
  isColRep_kerOp _ (continuous_planeKer hχ (continuous_circleFreq τ F e3)
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_circleFreq τ F e3).inner continuous_const))))

end KernelCols

/-! ## Section 4: operators of forms -/

section Forms

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem opOfForm₂_coefForm₂ (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2)
    (L₂ : X →L[ℂ] L2) :
    opOfForm₂ (coefForm₂ c L₁ L₂) = ContinuousLinearMap.adjoint L₂ ∘L mulCoef c ∘L L₁ := by
  ext1 g
  refine ext_inner_left ℂ fun v => ?_
  rw [inner_opOfForm₂, coefForm₂_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]

theorem opOfForm₂_add (S S' : X →L⋆[ℂ] Y →L[ℂ] ℂ) :
    opOfForm₂ (S + S') = opOfForm₂ S + opOfForm₂ S' := by
  ext1 g
  refine ext_inner_left ℂ fun v => ?_
  simp only [add_apply, inner_add_right, inner_opOfForm₂]

theorem opOfForm₂_neg (S : X →L⋆[ℂ] Y →L[ℂ] ℂ) : opOfForm₂ (-S) = -opOfForm₂ S := by
  ext1 g
  refine ext_inner_left ℂ fun v => ?_
  simp only [neg_apply, inner_neg_right, inner_opOfForm₂]

theorem opOfForm₂_sub (S S' : X →L⋆[ℂ] Y →L[ℂ] ℂ) :
    opOfForm₂ (S - S') = opOfForm₂ S - opOfForm₂ S' := by
  rw [sub_eq_add_neg S, opOfForm₂_add, opOfForm₂_neg, ← sub_eq_add_neg]

theorem opOfForm₂_sum {ι : Type*} (s : Finset ι) (S : ι → X →L⋆[ℂ] Y →L[ℂ] ℂ) :
    opOfForm₂ (∑ i ∈ s, S i) = ∑ i ∈ s, opOfForm₂ (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext1 g
    refine ext_inner_left ℂ fun v => ?_
    rw [Finset.sum_empty, inner_opOfForm₂, Finset.sum_empty]
    simp
  | insert a s ha ih => rw [Finset.sum_insert ha, opOfForm₂_add, ih, Finset.sum_insert ha]

set_option maxHeartbeats 1000000 in
/-- `opOfForm₂ formRSrc` as an explicit sum of `L₂† c L₁`. -/
theorem opOfForm₂_formRSrc (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    (Mφ : Y →L[ℂ] L2) (Md : Fin 3 → Y →L[ℂ] L2) :
    opOfForm₂ (formRSrc ζ r V G Lφ Ld Mφ Md) =
      (∑ m, ContinuousLinearMap.adjoint (Ld m - conj (ζ m) • Lφ) ∘L mulCoef r ∘L
          (Md m + ζ m • Mφ))
        - (∑ m, (ContinuousLinearMap.adjoint Lφ ∘L mulCoef (G m) ∘L Md m +
            ContinuousLinearMap.adjoint (Ld m) ∘L mulCoef (G m) ∘L Mφ))
        + ContinuousLinearMap.adjoint Lφ ∘L mulCoef V ∘L Mφ := by
  unfold formRSrc
  simp only [opOfForm₂_add, opOfForm₂_sub, opOfForm₂_sum, opOfForm₂_coefForm₂]

end Forms

/-! ## Section 5: the source operators -/

section Sources

variable {τ : ℝ} (hτ : τ ≠ 0) {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
  {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- **The column `θ` of the source `opSrc (formRSrc …)`** in the frame `F'`, with test maps
`Lφ, Ld` and the cut-off `χ`: `𝒜⁻¹ (∑ (L₂)† c (column of L₁))`, i.e. the source applied to the
plane wave `χ e^{i⟪k(θ),·⟫}`. -/
def srcCol (F' : HabFrame) (ζ : Fin 3 → ℂ) (Lφ : HabXDotSp τ F' →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F' →L[ℂ] L2) (θ : ℝ) : L2 :=
  (opA hτ F').symm.toLinearIsometry.toContinuousLinearMap
    ((∑ m, ContinuousLinearMap.adjoint (Ld m - conj (ζ m) • Lφ) (mulCoef r
          (extDCol hχ hχc τ F' he3 (unitE m) θ + ζ m • extCol hχ hχc τ F' e3 θ)))
      - (∑ m, (ContinuousLinearMap.adjoint Lφ (mulCoef (G m) (extDCol hχ hχc τ F' he3 (unitE m) θ))
          + ContinuousLinearMap.adjoint (Ld m) (mulCoef (G m) (extCol hχ hχc τ F' e3 θ))))
      + ContinuousLinearMap.adjoint Lφ (mulCoef V (extCol hχ hχc τ F' e3 θ)))

set_option maxHeartbeats 1000000 in
theorem isColRep_opSrc_formRSrc (F' : HabFrame) (ζ : Fin 3 → ℂ)
    (Lφ : HabXDotSp τ F' →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F' →L[ℂ] L2) :
    IsColRep (opSrc hτ F' (formRSrc ζ r V G Lφ Ld (extOp hχ hχc τ F' e3)
        fun m => extDOp hχ hχc τ F' he3 (unitE m)))
      (srcCol hτ hχ hχc he3 r V G F' ζ Lφ Ld) := by
  have hφ := isColRep_extOp hχ hχc τ F' e3
  have hd := fun m : Fin 3 => isColRep_extDOp hχ hχc τ F' he3 (unitE m)
  have h1 := IsColRep.sum Finset.univ fun m _ =>
    ((((hd m).add (hφ.smul (ζ m))).comp (mulCoef r)).comp
      (ContinuousLinearMap.adjoint (Ld m - conj (ζ m) • Lφ)))
  have h2 := IsColRep.sum Finset.univ fun m _ =>
    ((((hd m).comp (mulCoef (G m))).comp (ContinuousLinearMap.adjoint Lφ)).add
      ((hφ.comp (mulCoef (G m))).comp (ContinuousLinearMap.adjoint (Ld m))))
  have h3 := (hφ.comp (mulCoef V)).comp (ContinuousLinearMap.adjoint Lφ)
  have h := ((h1.sub h2).add h3).comp (opA hτ F').symm.toLinearIsometry.toContinuousLinearMap
  rw [opSrc, opOfForm₂_formRSrc]
  exact h

variable (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  (Lφ : HabXDotSp τ F →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2)

/-- **`‖C⁺‖²_{𝔖₂} ≤ ∫⁻ ‖col θ‖²`**, with the explicit column `srcCol` in the frame `F`. -/
theorem besselBound_srcPlus :
    BesselBound (srcPlus hτ F hη hηc he3 Lφ Ld r V G)
      (∫⁻ θ, ‖srcCol hτ hη hηc he3 r V G F (habZeta τ F) Lφ Ld θ‖ₑ ^ 2 ∂circleMeasure).toReal :=
  besselBound_of_colRep (isColRep_opSrc_formRSrc hτ hη hηc he3 r V G F (habZeta τ F) Lφ Ld)

theorem orthonormal_star {n : ℕ} {v : Fin n → Weights} (hv : Orthonormal ℂ v) :
    Orthonormal ℂ fun j => (star (v j) : Weights) := by
  have hinner : ∀ a b : Weights, ⟪(star a : Weights), star b⟫_ℂ = ⟪b, a⟫_ℂ := by
    intro a b
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star a, Lp.coeFn_star b] with θ ha hb
    simp only [ha, hb, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, Complex.conj_conj]
    ring
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [hinner, hv j i]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- **`‖C⁻‖²_{𝔖₂} ≤ ∫⁻ ‖col θ‖²`**, with the column `srcCol` of the reflected frame `F.neg`
(test maps `conj Lφ`, `conj Ld`, cut-off `conj η`). -/
theorem besselBound_srcMinus :
    BesselBound (srcMinus hτ F hη hηc he3 Lφ Ld r V G)
      (∫⁻ θ, ‖srcCol hτ (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) he3 r V G
        F.neg (habZeta τ F.neg) (conjMap Lφ) (fun m => conjMap (Ld m)) θ‖ₑ ^ 2
        ∂circleMeasure).toReal := by
  have hB := besselBound_of_colRep (isColRep_opSrc_formRSrc hτ (continuous_conj_cut hη)
    (hasCompactSupport_conj_cut hηc) he3 r V G F.neg (habZeta τ F.neg) (conjMap Lφ)
    (fun m => conjMap (Ld m)))
  intro n v hv
  refine le_of_eq_of_le ?_ (hB n _ (orthonormal_star hv))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [srcMinus, ContinuousLinearMap.comp_apply, norm_habConjL_apply]
  rfl

end Sources

end MathlibExt.Analysis.Scattering.W12SourceColumns3D
