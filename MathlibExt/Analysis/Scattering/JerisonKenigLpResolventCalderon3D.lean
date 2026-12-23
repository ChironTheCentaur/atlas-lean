/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Gamma
public import MathlibExt.Analysis.PDE.HeatKernel

/-!
# The scale-invariant `L^{6/5} → L^6` frame for `L^{3/2}` potentials in 3D (AH85, rung 1)

Jerison–Kenig and Kenig–Ruiz–Sogge solve the complex geometrical optics equation
`ψ = G_ζ (q (1 + ψ))` for an unbounded potential `q ∈ L^{3/2}(ℝ³)` using a resolvent `G_ζ` that is
bounded `L^{6/5} → L^6` uniformly in `ζ`. The exponents are forced by scaling:
`(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`, so multiplication by `q ∈ L^{3/2}` maps `L^6` to `L^{6/5}`, and the
resolvent maps it back. Nothing gains a power of `|ζ|`, so the equation is solved by smallness,
after splitting `q` into an `L^{3/2}`-small part and a bounded part.

This file proves that operator-theoretic frame on `ℝ³` with no hypotheses on any particular
resolvent: every statement holds for an arbitrary bounded operator `G : L^{6/5} → L^6`. The
uniform bound for the Faddeev resolvent itself is a later rung.

## Main results

* `holderTriple_threeHalves_six`: `(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`.
* `mulPot q : L^6 →L L^{6/5}`, multiplication by `q ∈ L^{3/2}`, with `‖mulPot q‖ ≤ ‖q‖`.
* `cgoOp G q = G ∘ mulPot q : L^6 →L L^6`, with `‖cgoOp G q‖ ≤ ‖G‖ ‖q‖`.
* **`existsUnique_cgo_fixed`**: if `‖G‖ ‖q‖ < 1`, then for every `f ∈ L^6` there is exactly one
  `u ∈ L^6` with `u = f + G (q u)`, and `‖u‖ ≤ ‖f‖ / (1 - ‖G‖ ‖q‖)`.
* **`exists_split_small_bounded`**: every `q ∈ L^p` (`1 ≤ p`) is `q₁ + q₂` with `‖q₁‖_p ≤ ε`
  and `q₂` essentially bounded.
* **`exists_split_cgo`**: for `q ∈ L^{3/2}` and any `G`, the split can be chosen so that the small
  part is in the contraction regime `‖G‖ ‖q₁‖ ≤ 1/2`, whatever the size of `‖G‖`.

## Rung 3a: the explicit Faddeev kernel and its pointwise bound

For `ζ = τ (e₁ - i e₂)` the Faddeev resolvent of `Δ + 2ζ·∇` has, numerically, the closed form
`G(x) = e^{i τ x₂} g(x)` with real profile
`g = (4π)⁻¹ (A - 2·1_{x₁>0} e^{-τ x₁} / |x|)`, where `r = |(x₂, x₃)|` and
`A = (2π)⁻¹ ∫₀^{2π} (x₁ cos(τ r cos θ) + r cos θ sin(τ r cos θ)) / (x₁² + r² cos² θ) dθ`.
This section **defines** that kernel (`faddeevKernel3D`) and proves, with no hypotheses beyond
`τ ≥ 0` and `x₁ ≠ 0`, the scale-invariant bound

* **`norm_faddeevKernel3D_le`**: `‖G(x)‖ ≤ 8 / (π |x|)`, uniformly in `τ`;
* `faddeevProfile_axis`: on the negative `x₁`-axis `|g(x)| |x| = 1/(4π)`, the numerically sharp
  constant, so the order `1/|x|` cannot be improved.

The proof splits the angle at `π/3`; on `[π/3, π/2]` the oscillating term is handled by an Abel
summation against the bounded sine integral (`abs_sineIntegral_le : |Si y| ≤ 4`).
That this kernel is a fundamental solution of `Δ_ζ`, and equals `𝓕⁻¹[1/habSym]`, is **not**
proved here (rungs 3b and 3c): it is cross-checked against the Fourier integral numerically only.

## Rung 2 (started): the Newton kernel by heat subordination

Rung 2 (the `L^{6/5} → L^6` bound for convolution with `1/|x|`) goes through the Sobolev
inequality, which needs the Newton potential `u = f ∗ 1/(4π|x|)` with `-Δu = f`. That is built
from the heat kernel `MathlibExt.Analysis.PDE.HeatKernel.heatKernel`:

* `integral_heatKernel_R3`: `∫₀^∞ heatKernel t x dt = 1/(4π|x|)` for `x ≠ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal
open scoped NNReal

namespace MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The scale-invariant Hölder triple of the problem: `(3/2)⁻¹ + 6⁻¹ = (6/5)⁻¹`. -/
instance holderTriple_threeHalves_six : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) := by
  refine ⟨?_⟩
  have h1 : ((3 : ℝ≥0∞) / 2)⁻¹ = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h2 : (6 : ℝ≥0∞)⁻¹ = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  have h3 : ((6 : ℝ≥0∞) / 5)⁻¹ = ((5 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [h1, h2, h3, ← ENNReal.coe_add]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

instance fact_one_le_threeHalves : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

instance fact_one_le_six : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

instance fact_one_le_sixFifths : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

/-- `L^{3/2}(ℝ³)`, the scale-invariant class of potentials. -/
abbrev L32 := Lp ℂ (3 / 2) (volume : Measure R3)
/-- `L^6(ℝ³)`, where the CGO remainder lives. -/
abbrev L6 := Lp ℂ 6 (volume : Measure R3)
/-- `L^{6/5}(ℝ³)`, the dual source space. -/
abbrev L65 := Lp ℂ (6 / 5) (volume : Measure R3)

/-- Multiplication by a potential `q ∈ L^{3/2}`, as a bounded operator `L^6 → L^{6/5}`. -/
def mulPot (q : L32) : L6 →L[ℂ] L65 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6 (6 / 5) q

theorem mulPot_apply_ae (q : L32) (u : L6) :
    (mulPot q u : R3 → ℂ) =ᵐ[volume] fun x => q x * u x := by
  simpa [mulPot] using (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (6 / 5 : ℝ≥0∞)) q u

theorem norm_mulPot_le (q : L32) : ‖mulPot q‖ ≤ ‖q‖ := by
  have hB := (ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le (μ := (volume : Measure R3))
    (p := 3 / 2) (q := 6) (r := 6 / 5)
  have h := ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6
    (6 / 5)).le_opNorm q
  calc ‖mulPot q‖ ≤ ‖(ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) (3 / 2) 6
        (6 / 5)‖ * ‖q‖ := h
    _ ≤ 1 * ‖q‖ := by
        gcongr
        exact hB.trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    _ = ‖q‖ := one_mul _

/-- The CGO operator `u ↦ G (q u)` on `L^6`, for a resolvent `G : L^{6/5} → L^6`. -/
def cgoOp (G : L65 →L[ℂ] L6) (q : L32) : L6 →L[ℂ] L6 := G.comp (mulPot q)

theorem norm_cgoOp_le (G : L65 →L[ℂ] L6) (q : L32) : ‖cgoOp G q‖ ≤ ‖G‖ * ‖q‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_mulPot_le q) (norm_nonneg _))

/-- A fixed point of `u = f + T u` for a contraction `T` on a Banach space obeys the Neumann
bound. Used for the existence/uniqueness theorem below. -/
theorem norm_le_of_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {a : ℝ} (hTa : ‖T‖ ≤ a) (ha : a < 1) {f u : E} (hu : u = f + T u) :
    ‖u‖ ≤ ‖f‖ / (1 - a) := by
  have h1 : ‖u‖ ≤ ‖f‖ + a * ‖u‖ := by
    calc ‖u‖ = ‖f + T u‖ := by rw [← hu]
      _ ≤ ‖f‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖T‖ * ‖u‖ := by gcongr; exact T.le_opNorm u
      _ ≤ ‖f‖ + a * ‖u‖ := by gcongr
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Neumann solvability in the scale-invariant frame.** If `‖G‖ ‖q‖ < 1`, the CGO equation
`u = f + G (q u)` has exactly one solution `u ∈ L^6` for every `f ∈ L^6`, and
`‖u‖ ≤ ‖f‖ / (1 - ‖G‖ ‖q‖)`. -/
theorem existsUnique_cgo_fixed (G : L65 →L[ℂ] L6) (q : L32) (hsmall : ‖G‖ * ‖q‖ < 1)
    (f : L6) :
    ∃! u : L6, u = f + G (mulPot q u) ∧ ‖u‖ ≤ ‖f‖ / (1 - ‖G‖ * ‖q‖) := by
  set T := cgoOp G q with hT
  have hTn : ‖T‖ < 1 := (norm_cgoOp_le G q).trans_lt hsmall
  let U : (L6 →L[ℂ] L6)ˣ := Units.oneSub T hTn
  have hU : (U : L6 →L[ℂ] L6) = 1 - T := rfl
  set u : L6 := (↑U⁻¹ : L6 →L[ℂ] L6) f with hu
  have hfix : u = f + T u := by
    have h1 : (1 - T) u = f := by
      rw [← hU, hu]
      change ((U : L6 →L[ℂ] L6) * ↑U⁻¹) f = f
      rw [Units.mul_inv]
      rfl
    have h2 : (1 - T) u = u - T u := rfl
    rw [h2] at h1
    rw [← h1]
    abel
  refine ⟨u, ⟨hfix, norm_le_of_eq_add T (norm_cgoOp_le G q) hsmall hfix⟩, ?_⟩
  rintro v ⟨hv, -⟩
  have hv' : v = f + T v := hv
  have hd : v - u = T (v - u) := by
    rw [map_sub]
    calc v - u = (f + T v) - (f + T u) := by rw [← hv', ← hfix]
      _ = T v - T u := by abel
  have hz := norm_le_of_eq_add T (le_refl _) hTn (f := 0) (u := v - u) (by rw [zero_add]; exact hd)
  rw [norm_zero, zero_div] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- **Splitting an `L^p` potential.** Every `q ∈ L^p` is the sum of a part of
`L^p`-norm at most `ε` (the large values of `q`) and an essentially bounded part. -/
theorem exists_split_small_bounded {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℂ p (volume : Measure R3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₁ q₂ : Lp ℂ p (volume : Measure R3), ∃ M : ℝ, q = q₁ + q₂ ∧ ‖q₁‖ ≤ ε ∧
      ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M := by
  have hq : MemLp q p volume := Lp.memLp q
  obtain ⟨M, hM0, hM⟩ := hq.eLpNorm_indicator_norm_ge_pos_le (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε)
  set S : Set R3 := {x | M ≤ ‖q x‖₊}
  have hS : NullMeasurableSet S volume :=
    nullMeasurableSet_le aemeasurable_const
      (Lp.aestronglyMeasurable q).nnNorm.aemeasurable.coe_nnreal_real
  have hm₁ : MemLp (S.indicator q) p volume :=
    hq.of_le ((Lp.aestronglyMeasurable q).indicator₀ hS)
      (Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
  have hm₂ : MemLp (Sᶜ.indicator q) p volume :=
    hq.of_le ((Lp.aestronglyMeasurable q).indicator₀ hS.compl)
      (Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
  refine ⟨hm₁.toLp _, hm₂.toLp _, M, ?_, ?_, ?_⟩
  · rw [← MemLp.toLp_add]
    conv_lhs => rw [← Lp.toLp_coeFn q hq]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => by
      simp [Set.indicator_self_add_compl_apply]
  · rw [Lp.norm_toLp]
    have hfin : eLpNorm (S.indicator q) p volume ≠ ∞ := hm₁.eLpNorm_ne_top
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le, ENNReal.ofReal_toReal hfin]
    exact hM
  · filter_upwards [hm₂.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS), norm_zero]
      exact hM0.le
    · rw [Set.indicator_of_mem (Set.mem_compl hxS)]
      simp only [S, Set.mem_ofPred_eq, not_le] at hxS
      exact (by simpa using hxS.le)

/-- **The scale-invariant split.** For `q ∈ L^{3/2}` and *any* resolvent `G : L^{6/5} → L^6`
(however large its norm), `q = q₁ + q₂` with `q₁` in the contraction regime
`‖G‖ ‖q₁‖ ≤ 1/2` and `q₂` essentially bounded. The bounded part is what the decaying (non
scale-invariant) estimates of later rungs handle. -/
theorem exists_split_cgo (G : L65 →L[ℂ] L6) (q : L32) :
    ∃ q₁ q₂ : L32, ∃ M : ℝ, q = q₁ + q₂ ∧ ‖G‖ * ‖q₁‖ ≤ 1 / 2 ∧
      ∀ᵐ x ∂volume, ‖q₂ x‖ ≤ M := by
  have hε : (0 : ℝ) < 1 / (2 * (‖G‖ + 1)) := by positivity
  obtain ⟨q₁, q₂, M, hq, h₁, h₂⟩ :=
    exists_split_small_bounded (p := 3 / 2) q hε
  refine ⟨q₁, q₂, M, hq, ?_, h₂⟩
  have hG : 0 ≤ ‖G‖ := norm_nonneg _
  calc ‖G‖ * ‖q₁‖ ≤ ‖G‖ * (1 / (2 * (‖G‖ + 1))) := by gcongr
    _ ≤ (‖G‖ + 1) * (1 / (2 * (‖G‖ + 1))) := by gcongr; linarith
    _ = 1 / 2 := by field_simp

/-- **Small `L^{3/2}` potentials need no decay.** If `‖G‖ ‖q‖ ≤ 1/2`, the CGO equation has a
unique solution for every source, with `‖u‖ ≤ 2 ‖f‖`: the bound does not depend on `ζ` beyond
`‖G_ζ‖`, so a `ζ`-uniform resolvent bound gives a `ζ`-uniform solution. -/
theorem existsUnique_cgo_of_half (G : L65 →L[ℂ] L6) (q : L32) (hsmall : ‖G‖ * ‖q‖ ≤ 1 / 2)
    (f : L6) :
    ∃! u : L6, u = f + G (mulPot q u) ∧ ‖u‖ ≤ 2 * ‖f‖ := by
  obtain ⟨u, ⟨hu, hb⟩, huniq⟩ := existsUnique_cgo_fixed G q (by linarith) f
  have h2 : ‖f‖ / (1 - ‖G‖ * ‖q‖) ≤ 2 * ‖f‖ := by
    rw [div_le_iff₀ (by linarith)]
    have := norm_nonneg f
    nlinarith
  refine ⟨u, ⟨hu, hb.trans h2⟩, fun v ⟨hv, _⟩ => ?_⟩
  have hvb := norm_le_of_eq_add (cgoOp G q) (norm_cgoOp_le G q) (by linarith) (f := f) (u := v) hv
  exact (huniq v ⟨hv, hvb⟩)


section KernelBound

open Real intervalIntegral Set


/-- The sine integral `Si y = ∫₀^y sinc`. -/
noncomputable def sineIntegral (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, sinc u

theorem hasDerivAt_sineIntegral (y : ℝ) : HasDerivAt sineIntegral (sinc y) y :=
  (continuous_sinc.integral_hasStrictDerivAt 0 y).hasDerivAt

theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx]; field_simp

/-- Abel/second-mean-value bound: if `h` has a primitive bounded by `M`, then
`|∫ h ψ| ≤ M (|ψ a| + |ψ b| + ∫ |ψ'|)`. -/
theorem abs_integral_mul_le_of_primitive {a b M : ℝ} {h S ψ ψ' : ℝ → ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (h x) x) (hψ : ∀ x ∈ uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hh : IntervalIntegrable h volume a b) (hψ' : IntervalIntegrable ψ' volume a b)
    (hM : ∀ x ∈ uIcc a b, |S x| ≤ M) :
    |∫ x in a..b, h x * ψ x| ≤ M * (|ψ a| + |ψ b| + ∫ x in a..b, |ψ' x|) := by
  have hparts := integral_mul_deriv_eq_deriv_mul hψ hS hψ' hh
  have e : (∫ x in a..b, h x * ψ x) = ∫ x in a..b, ψ x * h x := by simp_rw [mul_comm]
  rw [e, hparts]
  have hSc : ContinuousOn S (uIcc a b) := fun x hx => (hS x hx).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a left_mem_uIcc)
  have h1 : |ψ b * S b| ≤ M * |ψ b| := by
    rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM b right_mem_uIcc) (abs_nonneg _)
  have h2 : |ψ a * S a| ≤ M * |ψ a| := by
    rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM a left_mem_uIcc) (abs_nonneg _)
  have hint : IntervalIntegrable (fun x => ψ' x * S x) volume a b := hψ'.mul_continuousOn hSc
  have h3 : |∫ x in a..b, ψ' x * S x| ≤ M * ∫ x in a..b, |ψ' x| := by
    calc |∫ x in a..b, ψ' x * S x| ≤ ∫ x in a..b, |ψ' x * S x| :=
          abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, M * |ψ' x| := by
          apply integral_mono_on hab hint.abs (hψ'.abs.const_mul M)
          intro x hx
          rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM x (Icc_subset_uIcc hx)) (abs_nonneg _)
      _ = M * ∫ x in a..b, |ψ' x| := integral_const_mul _ _
  calc |ψ b * S b - ψ a * S a - ∫ x in a..b, ψ' x * S x|
      ≤ |ψ b * S b| + |ψ a * S a| + |∫ x in a..b, ψ' x * S x| := by
        have := abs_sub (ψ b * S b - ψ a * S a) (∫ x in a..b, ψ' x * S x)
        have := abs_sub (ψ b * S b) (ψ a * S a)
        linarith
    _ ≤ M * |ψ b| + M * |ψ a| + M * ∫ x in a..b, |ψ' x| := by linarith
    _ = M * (|ψ a| + |ψ b| + ∫ x in a..b, |ψ' x|) := by ring

theorem abs_sineIntegral_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) : |sineIntegral y| ≤ 4 := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have := norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := 1) (f := sinc)
      (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one x)
    rw [Real.norm_eq_abs] at this
    unfold sineIntegral
    calc _ ≤ 1 * |y - 0| := this
      _ ≤ 4 := by rw [sub_zero, abs_of_nonneg hy]; linarith
  · have hsplit : sineIntegral y = (∫ u in (0 : ℝ)..1, sinc u) + ∫ u in (1 : ℝ)..y, sinc u :=
      (integral_add_adjacent_intervals (continuous_sinc.intervalIntegrable _ _)
        (continuous_sinc.intervalIntegrable _ _)).symm
    have hA : |∫ u in (0 : ℝ)..1, sinc u| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1) (f := sinc)
        (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one x)
      rw [Real.norm_eq_abs] at this; simpa using this
    have hpos : ∀ x ∈ uIcc (1 : ℝ) y, 0 < x := fun x hx => by
      rw [uIcc_of_le hy1.le] at hx; linarith [hx.1]
    have hcongr : (∫ u in (1 : ℝ)..y, sinc u) = ∫ u in (1 : ℝ)..y, sin u * u⁻¹ := by
      apply integral_congr
      intro x hx
      simp only
      rw [sinc_of_ne_zero (hpos x hx).ne', div_eq_mul_inv]
    have hB := abs_integral_mul_le_of_primitive (a := 1) (b := y) (M := 1) (h := sin)
      (S := fun x => -cos x) (ψ := fun x => x⁻¹) (ψ' := fun x => -(x ^ 2)⁻¹) hy1.le
      (fun x _ => by
        have := (hasDerivAt_cos x).neg
        simp only [neg_neg] at this
        exact this)
      (fun x hx => hasDerivAt_inv (hpos x hx).ne')
      (continuous_sin.intervalIntegrable 1 y)
      ((ContinuousOn.inv₀ (continuousOn_pow 2)
        (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).neg.intervalIntegrable)
      (fun x _ => by simpa using abs_cos_le_one x)
    have hI : (∫ x in (1 : ℝ)..y, |-(x ^ 2)⁻¹|) = 1 - y⁻¹ := by
      have : (∫ x in (1 : ℝ)..y, |-(x ^ 2)⁻¹|) = ∫ x in (1 : ℝ)..y, (x ^ 2)⁻¹ := by
        apply integral_congr; intro x hx
        simp only [abs_neg]; exact abs_of_pos (by have := hpos x hx; positivity)
      rw [this, integral_eq_sub_of_hasDerivAt (f := fun x => -x⁻¹)]
      · simp; ring
      · intro x hx
        have := (hasDerivAt_inv (hpos x hx).ne').neg
        simp only [neg_neg] at this
        exact this
      · exact (ContinuousOn.inv₀ (continuousOn_pow 2)
          (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).intervalIntegrable
    rw [hI] at hB
    have hy0 : 0 < y⁻¹ := inv_pos.mpr (by linarith)
    have hyl : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1.le
    rw [hsplit, hcongr]
    have : |∫ u in (1 : ℝ)..y, sin u * u⁻¹| ≤ 3 := by
      refine hB.trans ?_
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1⁻¹), abs_of_pos hy0]; simp; linarith
    calc _ ≤ |∫ u in (0 : ℝ)..1, sinc u| + |∫ u in (1 : ℝ)..y, sin u * u⁻¹| := abs_add_le _ _
      _ ≤ 4 := by linarith

theorem sineIntegral_neg (y : ℝ) : sineIntegral (-y) = -sineIntegral y := by
  unfold sineIntegral
  have : (∫ u in (0 : ℝ)..(-y), sinc u) = ∫ u in (0 : ℝ)..(-y), sinc (-u) := by
    simp_rw [sinc_neg]
  rw [this, integral_comp_neg, neg_neg, neg_zero, integral_symm]

theorem abs_sineIntegral_le (y : ℝ) : |sineIntegral y| ≤ 4 := by
  rcases le_or_gt 0 y with hy | hy
  · exact abs_sineIntegral_le_of_nonneg hy
  · have := abs_sineIntegral_le_of_nonneg (y := -y) (by linarith)
    rwa [sineIntegral_neg, abs_neg] at this


/-- Even functions of `cos θ`: the integral over a period is four times the quarter period. -/
theorem integral_comp_cos_two_pi {F : ℝ → ℝ} (hF : Continuous F) (heven : ∀ c, F (-c) = F c) :
    (∫ θ in (0 : ℝ)..2 * π, F (cos θ)) = 4 * ∫ θ in (0 : ℝ)..π / 2, F (cos θ) := by
  have hc : Continuous fun θ => F (cos θ) := hF.comp continuous_cos
  have h1 : (∫ θ in (0 : ℝ)..2 * π, F (cos θ)) =
      (∫ θ in (0 : ℝ)..π, F (cos θ)) + ∫ θ in π..2 * π, F (cos θ) :=
    (integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h2 : (∫ θ in π..2 * π, F (cos θ)) = ∫ θ in (0 : ℝ)..π, F (cos θ) := by
    have := integral_comp_sub_left (fun θ => F (cos θ)) (2 * π) (a := 0) (b := π)
    simp only [cos_two_pi_sub, sub_zero] at this
    rw [this]; congr 1; ring
  have h3 : (∫ θ in (0 : ℝ)..π, F (cos θ)) =
      (∫ θ in (0 : ℝ)..π / 2, F (cos θ)) + ∫ θ in π / 2..π, F (cos θ) :=
    (integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h4 : (∫ θ in π / 2..π, F (cos θ)) = ∫ θ in (0 : ℝ)..π / 2, F (cos θ) := by
    have := integral_comp_sub_left (fun θ => F (cos θ)) π (a := 0) (b := π / 2)
    simp only [cos_pi_sub, heven, sub_zero] at this
    rw [this]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

theorem half_le_cos_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 3) : 1 / 2 ≤ cos θ := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h1

theorem half_le_sin_of_mem {θ : ℝ} (h0 : π / 3 ≤ θ) (h1 : θ ≤ π / 2) : 1 / 2 ≤ sin θ := by
  have : sin (π / 6) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 (by linarith [pi_pos])
  rwa [sin_pi_div_six] at this

theorem cos_nonneg_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : 0 ≤ cos θ :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1

/-- Integrand of the `sin`-part. -/
noncomputable def qf (α β θ : ℝ) : ℝ := cos θ * sin (β * cos θ) / (α ^ 2 + cos θ ^ 2)
/-- Weight in the Abel step. -/
noncomputable def qψ (α θ : ℝ) : ℝ := cos θ ^ 2 / ((α ^ 2 + cos θ ^ 2) * sin θ)
/-- Its derivative. -/
noncomputable def qψ' (α θ : ℝ) : ℝ := -(2 * cos θ * α ^ 2 / (α ^ 2 + cos θ ^ 2) ^ 2) -
    cos θ ^ 3 / ((α ^ 2 + cos θ ^ 2) * sin θ ^ 2)
/-- The oscillating factor, `-(d/dθ) Si(β cos θ)`. -/
noncomputable def qh (β θ : ℝ) : ℝ := β * sinc (β * cos θ) * sin θ

theorem den_pos (α θ : ℝ) (hα : α ≠ 0) : 0 < α ^ 2 + cos θ ^ 2 := by positivity

theorem continuous_qf (α β : ℝ) (hα : α ≠ 0) : Continuous (qf α β) := by
  unfold qf
  exact ((continuous_cos.mul (continuous_sin.comp (continuous_const.mul continuous_cos)))).div
    (continuous_const.add (continuous_cos.pow 2)) (fun θ => (den_pos α θ hα).ne')

theorem continuous_qh (β : ℝ) : Continuous (qh β) := by
  unfold qh
  exact (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_cos))).mul
    continuous_sin

/-- The `sin`-part over a quarter period: bounded uniformly in `α ≠ 0` and `β`. -/
theorem abs_integral_quarter_sin_le (α β : ℝ) (hα : α ≠ 0) :
    |∫ θ in (0 : ℝ)..π / 2, qf α β θ| ≤ 2 * (π / 3) + 16 := by
  have hden := fun θ => den_pos α θ hα
  have hfc := continuous_qf α β hα
  have hsplit : (∫ θ in (0 : ℝ)..π / 2, qf α β θ) =
      (∫ θ in (0 : ℝ)..π / 3, qf α β θ) + ∫ θ in π / 3..π / 2, qf α β θ :=
    (integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
  have hP1 : |∫ θ in (0 : ℝ)..π / 3, qf α β θ| ≤ 2 * (π / 3) := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := π / 3) (C := 2) (f := qf α β) (by
      intro θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hc := half_le_cos_of_mem hθ.1.le hθ.2
      rw [Real.norm_eq_abs]
      unfold qf
      rw [abs_div, abs_mul, abs_of_pos (hden θ), abs_of_pos (by linarith : 0 < cos θ)]
      rw [div_le_iff₀ (hden θ)]
      have := abs_sin_le_one (β * cos θ)
      nlinarith [sq_nonneg α])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < π / 3)] at this
    exact this
  have hab : π / 3 ≤ π / 2 := by linarith [pi_pos]
  have hmem : ∀ θ ∈ uIcc (π / 3) (π / 2), π / 3 ≤ θ ∧ θ ≤ π / 2 := fun θ hθ => by
    rw [uIcc_of_le hab] at hθ; exact hθ
  have hsin : ∀ θ ∈ uIcc (π / 3) (π / 2), 1 / 2 ≤ sin θ := fun θ hθ =>
    half_le_sin_of_mem (hmem θ hθ).1 (hmem θ hθ).2
  have hcos : ∀ θ ∈ uIcc (π / 3) (π / 2), 0 ≤ cos θ := fun θ hθ =>
    cos_nonneg_of_mem (by linarith [(hmem θ hθ).1, pi_pos]) (hmem θ hθ).2
  have hψd : ∀ θ ∈ uIcc (π / 3) (π / 2), HasDerivAt (qψ α) (qψ' α θ) θ := by
    intro θ hθ
    have hs : sin θ ≠ 0 := (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne'
    have hN : HasDerivAt (fun θ => cos θ ^ 2) (↑2 * cos θ ^ (2 - 1) * (-sin θ)) θ :=
      (hasDerivAt_cos θ).fun_pow 2
    have hD : HasDerivAt (fun θ => (α ^ 2 + cos θ ^ 2) * sin θ)
        ((↑2 * cos θ ^ (2 - 1) * (-sin θ)) * sin θ + (α ^ 2 + cos θ ^ 2) * cos θ) θ :=
      (hN.const_add (α ^ 2)).fun_mul (hasDerivAt_sin θ)
    have hq := hN.fun_div hD (mul_ne_zero (hden θ).ne' hs)
    unfold qψ
    convert hq using 1
    unfold qψ'
    have hd := (hden θ).ne'
    field_simp
    ring
  have hψ'c : ContinuousOn (qψ' α) (uIcc (π / 3) (π / 2)) := by
    unfold qψ'
    apply ContinuousOn.sub
    · exact (Continuous.continuousOn ((continuous_const.mul continuous_cos).mul continuous_const
        |>.div ((continuous_const.add (continuous_cos.pow 2)).pow 2)
          (fun θ => pow_ne_zero 2 (hden θ).ne'))).neg
    · apply ContinuousOn.div (continuous_cos.pow 3).continuousOn
        ((continuous_const.add (continuous_cos.pow 2)).mul (continuous_sin.pow 2)).continuousOn
      intro θ hθ
      exact mul_ne_zero (hden θ).ne' (pow_ne_zero 2 (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne')
  have hSd : ∀ θ ∈ uIcc (π / 3) (π / 2),
      HasDerivAt (fun θ => -sineIntegral (β * cos θ)) (qh β θ) θ := by
    intro θ _
    have := ((hasDerivAt_sineIntegral (β * cos θ)).comp θ ((hasDerivAt_cos θ).const_mul β)).neg
    convert this using 1
    all_goals first | (unfold qh; ring) | (funext t; simp [Function.comp_def])
  have hB := abs_integral_mul_le_of_primitive (M := 4) hab hSd hψd
    ((continuous_qh β).intervalIntegrable _ _)
    (hψ'c.intervalIntegrable) (fun θ _ => by rw [abs_neg]; exact abs_sineIntegral_le _)
  have heq : (∫ θ in π / 3..π / 2, qf α β θ) = ∫ θ in π / 3..π / 2, qh β θ * qψ α θ := by
    apply integral_congr
    intro θ hθ
    have hs : sin θ ≠ 0 := (by linarith [hsin θ hθ] : (0:ℝ) < sin θ).ne'
    have hd := (hden θ).ne'
    unfold qf qh qψ
    dsimp only
    have key : β * sinc (β * cos θ) * sin θ * (cos θ ^ 2 / ((α ^ 2 + cos θ ^ 2) * sin θ)) =
        (β * cos θ * sinc (β * cos θ)) * cos θ / (α ^ 2 + cos θ ^ 2) := by
      field_simp
    rw [key, mul_sinc]; ring
  have hψa : |qψ α (π / 3)| ≤ 2 := by
    have hs := hsin (π / 3) left_mem_uIcc
    unfold qψ
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (mul_pos (hden _) (by linarith))]
    nlinarith [sq_nonneg (cos (π / 3)), hden (π / 3), sq_nonneg α]
  have hψb : qψ α (π / 2) = 0 := by simp [qψ]
  have hψ'neg : ∀ θ ∈ uIcc (π / 3) (π / 2), qψ' α θ ≤ 0 := by
    intro θ hθ
    have hc := hcos θ hθ
    unfold qψ'
    have h1 : 0 ≤ 2 * cos θ * α ^ 2 / (α ^ 2 + cos θ ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ cos θ ^ 3 / ((α ^ 2 + cos θ ^ 2) * sin θ ^ 2) := by positivity
    linarith
  have hint : (∫ θ in π / 3..π / 2, |qψ' α θ|) = qψ α (π / 3) - qψ α (π / 2) := by
    have : (∫ θ in π / 3..π / 2, |qψ' α θ|) = ∫ θ in π / 3..π / 2, -qψ' α θ := by
      apply integral_congr; intro θ hθ; exact abs_of_nonpos (hψ'neg θ hθ)
    rw [this, intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivAt hψd hψ'c.intervalIntegrable]
    ring
  have hP2 : |∫ θ in π / 3..π / 2, qf α β θ| ≤ 16 := by
    rw [heq]
    refine hB.trans ?_
    rw [hint, hψb, abs_zero]
    have : qψ α (π / 3) ≤ 2 := (le_abs_self _).trans hψa
    nlinarith
  calc |∫ θ in (0 : ℝ)..π / 2, qf α β θ|
      ≤ |∫ θ in (0 : ℝ)..π / 3, qf α β θ| + |∫ θ in π / 3..π / 2, qf α β θ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 2 * (π / 3) + 16 := by linarith

/-- Integrand of the `cos`-part. -/
noncomputable def qc (α β θ : ℝ) : ℝ := α * cos (β * cos θ) / (α ^ 2 + cos θ ^ 2)

theorem continuous_qc (α β : ℝ) (hα : α ≠ 0) : Continuous (qc α β) := by
  unfold qc
  exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_cos))).div
    (continuous_const.add (continuous_cos.pow 2)) (fun θ => (den_pos α θ hα).ne')

/-- The `cos`-part over a quarter period: bounded uniformly in `α ≠ 0` and `β`. -/
theorem abs_integral_quarter_cos_le (α β : ℝ) (hα : α ≠ 0) :
    |∫ θ in (0 : ℝ)..π / 2, qc α β θ| ≤ π / 3 + π := by
  have hden := fun θ => den_pos α θ hα
  have hfc := continuous_qc α β hα
  have hsplit : (∫ θ in (0 : ℝ)..π / 2, qc α β θ) =
      (∫ θ in (0 : ℝ)..π / 3, qc α β θ) + ∫ θ in π / 3..π / 2, qc α β θ :=
    (integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
  have hpt : ∀ θ, |qc α β θ| ≤ |α| / (α ^ 2 + cos θ ^ 2) := by
    intro θ
    unfold qc
    rw [abs_div, abs_mul, abs_of_pos (hden θ)]
    gcongr
    calc |α| * |cos (β * cos θ)| ≤ |α| * 1 := by gcongr; exact abs_cos_le_one _
      _ = |α| := mul_one _
  have hP1 : |∫ θ in (0 : ℝ)..π / 3, qc α β θ| ≤ π / 3 := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := π / 3) (C := 1) (f := qc α β) (by
      intro θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have hc := half_le_cos_of_mem hθ.1.le hθ.2
      rw [Real.norm_eq_abs]
      refine (hpt θ).trans ?_
      rw [div_le_one (hden θ)]
      have h1 : |α| ^ 2 = α ^ 2 := sq_abs α
      nlinarith [abs_nonneg α, sq_nonneg (|α| - 1 / 2)])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < π / 3), one_mul] at this
    exact this
  have hab : π / 3 ≤ π / 2 := by linarith [pi_pos]
  have hmem : ∀ θ ∈ Icc (π / 3) (π / 2), 1 / 2 ≤ sin θ := fun θ hθ =>
    half_le_sin_of_mem hθ.1 hθ.2
  have ha : 0 < |α| := abs_pos.mpr hα
  set g : ℝ → ℝ := fun θ => 2 * |α| * sin θ / (α ^ 2 + cos θ ^ 2) with hg
  have hgc : Continuous g := by
    rw [hg]
    exact ((continuous_const.mul continuous_sin)).div
      (continuous_const.add (continuous_cos.pow 2)) (fun θ => (hden θ).ne')
  have hFd : ∀ θ ∈ uIcc (π / 3) (π / 2),
      HasDerivAt (fun θ => -(2 * arctan (cos θ / |α|))) (g θ) θ := by
    intro θ _
    have h1 := (((hasDerivAt_cos θ).div_const |α|).arctan).const_mul 2 |>.neg
    convert h1 using 1
    rw [hg]
    have h2 : |α| ^ 2 = α ^ 2 := sq_abs α
    have h3 := (hden θ).ne'
    field_simp
    rw [h2]
  have hP2 : |∫ θ in π / 3..π / 2, qc α β θ| ≤ π := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (f := qc α β) (μ := volume) hab
    have hmono : (∫ θ in π / 3..π / 2, |qc α β θ|) ≤ ∫ θ in π / 3..π / 2, g θ := by
      apply intervalIntegral.integral_mono_on hab (hfc.abs.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
      intro θ hθ
      refine (hpt θ).trans ?_
      rw [hg]
      dsimp only
      rw [div_le_div_iff_of_pos_right (hden θ)]
      nlinarith [hmem θ hθ]
    have hval := integral_eq_sub_of_hasDerivAt hFd (hgc.intervalIntegrable _ _)
    rw [hval] at hmono
    simp only [cos_pi_div_two, zero_div, arctan_zero, mul_zero, neg_zero, zero_sub,
      neg_neg] at hmono
    have := arctan_lt_pi_div_two (cos (π / 3) / |α|)
    linarith
  calc |∫ θ in (0 : ℝ)..π / 2, qc α β θ|
      ≤ |∫ θ in (0 : ℝ)..π / 3, qc α β θ| + |∫ θ in π / 3..π / 2, qc α β θ| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ π / 3 + π := by linarith

/-- The angular integrand of the averaged part `A` of the Faddeev profile. -/
noncomputable def avgIntegrand (τ x₁ r θ : ℝ) : ℝ :=
  (x₁ * cos (τ * r * cos θ) + r * cos θ * sin (τ * r * cos θ)) / (x₁ ^ 2 + r ^ 2 * cos θ ^ 2)

/-- `A(x₁, r) = (2π)⁻¹ ∫₀^{2π} avgIntegrand`. -/
noncomputable def faddeevAvg (τ x₁ r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ

theorem abs_faddeevAvg_le_of_le {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) (hr : r ≤ |x₁|) :
    |faddeevAvg τ x₁ r| ≤ 2 / |x₁| := by
  have hx1 : 0 < |x₁| := abs_pos.mpr hx
  have hpt : ∀ θ, ‖avgIntegrand τ x₁ r θ‖ ≤ 2 / |x₁| := by
    intro θ
    rw [Real.norm_eq_abs]
    unfold avgIntegrand
    have hd : x₁ ^ 2 ≤ x₁ ^ 2 + r ^ 2 * cos θ ^ 2 := by nlinarith [sq_nonneg (r * cos θ)]
    have hd0 : 0 < x₁ ^ 2 := by positivity
    rw [abs_div, abs_of_pos (show 0 < x₁ ^ 2 + r ^ 2 * cos θ ^ 2 by linarith),
      div_le_div_iff₀ (by linarith) hx1]
    have hn : |x₁ * cos (τ * r * cos θ) + r * cos θ * sin (τ * r * cos θ)| ≤ 2 * |x₁| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
      have := abs_cos_le_one (τ * r * cos θ)
      have := abs_cos_le_one θ
      have := abs_sin_le_one (τ * r * cos θ)
      have h1 : |x₁| * |cos (τ * r * cos θ)| ≤ |x₁| := by
        nlinarith [abs_nonneg (cos (τ * r * cos θ))]
      have hcs : |cos θ| * |sin (τ * r * cos θ)| ≤ 1 := by
        nlinarith [abs_nonneg (cos θ), abs_nonneg (sin (τ * r * cos θ))]
      have h2 : r * |cos θ| * |sin (τ * r * cos θ)| ≤ r := by
        calc r * |cos θ| * |sin (τ * r * cos θ)| = r * (|cos θ| * |sin (τ * r * cos θ)|) := by ring
          _ ≤ r * 1 := by gcongr
          _ = r := mul_one r
      linarith
    have hsq : |x₁| * |x₁| = x₁ ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have hI := norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 2 / |x₁|)
    (f := avgIntegrand τ x₁ r) (fun θ _ => hpt θ)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hI
  unfold faddeevAvg
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ|
      ≤ (2 * π)⁻¹ * (2 / |x₁| * (2 * π)) := by gcongr
    _ = 2 / |x₁| := by field_simp

theorem abs_faddeevAvg_le_of_lt {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr : |x₁| < r) :
    |faddeevAvg τ x₁ r| ≤ 15 / r := by
  have hr0 : 0 < r := (abs_nonneg x₁).trans_lt hr
  set α := x₁ / r with hαdef
  set β := τ * r with hβdef
  have hα : α ≠ 0 := div_ne_zero hx hr0.ne'
  set F : ℝ → ℝ := fun c => α * cos (β * c) / (α ^ 2 + c ^ 2) + c * sin (β * c) / (α ^ 2 + c ^ 2)
    with hF
  have hden : ∀ c : ℝ, 0 < α ^ 2 + c ^ 2 := fun c => by positivity
  have hFc : Continuous F := by
    rw [hF]
    exact ((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add (continuous_id.pow 2)) (fun c => (hden c).ne')).add
      ((continuous_id.mul (continuous_sin.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add (continuous_id.pow 2)) (fun c => (hden c).ne'))
  have hFe : ∀ c, F (-c) = F c := by
    intro c; rw [hF]; dsimp only
    rw [mul_neg, cos_neg, sin_neg, neg_sq]; ring
  have hpt : ∀ θ, avgIntegrand τ x₁ r θ = r⁻¹ * F (cos θ) := by
    intro θ
    unfold avgIntegrand
    rw [hF, hαdef, hβdef]
    dsimp only
    have := hden (cos θ)
    rw [hαdef] at this
    field_simp
  have hint : (∫ θ in (0 : ℝ)..2 * π, avgIntegrand τ x₁ r θ) =
      r⁻¹ * (4 * ((∫ θ in (0 : ℝ)..π / 2, qc α β θ) + ∫ θ in (0 : ℝ)..π / 2, qf α β θ)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_comp_cos_two_pi hFc hFe]
    congr 2
    rw [← intervalIntegral.integral_add ((continuous_qc α β hα).intervalIntegrable _ _)
      ((continuous_qf α β hα).intervalIntegrable _ _)]
    rfl
  have hq := abs_integral_quarter_cos_le α β hα
  have hs := abs_integral_quarter_sin_le α β hα
  unfold faddeevAvg
  rw [hint, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹),
    abs_of_pos (inv_pos.mpr hr0), abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hsum := (abs_add_le (∫ θ in (0 : ℝ)..π / 2, qc α β θ) (∫ θ in (0 : ℝ)..π / 2, qf α β θ))
  have hpi := pi_gt_three
  have hB : |(∫ θ in (0 : ℝ)..π / 2, qc α β θ) + ∫ θ in (0 : ℝ)..π / 2, qf α β θ| ≤ 2 * π + 16 := by
    linarith
  calc (2 * π)⁻¹ * (r⁻¹ * (4 * |(∫ θ in (0 : ℝ)..π / 2, qc α β θ) +
        ∫ θ in (0 : ℝ)..π / 2, qf α β θ|))
      ≤ (2 * π)⁻¹ * (r⁻¹ * (4 * (2 * π + 16))) := by gcongr
    _ = (4 + 32 / π) / r := by field_simp; ring
    _ ≤ 15 / r := by
        gcongr
        have : 32 / π ≤ 11 := by rw [div_le_iff₀ pi_pos]; linarith
        linarith

/-- The averaged part is `O(1/|x|)`, with `|x| = √(x₁² + r²)`. -/
theorem abs_faddeevAvg_le {τ x₁ r : ℝ} (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) :
    |faddeevAvg τ x₁ r| ≤ 30 / √(x₁ ^ 2 + r ^ 2) := by
  have hx1 : 0 < |x₁| := abs_pos.mpr hx
  have hnorm : √(x₁ ^ 2 + r ^ 2) ≤ |x₁| + r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x₁, mul_nonneg hx1.le hr0]
  have hpos : 0 < √(x₁ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases le_or_gt r |x₁| with hr | hr
  · refine (abs_faddeevAvg_le_of_le hx hr0 hr).trans ?_
    rw [div_le_div_iff₀ hx1 hpos]
    linarith
  · refine (abs_faddeevAvg_le_of_lt hx hr).trans ?_
    rw [div_le_div_iff₀ (by linarith) hpos]
    linarith

/-- The real profile `g` of the explicit Faddeev kernel. -/
noncomputable def faddeevProfile (τ x₁ r : ℝ) : ℝ :=
  (4 * π)⁻¹ * (faddeevAvg τ x₁ r - 2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) / √(x₁ ^ 2 + r ^ 2))

theorem abs_faddeevProfile_le {τ x₁ r : ℝ} (hτ : 0 ≤ τ) (hx : x₁ ≠ 0) (hr0 : 0 ≤ r) :
    |faddeevProfile τ x₁ r| ≤ 8 / (π * √(x₁ ^ 2 + r ^ 2)) := by
  have hpos : 0 < √(x₁ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hA := abs_faddeevAvg_le (τ := τ) hx hr0
  have hE : |2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) / √(x₁ ^ 2 + r ^ 2)| ≤
      2 / √(x₁ ^ 2 + r ^ 2) := by
    rw [abs_div, abs_of_pos hpos]
    gcongr
    split_ifs with h
    · rw [abs_mul, abs_two, abs_of_pos (exp_pos _)]
      have : exp (-(τ * x₁)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      linarith
    · simp
  unfold faddeevProfile
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (4 * π)⁻¹)]
  calc (4 * π)⁻¹ * |faddeevAvg τ x₁ r - 2 * (if 0 < x₁ then exp (-(τ * x₁)) else 0) /
        √(x₁ ^ 2 + r ^ 2)|
      ≤ (4 * π)⁻¹ * (30 / √(x₁ ^ 2 + r ^ 2) + 2 / √(x₁ ^ 2 + r ^ 2)) := by
        gcongr; exact (abs_sub _ _).trans (add_le_add hA hE)
    _ = 8 / (π * √(x₁ ^ 2 + r ^ 2)) := by field_simp; ring

/-- On the negative `x₁`-axis the profile is `-1/(4π|x₁|)`: the constant `1/(4π)` is attained. -/
theorem faddeevProfile_axis {τ x₁ : ℝ} (hx : x₁ < 0) :
    faddeevProfile τ x₁ 0 = -(4 * π)⁻¹ / |x₁| := by
  have hx0 : x₁ ≠ 0 := hx.ne
  have hI : ∀ θ, avgIntegrand τ x₁ 0 θ = x₁⁻¹ := by
    intro θ; unfold avgIntegrand; simp; field_simp
  unfold faddeevProfile faddeevAvg
  simp_rw [hI]
  simp [not_lt.mpr hx.le, abs_of_neg hx]
  field_simp


/-- The explicit Faddeev kernel on `ℝ³`, `G(x) = e^{i τ x₂} g(x₁, |(x₂, x₃)|)`
(coordinates `x 0, x 1, x 2`). -/
noncomputable def faddeevKernel3D (τ : ℝ) (x : R3) : ℂ :=
  Complex.exp (((τ * x 1 : ℝ) : ℂ) * Complex.I) *
    (faddeevProfile τ (x 0) √(x 1 ^ 2 + x 2 ^ 2) : ℂ)

theorem norm_R3_eq (x : R3) : ‖x‖ = √(x 0 ^ 2 + √(x 1 ^ 2 + x 2 ^ 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

/-- **Rung 3a.** The explicit Faddeev kernel is `O(1/|x|)` uniformly in `τ ≥ 0`. -/
theorem norm_faddeevKernel3D_le {τ : ℝ} (hτ : 0 ≤ τ) (x : R3) (hx : x 0 ≠ 0) :
    ‖faddeevKernel3D τ x‖ ≤ 8 / (π * ‖x‖) := by
  unfold faddeevKernel3D
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_R3_eq]
  exact abs_faddeevProfile_le hτ hx (Real.sqrt_nonneg _)

end KernelBound

section NewtonKernel

open Real Set


/-- The heat kernel profile on `ℝ³`: `H(s, ρ) = (4πs)^{-3/2} e^{-ρ²/(4s)}`. -/
noncomputable def heat3 (s ρ : ℝ) : ℝ := (4 * π * s) ^ (-(3 / 2 : ℝ)) * exp (-(ρ ^ 2) / (4 * s))

/-- Subordination: `∫₀^∞ H(s, ρ) ds = 1/(4πρ)` for `ρ > 0`. -/
theorem integral_heat3 {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ s in Ioi (0 : ℝ), heat3 s ρ = 1 / (4 * π * ρ) := by
  have h1 := MeasureTheory.integral_comp_rpow_Ioi (fun s => heat3 s ρ) (p := -1) (by norm_num)
  rw [← h1]
  have h2 : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • heat3 (x ^ (-1 : ℝ)) ρ =
      (4 * π) ^ (-(3 / 2 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * exp (-(ρ ^ 2 / 4) * x ^ (1 : ℝ))) := by
    intro x hx
    have hx : 0 < x := hx
    unfold heat3
    rw [smul_eq_mul, Real.rpow_neg_one, abs_neg, abs_one, one_mul, Real.rpow_one,
      Real.mul_rpow (by positivity) (inv_pos.mpr hx).le, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, neg_neg]
    have e2 : -(ρ ^ 2) / (4 * x⁻¹) = -(ρ ^ 2 / 4) * x := by field_simp
    rw [e2]
    have e3 : x ^ ((-1 : ℝ) - 1) * x ^ (3 / 2 : ℝ) = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [← e3]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by positivity)]
  norm_num
  rw [Gamma_one_half_eq]
  have a1 : (ρ ^ 2 / 4) ^ (-(1 / 2 : ℝ)) = 2 / ρ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, show ρ ^ 2 / 4 = (ρ / 2) ^ 2 by ring,
      sqrt_sq (by positivity)]
    field_simp
  have hs : 0 < √π := sqrt_pos.mpr pi_pos
  have a2 : (4 * π) ^ (-(3 / 2 : ℝ)) = 1 / (8 * π * √π) := by
    rw [Real.rpow_neg (by positivity), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    field_simp
    ring
  rw [a1, a2]
  field_simp
  norm_num


open MathlibExt.Analysis.PDE.HeatKernel in
theorem heatKernel_R3_eq (t : ℝ) (x : R3) : heatKernel R3 t x = heat3 t ‖x‖ := by
  unfold heatKernel heat3
  rw [finrank_euclideanSpace, Fintype.card_fin]
  norm_num

open MathlibExt.Analysis.PDE.HeatKernel in
/-- **Heat subordination of the Newton kernel on `ℝ³`**: `∫₀^∞ Φ(t, x) dt = 1/(4π|x|)`. -/
theorem integral_heatKernel_R3 {x : R3} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), heatKernel R3 t x = 1 / (4 * π * ‖x‖) := by
  simp_rw [heatKernel_R3_eq]
  exact integral_heat3 (norm_pos_iff.mpr hx)

end NewtonKernel

end MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
