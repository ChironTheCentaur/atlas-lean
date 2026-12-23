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

end MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
