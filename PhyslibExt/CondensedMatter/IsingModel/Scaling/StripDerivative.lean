/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WideStrip

/-!
# The Derivative Law Passes Through the Strip Continuation (rung M4c, part a)

Rung M4c(a) of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`sec:odd` step (ii) and `lem:wide`).

For a strongly continuous family of contractions `U : ℝ → E →L[ℂ] E`, call `(v, w)` a
**derivative pair** (`DerivPair U v w`) when `y ↦ U(y) v` has derivative `U(s) w` at every `s`.

* `DerivPair.of_tendsto`: the pairs form a **closed** set (the generator graph is closed). The
  proof writes `U(y) v - U(0) v = ∫₀^y U(s) w ds` and passes to the limit.
* `DerivPair.tshift`, `DerivPair.iterate_tshift`: Taylor shifts of derivative-pair data under a
  Taylor bound are derivative pairs (limits of finite sums).
* `StripData.derivPair_stripExt`: **the derivative law passes through `lem:wide`**: if the real
  derivative data `D x k`, `D' x k` are derivative pairs, so are the continuations
  `stripExt ρ D z`, `stripExt ρ D' z` at every point of the strip.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.WideStrip

open Complex Finset ComplexConjugate Filter Topology MeasureTheory
open scoped Nat NNReal
open StatMech.Ising.Scaling.TwoMirrors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `(v, w)` is a **derivative pair** of `U`: `y ↦ U(y) v` has derivative `U(s) w` at every `s`. -/
def DerivPair (U : ℝ → E →L[ℂ] E) (v w : E) : Prop :=
  ∀ s : ℝ, HasDerivAt (fun y => U y v) (U s w) s

variable {U : ℝ → E →L[ℂ] E}

namespace DerivPair

omit [CompleteSpace E] in
theorem zero : DerivPair U (0 : E) 0 := fun s => by simpa using hasDerivAt_const s (0 : E)

omit [CompleteSpace E] in
theorem add {v w v' w' : E} (h : DerivPair U v w) (h' : DerivPair U v' w') :
    DerivPair U (v + v') (w + w') := fun s => by
  have := (h s).add (h' s)
  simp only [map_add]
  exact this

omit [CompleteSpace E] in
theorem smul {v w : E} (h : DerivPair U v w) (c : ℂ) : DerivPair U (c • v) (c • w) := fun s => by
  have := (h s).const_smul c
  simp only [map_smul]
  exact this

omit [CompleteSpace E] in
theorem sum {ι : Type*} (F : Finset ι) {v w : ι → E} (h : ∀ i ∈ F, DerivPair U (v i) (w i)) :
    DerivPair U (∑ i ∈ F, v i) (∑ i ∈ F, w i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (zero (U := U))
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The derivative pairs form a closed set**: the generator graph of a strongly continuous
family of contractions is closed. -/
theorem of_tendsto (hU : ∀ w, Continuous fun y => U y w) (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖)
    {ι : Type*} {l : Filter ι} [l.NeBot] {v w : ι → E} {v₀ w₀ : E}
    (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀)) (h : ∀ i, DerivPair U (v i) (w i)) :
    DerivPair U v₀ w₀ := by
  have key : ∀ i y, U y (v i) - U 0 (v i) = ∫ s in (0 : ℝ)..y, U s (w i) := fun i y =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h i s)
      ((hU (w i)).intervalIntegrable 0 y)).symm
  have key0 : ∀ y, U y v₀ - U 0 v₀ = ∫ s in (0 : ℝ)..y, U s w₀ := by
    intro y
    have h1 : Tendsto (fun i => U y (v i) - U 0 (v i)) l (𝓝 (U y v₀ - U 0 v₀)) :=
      (((U y).continuous.tendsto _).comp hv).sub (((U 0).continuous.tendsto _).comp hv)
    have h2 : Tendsto (fun i => ∫ s in (0 : ℝ)..y, U s (w i)) l
        (𝓝 (∫ s in (0 : ℝ)..y, U s w₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun i => ‖w i - w₀‖ * |y - 0|) l (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw).mul_const |y - 0|
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
      rw [← intervalIntegral.integral_sub ((hU _).intervalIntegrable 0 y)
        ((hU _).intervalIntegrable 0 y)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
      rw [← map_sub]
      exact hcontr s _
    exact tendsto_nhds_unique (h1.congr fun i => key i y) h2
  intro s
  have hint : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, U t w₀) (U s w₀) s :=
    intervalIntegral.integral_hasDerivAt_right ((hU w₀).intervalIntegrable _ _)
      ((hU w₀).stronglyMeasurableAtFilter _ _) (hU w₀).continuousAt
  have e : (fun y => U y v₀) = fun y => U 0 v₀ + ∫ t in (0 : ℝ)..y, U t w₀ :=
    funext fun y => by rw [← key0]; abel
  rw [e]
  have := (hasDerivAt_const s (U 0 v₀)).add hint
  rw [zero_add] at this
  exact this

/-- **Taylor shifts preserve derivative pairs.** -/
theorem tshift (hU : ∀ w, Continuous fun y => U y w) (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖)
    {C C' ρ : ℝ} (hρ : 0 < ρ) {a a' : ℕ → E} (ha : TaylorBound C ρ a) (ha' : TaylorBound C' ρ a')
    {s : ℂ} (hs : ‖s‖ < ρ) (h : ∀ k, DerivPair U (a k) (a' k)) (j : ℕ) :
    DerivPair U (TwoMirrors.tshift s a j) (TwoMirrors.tshift s a' j) := by
  have hs1 := (summable_tshift hρ ha hs j).of_norm.hasSum
  have hs2 := (summable_tshift hρ ha' hs j).of_norm.hasSum
  exact of_tendsto hU hcontr hs1 hs2 fun F =>
    sum F fun k _ => (h (j + k)).smul _

/-- **Iterated Taylor shifts along the imaginary axis preserve derivative pairs.** -/
theorem iterate_tshift (hU : ∀ w, Continuous fun y => U y w) (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖)
    {C C' ρ : ℝ} (hρ : 0 < ρ) {a a' : ℕ → E} (ha : Good C ρ a) (ha' : Good C' ρ a') {t : ℝ}
    (ht : |t| < ρ) (h : ∀ k, DerivPair U (a k) (a' k)) (n : ℕ) :
    ∀ k, DerivPair U ((TwoMirrors.tshift (I * (t : ℂ)))^[n] a k)
      ((TwoMirrors.tshift (I * (t : ℂ)))^[n] a' k) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact tshift hU hcontr hρ (good_iterate hρ ha ht n).1 (good_iterate hρ ha' ht n).1
      (by rw [norm_I_mul_ofReal]; exact ht) ih k

end DerivPair

variable {C C' ρ r : ℝ} {D D' : ℝ → ℕ → E}

/-- **The derivative law passes through the strip continuation** (`lem:wide`): derivative pairs
of real derivative data give derivative pairs of the continuations at every point of the strip. -/
theorem StripData.derivPair_stripExt (hU : ∀ w, Continuous fun y => U y w)
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖) (hD : StripData C ρ r D) (hD' : StripData C' ρ r D')
    (h : ∀ x, |x| < r → ∀ k, DerivPair U (D x k) (D' x k)) {z : ℂ} (hz : |z.re| < r) :
    DerivPair U (stripExt ρ D z) (stripExt ρ D' z) := by
  have ht := abs_div_stripN_lt hD.pos (le_refl |z.im|)
  exact DerivPair.iterate_tshift hU hcontr hD.pos (hD.good _ hz) (hD'.good _ hz)
    (by linarith [hD.pos]) (h _ hz) _ 0

/-- The derivative-law form used by `eq_one_of_tests`: at every `y`,
`d/dy U(y) V(z) = U(y) V'(z)` for the continuations `V = stripExt ρ D`, `V' = stripExt ρ D'`. -/
theorem StripData.hasDerivAt_stripExt (hU : ∀ w, Continuous fun y => U y w)
    (hcontr : ∀ y w, ‖U y w‖ ≤ ‖w‖) (hD : StripData C ρ r D) (hD' : StripData C' ρ r D')
    (h : ∀ x, |x| < r → ∀ k, DerivPair U (D x k) (D' x k)) {z : ℂ} (hz : |z.re| < r) (y : ℝ) :
    HasDerivAt (fun y => U y (stripExt ρ D z)) (U y (stripExt ρ D' z)) y :=
  hD.derivPair_stripExt hU hcontr hD' h hz y

end StatMech.Ising.Scaling.WideStrip
