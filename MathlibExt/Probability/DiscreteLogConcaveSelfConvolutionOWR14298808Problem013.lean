/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refutation of log-concavity preservation under self-convolution on `ℤᵈ`

Proves `selfConvolutionPreservesLogConcavity_refuted` using the Fradelizi–Gavalakis–Rapaport
Reeve tetrahedron counterexample in `ℤ³`: the uniform probability mass function `p` on
`S = {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 2)}` is the restriction to `ℤ³` of the log-concave
function `(1 / 4) · 1_K` on the convex polytope
`K = {x ∈ ℝ³ | 0 ≤ x₀, x₁, x₂; x₂ ≤ 2 x₀; x₂ ≤ 2 x₁; 2(x₀ + x₁) ≤ 2 + x₂}`,
whereas its self-convolution satisfies `(p * p)(1, 1, 0) > 0`, `(p * p)(1, 1, 2) > 0`, and
`(p * p)(1, 1, 1) = 0`, contradicting midpoint log-concavity at `(1, 1, 1)`.
-/

@[expose] public section

namespace MathlibExt.Probability.DiscreteLogConcaveSelfConvolutionOWR14298808Problem013Wanted

/-- `f : ℝᵈ → ℝ` is log-concave: `f ≥ 0` and `f((1 - t) x + t y) ≥ f(x)^{1 - t} f(y)^t` for
`t ∈ [0, 1]`. -/
def IsLogConcaveFunction {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

/-- `p` is a probability mass function on `ℤᵈ`: nonnegative, summable, total mass `1`. -/
def IsProbabilityMassFunction {d : ℕ} (p : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ Summable p ∧ ∑' z, p z = 1

/-- `p` is the restriction to `ℤᵈ` of a log-concave function on `ℝᵈ` (the report's definition of a
log-concave probability mass function on `ℤᵈ`). -/
def IsLogConcaveRestriction {d : ℕ} (p : (Fin d → ℤ) → ℝ) : Prop :=
  ∃ f : (Fin d → ℝ) → ℝ, IsLogConcaveFunction f ∧ ∀ z, p z = f fun i => (z i : ℝ)

/-- The self-convolution `(p * p)(z) = ∑_x p(x) p(z - x)`. -/
noncomputable def selfConvolution {d : ℕ} (p : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  fun z => ∑' x, p x * p (z - x)

/-- The open question of Fradelizi's abstract (Oberwolfach Report 58/2024, p. 3360), positive
answer: for every `d`, the self-convolution of a probability mass function on `ℤᵈ` that is the
restriction of a log-concave function on `ℝᵈ` is again such a restriction. -/
def selfConvolutionPreservesLogConcavity : Prop :=
  ∀ (d : ℕ) (p : (Fin d → ℤ) → ℝ), IsProbabilityMassFunction p → IsLogConcaveRestriction p →
    IsLogConcaveRestriction (selfConvolution p)

private def v0 : Fin 3 → ℤ := ![0, 0, 0]
private def v1 : Fin 3 → ℤ := ![1, 0, 0]
private def v2 : Fin 3 → ℤ := ![0, 1, 0]
private def v3 : Fin 3 → ℤ := ![1, 1, 2]

private def reeveSet : Finset (Fin 3 → ℤ) := {v0, v1, v2, v3}

private noncomputable def reevePMF (z : Fin 3 → ℤ) : ℝ :=
  if z ∈ reeveSet then (1 / 4 : ℝ) else 0

private def reeveHull : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 2 * x 0 ∧ x 2 ≤ 2 * x 1 ∧
    2 * (x 0 + x 1) ≤ 2 + x 2}

open Classical in
private noncomputable def reeveExt (x : Fin 3 → ℝ) : ℝ :=
  if x ∈ reeveHull then (1 / 4 : ℝ) else 0

private theorem mem_reeveHull_int (z : Fin 3 → ℤ) :
    (fun i => (z i : ℝ)) ∈ reeveHull ↔ z ∈ reeveSet := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    dsimp only at h0 h1 h2 h3 h4 h5
    have hz0 : 0 ≤ z 0 := by exact_mod_cast h0
    have hz1 : 0 ≤ z 1 := by exact_mod_cast h1
    have hz2 : 0 ≤ z 2 := by exact_mod_cast h2
    have hz3 : z 2 ≤ 2 * z 0 := by exact_mod_cast h3
    have hz4 : z 2 ≤ 2 * z 1 := by exact_mod_cast h4
    have hz5 : 2 * (z 0 + z 1) ≤ 2 + z 2 := by exact_mod_cast h5
    have hcases : (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) ∨ (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 0) ∨
        (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 0) ∨ (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 2) := by omega
    simp only [reeveSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; ext i; fin_cases i <;> simp [v0, a, b, c]
    · right; left; ext i; fin_cases i <;> simp [v1, a, b, c]
    · right; right; left; ext i; fin_cases i <;> simp [v2, a, b, c]
    · right; right; right; ext i; fin_cases i <;> simp [v3, a, b, c]
  · intro hz
    simp only [reeveSet, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      norm_num [reeveHull, v0, v1, v2, v3]

private theorem reevePMF_isPMF : IsProbabilityMassFunction reevePMF := by
  have hnonneg : ∀ z, 0 ≤ reevePMF z := fun z => by
    unfold reevePMF; split_ifs <;> norm_num
  have hzero : ∀ z ∉ reeveSet, reevePMF z = 0 := fun z hz => by
    simp [reevePMF, hz]
  refine ⟨hnonneg, summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hcard : reeveSet.card = 4 := by
    have h01 : v0 ≠ v1 := by intro h; have := congrFun h 0; simp [v0, v1] at this
    have h02 : v0 ≠ v2 := by intro h; have := congrFun h 1; simp [v0, v2] at this
    have h03 : v0 ≠ v3 := by intro h; have := congrFun h 2; simp [v0, v3] at this
    have h12 : v1 ≠ v2 := by intro h; have := congrFun h 0; simp [v1, v2] at this
    have h13 : v1 ≠ v3 := by intro h; have := congrFun h 2; simp [v1, v3] at this
    have h23 : v2 ≠ v3 := by intro h; have := congrFun h 2; simp [v2, v3] at this
    simp [reeveSet, h01, h02, h03, h12, h13, h23]
  have hsum : ∑ z ∈ reeveSet, reevePMF z = ∑ _z ∈ reeveSet, (1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun z hz => by simp [reevePMF, hz]
  rw [hsum, Finset.sum_const, hcard]
  norm_num

private theorem reeveExt_isLogConcave : IsLogConcaveFunction reeveExt := by
  classical
  have hnonneg : ∀ x, 0 ≤ reeveExt x := fun x => by
    unfold reeveExt; split_ifs <;> norm_num
  refine ⟨hnonneg, fun x y t ht0 ht1 => ?_⟩
  by_cases ht0' : t = 0
  · subst ht0'; simp
  by_cases ht1' : t = 1
  · subst ht1'; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht1']
  by_cases hx : x ∈ reeveHull
  · by_cases hy : y ∈ reeveHull
    · have ⟨x0, x1, x2, x3, x4, x5⟩ := hx
      have ⟨y0, y1, y2, y3, y4, y5⟩ := hy
      have hxy : (1 - t) • x + t • y ∈ reeveHull := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
      simp only [reeveExt, hx, hy, hxy, ↓reduceIte]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4)]
      norm_num
    · simp only [reeveExt, hy, ↓reduceIte]
      rw [Real.zero_rpow (ne_of_gt ht_pos), mul_zero]
      exact hnonneg _
  · simp only [reeveExt, hx, ↓reduceIte]
    rw [Real.zero_rpow (ne_of_gt h1t_pos), zero_mul]
    exact hnonneg _

private theorem reevePMF_isLogConcaveRestriction : IsLogConcaveRestriction reevePMF := by
  classical
  refine ⟨reeveExt, reeveExt_isLogConcave, fun z => ?_⟩
  simp only [reevePMF, reeveExt, mem_reeveHull_int]

private theorem selfConvolution_110_pos : 0 < selfConvolution reevePMF ![1, 1, 0] := by
  have hzero : ∀ x ∉ reeveSet, reevePMF x * reevePMF (![1, 1, 0] - x) = 0 := fun x hx => by
    simp [reevePMF, hx]
  rw [selfConvolution, tsum_eq_sum hzero]
  have hv1 : v1 ∈ reeveSet := by simp [reeveSet]
  have hsub : (![1, 1, 0] : Fin 3 → ℤ) - v1 = v2 := by
    ext i; fin_cases i <;> simp [v1, v2]
  have hterm : 0 < reevePMF v1 * reevePMF (![1, 1, 0] - v1) := by
    rw [hsub]
    have hv2 : v2 ∈ reeveSet := by simp [reeveSet]
    simp only [reevePMF, hv1, hv2, ↓reduceIte]
    norm_num
  have hle : reevePMF v1 * reevePMF (![1, 1, 0] - v1) ≤
      ∑ x ∈ reeveSet, reevePMF x * reevePMF (![1, 1, 0] - x) :=
    Finset.single_le_sum (fun x _ => mul_nonneg (reevePMF_isPMF.1 x) (reevePMF_isPMF.1 _)) hv1
  linarith

private theorem selfConvolution_112_pos : 0 < selfConvolution reevePMF ![1, 1, 2] := by
  have hzero : ∀ x ∉ reeveSet, reevePMF x * reevePMF (![1, 1, 2] - x) = 0 := fun x hx => by
    simp [reevePMF, hx]
  rw [selfConvolution, tsum_eq_sum hzero]
  have hv0 : v0 ∈ reeveSet := by simp [reeveSet]
  have hsub : (![1, 1, 2] : Fin 3 → ℤ) - v0 = v3 := by
    ext i; fin_cases i <;> simp [v0, v3]
  have hterm : 0 < reevePMF v0 * reevePMF (![1, 1, 2] - v0) := by
    rw [hsub]
    have hv3 : v3 ∈ reeveSet := by simp [reeveSet]
    simp only [reevePMF, hv0, hv3, ↓reduceIte]
    norm_num
  have hle : reevePMF v0 * reevePMF (![1, 1, 2] - v0) ≤
      ∑ x ∈ reeveSet, reevePMF x * reevePMF (![1, 1, 2] - x) :=
    Finset.single_le_sum (fun x _ => mul_nonneg (reevePMF_isPMF.1 x) (reevePMF_isPMF.1 _)) hv0
  linarith

private theorem selfConvolution_111_zero : selfConvolution reevePMF ![1, 1, 1] = 0 := by
  unfold selfConvolution
  have hall : ∀ x : Fin 3 → ℤ, reevePMF x * reevePMF (![1, 1, 1] - x) = 0 := by
    intro x
    by_cases hx : x ∈ reeveSet
    · have hnot : (![1, 1, 1] : Fin 3 → ℤ) - x ∉ reeveSet := by
        intro hmem
        have heven : ∀ w ∈ reeveSet, Even (w 2) := by
          intro w hw
          simp only [reeveSet, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> simp [v0, v1, v2, v3]
        obtain ⟨a, ha⟩ := heven x hx
        obtain ⟨b, hb⟩ := heven (![1, 1, 1] - x) hmem
        simp only [Pi.sub_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hb
        omega
      simp only [reevePMF, hnot, ↓reduceIte, mul_zero]
    · simp only [reevePMF, hx, ↓reduceIte, zero_mul]
  simp only [hall, tsum_zero]

/--
Resolved false: Fradelizi, Gavalakis and Rapaport answer the question in their paper with a
counterexample in dimension `3` (Remark 12): the support of a log-concave probability mass function
on `ℤᵈ` is `ℤᵈ`-convex (the lattice points of its convex hull), the Reeve tetrahedron `S = {(0,0,0),
(1,0,0), (0,1,0), (1,1,2)}` is `ℤ³`-convex, and `S + S` misses `(1,1,1)`, the midpoint of `(1,1,0)`
and `(1,1,2)`, so it is not `ℤ³`-convex; the uniform distribution on `S` is log-concave and its
self-convolution, supported on `S + S`, is not. The same remark records that convolution preserves
log-concavity in dimension `1` and that `S + S` is `ℤ²`-convex for every `ℤ²`-convex `S`, so
dimension `2` is not settled by this argument. Source: M. Fradelizi (with L. Gavalakis and M.
Rapaport), On the monotonicity of discrete entropy for log-concave random vectors in Z^d, in Convex
Geometry and its Applications, Oberwolfach Reports 21 (2024), no. 58, p. 3360, DOI
10.4171/OWR/2024/58; resolution: M. Fradelizi, L. Gavalakis and M. Rapaport, On the monotonicity of
discrete entropy for log-concave random vectors on Z^d, Discrete Comput. Geom. (2026), DOI
10.1007/s00454-025-00813-7, arXiv:2401.15462, Remark 12, with Definitions 10-11 (A ⊂ Z^d is
Z^d-convex iff its indicator is log-concave extensible; the support of a log-concave function on Z^d
is Z^d-convex): the Reeve tetrahedron S = {(0,0,0),(1,0,0),(0,1,0),(1,1,2)} is Z^3-convex, but S + S
does not contain (1,1,1) and is thus not Z^3-convex; arXiv v4 comments: 'A counterexample was added
to Remark 12 answering a question from the previous version',
https://doi.org/10.1007/s00454-025-00813-7.
-/
public theorem selfConvolutionPreservesLogConcavity_refuted :
    ¬ selfConvolutionPreservesLogConcavity := by
  intro hclaim
  obtain ⟨g, hg, hgres⟩ :=
    hclaim 3 reevePMF reevePMF_isPMF reevePMF_isLogConcaveRestriction
  let x : Fin 3 → ℝ := fun i => ((![1, 1, 0] : Fin 3 → ℤ) i : ℝ)
  let y : Fin 3 → ℝ := fun i => ((![1, 1, 2] : Fin 3 → ℤ) i : ℝ)
  let m : Fin 3 → ℝ := fun i => ((![1, 1, 1] : Fin 3 → ℤ) i : ℝ)
  have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = m := by
    ext i
    fin_cases i <;> norm_num [x, y, m]
  have hineq := hg.2 x y (1 / 2) (by norm_num) (by norm_num)
  rw [hmid] at hineq
  have hx_pos : 0 < g x := by
    simpa [x, hgres ![1, 1, 0]] using selfConvolution_110_pos
  have hy_pos : 0 < g y := by
    simpa [y, hgres ![1, 1, 2]] using selfConvolution_112_pos
  have hm_zero : g m = 0 := by
    simpa [m, hgres ![1, 1, 1]] using selfConvolution_111_zero
  have hprod_pos : 0 < g x ^ (1 - (1 / 2 : ℝ)) * g y ^ (1 / 2 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hy_pos _)
  linarith

end MathlibExt.Probability.DiscreteLogConcaveSelfConvolutionOWR14298808Problem013Wanted
