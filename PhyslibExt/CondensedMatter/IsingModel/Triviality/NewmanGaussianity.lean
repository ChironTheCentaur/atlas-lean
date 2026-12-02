/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.BubbleTriviality
public import PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangAsano
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Newman (1975) Lee–Yang Gaussianity & Subcritical Torus Ising Central Limit Theorem

Using the Lee–Yang circle theorem (`LeeYang.finiteGraph_hasLeeYangCircle`), this module proves
**Newman's (1975) quantitative Gaussianity theorem** unconditionally on **any** finite
ferromagnetic Ising graph `(V, G, β)` (`β ≥ 0`), and combines it with the Aizenman–ADC tree-graph
4th-cumulant bound (`BubbleTriviality`) to establish the full subcritical Central Limit Theorem
on `d`-dimensional dyadic Ising tori for all `d ≥ 2`:

1. **Exact Lee–Yang product formula (`Section B`):**
   for every finite ferromagnetic graph `(V, G, β)` (`β ≥ 0`) and every `t : ℝ`,
   `(totalSpinCharFun G β t)² = ∏_{ζ ∈ roots(P_{G,β})} (1 - (2 / (1 - Re ζ)) · sin² t)`,
   where `totalSpinCharFun G β t = ⟨cos (t ∑_x σ_x)⟩_{G, β, 0}` and every Lee–Yang root weight
   `b(ζ) = 2 / (1 - Re ζ)` is strictly positive.
2. **Exact root-moment identities (`Section C`):**
   * `leeYangRootWeight_sum_eq_secondMoment`: `∑_ζ b(ζ) = ⟨M²⟩`.
   * `leeYangRootWeight_sq_sum_eq_fourthCumulant`: `6 ∑_ζ b(ζ)² - 4 ⟨M²⟩ = 3 ⟨M²⟩² - ⟨M⁴⟩`.
3. **Newman (1975) quantitative Gaussian characteristic-function bounds (`Section D`):**
   with `m2 = ⟨M²⟩ > 0`, `m4 = ⟨M⁴⟩`, and `η = (3 m2² - m4) / (6 m2²) + 2 / (3 m2)`, for every
   `t : ℝ` with `t² √η ≤ 1 / 2`:
   `exp (-t² / 2 - η t⁴ / 2) ≤ ⟨cos (t M / √m2)⟩ ≤ exp (-t² / 2 + t⁴ / (6 m2))`.
4. **Scaling-limit Gaussianity & unconditional subcritical torus Ising CLT (`Section E`):**
   * `newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero`: whenever `m2_k → ∞` and
     `(3 m2_k² - m4_k) / m2_k² → 0`, `⟨cos (t M_k / √m2_k)⟩ → exp (-t² / 2)` for every `t : ℝ`.
   * `isingTorus_subcritical_gaussian_clt`: **unconditional** full characteristic-function
     convergence to `N(0, 1)` for the total spin on `IsingDyadicTorus d k` at every `d ≥ 2` and
     every subcritical `0 ≤ β < Ising.betaC d`.

## References

- C. M. Newman, *Inequalities for Ising models and field theories which obey the Lee–Yang
  theorem*, Comm. Math. Phys. 41 (1975), 1–9.
- T. D. Lee and C. N. Yang, *Statistical theory of equations of state and phase transitions. II.
  Lattice gas and Ising model*, Phys. Rev. 87 (1952), 410–419.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48.
-/

@[expose] public section

open Filter Finset Polynomial Set SimpleGraph Topology
open scoped BigOperators ComplexConjugate

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.LeeYang StatMech.Sharpness

/-! ## A. Elementary Trigonometric Taylor Bounds & Limits at Zero -/

section ElemTrig

private lemma one_sub_sq_div_two_le_cos_all (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u - Real.sin u) u := by
      intro u _
      have h1 := (Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))
      convert h1 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [(hderiv u (interior_subset hu)).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      linarith [Real.sin_le hu0]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    dsimp [g] at h0
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg, neg_sq] at h
    exact h

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.cos u - (1 - u ^ 2 / 2)) u := by
    intro u _
    have h1 := (Real.hasDerivAt_sin u).sub
      ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
    have heq : (Real.sin - (id - fun v : ℝ => v ^ 3 / 6)) = g := by
      funext v; simp [g]
    rw [heq] at h1
    convert h1 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous g).continuousOn
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hderiv u (interior_subset hu)).deriv]
    linarith [one_sub_sq_div_two_le_cos_all u]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [g] at h0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

private lemma cos_le_taylor4 (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    let g : ℝ → ℝ := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.sin u - (u - u ^ 3 / 6)) u := by
      intro u _
      have h1 := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
      convert h1 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [(hderiv u (interior_subset hu)).deriv]
      linarith [sub_cube_div_six_le_sin (interior_subset hu)]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    dsimp [g] at h0
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, sub_self] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h2, h4] at h
    exact h

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) u := by
    intro u _
    have h1 := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
    have heq : ((((id - fun v : ℝ => v ^ 3 / 6) + fun v : ℝ => v ^ 5 / 120) - Real.sin)) = g := by
      funext v; simp [g]
    rw [heq] at h1
    convert h1 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous g).continuousOn
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hderiv u (interior_subset hu)).deriv]
    linarith [cos_le_taylor4 u]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [g] at h0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, add_zero, sub_self] at h0
  linarith

private lemma taylor6_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
    intro y hy
    let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt g ((u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) u := by
      intro u _
      have h1 := (Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
      convert h1 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [(hderiv u (interior_subset hu)).deriv]
      linarith [sin_le_taylor5 (interior_subset hu)]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    dsimp [g] at h0
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero, add_zero, sub_self] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    rw [h2, h4, h6] at h
    exact h

private lemma cos_two_mul_eq_one_sub_two_sin_sq (u : ℝ) :
    Real.cos (2 * u) = 1 - 2 * (Real.sin u) ^ 2 := by
  linarith [Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]

/-- Global elementary lower bound `u² - u⁴ / 3 ≤ sin² u` for all `u : ℝ`. -/
lemma sq_sub_pow4_div_three_le_sin_sq (u : ℝ) : u ^ 2 - u ^ 4 / 3 ≤ (Real.sin u) ^ 2 := by
  have hcos := cos_le_taylor4 (2 * u)
  have h2u := cos_two_mul_eq_one_sub_two_sin_sq u
  linarith

/-- Global elementary upper bound `sin² u ≤ u²` for all `u : ℝ`. -/
lemma sin_sq_le_sq (u : ℝ) : (Real.sin u) ^ 2 ≤ u ^ 2 := by
  have h : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs] using hsq

/-- For `0 ≤ x ≤ 1 / 2`, `exp (-x - x²) ≤ 1 - x`. -/
lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hexp : 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 ≤ Real.exp (x + x ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
    norm_num at h
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hrem : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) - 1 =
        x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by ring
    have hpos : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    have hnn : 0 ≤ x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by positivity
    linarith
  have hprod : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hinv : Real.exp (-x - x ^ 2) * Real.exp (x + x ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos_e : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
  nlinarith

private lemma tendsto_one_sub_cos_div_sq (a : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (a ^ 2 / 2)) := by
  have hlow : Tendsto (fun t : ℝ => a ^ 2 / 2 - a ^ 4 * t ^ 2 / 24)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (a ^ 2 / 2)) := by
    have hc : Continuous (fun t : ℝ => a ^ 2 / 2 - a ^ 4 * t ^ 2 / 24) := by fun_prop
    have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hc := cos_le_taylor4 (t * a)
    rw [le_div_iff₀ ht2]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hc := one_sub_sq_div_two_le_cos_all (t * a)
    rw [div_le_iff₀ ht2]
    nlinarith

private lemma tendsto_cos_taylor4_div_pow4 (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.cos (t * a) - 1 + (t * a) ^ 2 / 2) / t ^ 4)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (a ^ 4 / 24)) := by
  have hlow : Tendsto (fun t : ℝ => a ^ 4 / 24 - a ^ 6 * t ^ 2 / 720)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (a ^ 4 / 24)) := by
    have hc : Continuous (fun t : ℝ => a ^ 4 / 24 - a ^ 6 * t ^ 2 / 720) := by fun_prop
    have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have ht4 : 0 < t ^ 4 := by positivity
    have hc := taylor6_le_cos (t * a)
    rw [le_div_iff₀ ht4]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have ht4 : 0 < t ^ 4 := by positivity
    have hc := cos_le_taylor4 (t * a)
    rw [div_le_iff₀ ht4]
    nlinarith

private lemma tendsto_sin_sq_div_sq :
    Tendsto (fun t : ℝ => (Real.sin t) ^ 2 / t ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
  have h := (tendsto_one_sub_cos_div_sq 2).div_const 2
  have hval : (2 : ℝ) ^ 2 / 2 / 2 = 1 := by norm_num
  rw [hval] at h
  refine h.congr fun t => ?_
  have hcos : Real.cos (t * 2) = 1 - 2 * (Real.sin t) ^ 2 := by
    rw [mul_comm]; exact cos_two_mul_eq_one_sub_two_sin_sq t
  rw [hcos]; ring

private lemma tendsto_sq_sub_sin_sq_div_pow4 :
    Tendsto (fun t : ℝ => (t ^ 2 - (Real.sin t) ^ 2) / t ^ 4)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (1 / 3)) := by
  have h := (tendsto_cos_taylor4_div_pow4 2).div_const 2
  have hval : (2 : ℝ) ^ 4 / 24 / 2 = 1 / 3 := by norm_num
  rw [hval] at h
  refine h.congr fun t => ?_
  have hcos : Real.cos (t * 2) = 1 - 2 * (Real.sin t) ^ 2 := by
    rw [mul_comm]; exact cos_two_mul_eq_one_sub_two_sin_sq t
  rw [hcos]; ring

private lemma tendsto_sin_sq_nhdsWithin_zero :
    Tendsto (fun t : ℝ => (Real.sin t) ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => (Real.sin t) ^ 2) := by fun_prop
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    refine pow_ne_zero 2 ?_
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hpos : 0 < Real.sin (-t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])
      rw [Real.sin_neg] at hpos
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [ht.2])).ne'

private lemma tendsto_multiset_prod_linear_one (S : Multiset ℝ) :
    Tendsto (fun u : ℝ => (1 - (S.map fun b => 1 - b * u).prod) / u)
      (nhdsWithin 0 ({0}ᶜ)) (nhds S.sum) := by
  induction S using Multiset.induction_on with
  | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, zero_div, Multiset.sum_zero]
      exact tendsto_const_nhds
  | @cons b S ih =>
      have hP0 : Tendsto (fun u : ℝ => (S.map fun a => 1 - a * u).prod)
          (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
        have hc : Continuous (fun u : ℝ => (S.map fun a => 1 - a * u).prod) := by
          clear ih
          induction S using Multiset.induction_on with
          | empty => simpa using continuous_const
          | @cons a T ihT =>
              simp only [Multiset.map_cons, Multiset.prod_cons]
              exact (continuous_const.sub (continuous_const.mul continuous_id)).mul ihT
        have h0 : (S.map fun a => 1 - a * (0 : ℝ)).prod = 1 := by
          clear ih hc
          induction S using Multiset.induction_on with
          | empty => simp
          | @cons a T _ => simp
        have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto
        rw [h0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hcomb := (hP0.const_mul b).add ih
      simp only [mul_one, Multiset.sum_cons] at hcomb ⊢
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : u ≠ 0 := hu
      simp only [Multiset.map_cons, Multiset.prod_cons]
      set P := (S.map fun a => 1 - a * u).prod
      field_simp [hu0]
      ring

private lemma tendsto_multiset_prod_linear_two (S : Multiset ℝ) :
    Tendsto (fun u : ℝ => ((S.map fun b => 1 - b * u).prod - 1 + S.sum * u) / u ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((S.sum ^ 2 - (S.map fun b => b ^ 2).sum) / 2)) := by
  induction S using Multiset.induction_on with
  | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, Multiset.sum_zero,
        zero_mul, add_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0)]
      exact tendsto_const_nhds
  | @cons b S ih =>
      have h1 := tendsto_multiset_prod_linear_one S
      have hcomb := ih.add (h1.const_mul b)
      have hval : (S.sum ^ 2 - (S.map fun a => a ^ 2).sum) / 2 + b * S.sum =
          ((b ::ₘ S).sum ^ 2 - ((b ::ₘ S).map fun a => a ^ 2).sum) / 2 := by
        simp only [Multiset.sum_cons, Multiset.map_cons]
        ring
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : u ≠ 0 := hu
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      set P := (S.map fun a => 1 - a * u).prod
      field_simp [hu0]
      ring

end ElemTrig

/-! ## B. Exact Lee–Yang Product Formula for the Total-Spin Characteristic Function -/

section LeeYangProduct

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total-spin characteristic function `φ(t) = ⟨cos (t ∑_x σ_x)⟩_{G, β, 0}` on a finite graph `G`.
-/
noncomputable def totalSpinCharFun (β t : ℝ) : ℝ :=
  isingExpectation G β 0 (fun s => Real.cos (t * ∑ x : V, spin s x))

/-- Positive Lee–Yang root weight `b(ζ) = 2 / (1 - Re ζ)` for a unit-circle zero `ζ ≠ 1`. -/
noncomputable def leeYangRootWeight (ζ : ℂ) : ℝ :=
  2 / (1 - ζ.re)

/-- Complex algebraic identity for a single unit-circle root `ζ` (`‖ζ‖ = 1, ζ ≠ 1`):
`e^{i t} (e^{-2 i t} - ζ) / (1 - ζ) = cos t + (Im ζ / (1 - Re ζ)) sin t`. -/
lemma unitCircle_root_factor_eq {ζ : ℂ} (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1) (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * (Complex.exp (-2 * Complex.I * (t : ℂ)) - ζ) / (1 - ζ) =
      ((Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t : ℝ) : ℂ) := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    rw [hnorm, one_pow, Complex.normSq_apply] at h1
    linarith
  have hre_lt : ζ.re < 1 := by
    have hle : ζ.re ≤ 1 := by
      have := Complex.re_le_norm ζ
      linarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have him : ζ.im = 0 := by nlinarith
      apply hne
      exact Complex.ext heq him
  have h1re : 1 - ζ.re ≠ 0 := by linarith
  have h1z : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [div_eq_iff h1z]
  have hmul_exp : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-2 * Complex.I * (t : ℂ)) =
      Complex.exp (-(Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [mul_sub, hmul_exp]
  have hexp_pos : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (t : ℂ))) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp_pos, hexp_neg]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    field_simp [h1re]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
    field_simp [h1re]
    linear_combination (Real.sin t) * hsq

lemma leeYangRootWeight_pos {ζ : ℂ} (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    0 < leeYangRootWeight ζ := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    rw [hnorm, one_pow, Complex.normSq_apply] at h1
    linarith
  have hre_lt : ζ.re < 1 := by
    have hle : ζ.re ≤ 1 := by linarith [Complex.re_le_norm ζ]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have him : ζ.im = 0 := by nlinarith
      exact hne (Complex.ext heq him)
  unfold leeYangRootWeight
  exact div_pos (by norm_num) (by linarith)

lemma unitCircle_root_pair_product {ζ : ℂ} (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1) (t : ℝ) :
    (Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t) *
      (Real.cos (-t) + (ζ.im / (1 - ζ.re)) * Real.sin (-t)) =
    1 - leeYangRootWeight ζ * (Real.sin t) ^ 2 := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    rw [hnorm, one_pow, Complex.normSq_apply] at h1
    linarith
  have hre_lt : ζ.re < 1 := by
    have hle : ζ.re ≤ 1 := by linarith [Complex.re_le_norm ζ]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have him : ζ.im = 0 := by nlinarith
      exact hne (Complex.ext heq him)
  have h1re : 1 - ζ.re ≠ 0 := by linarith
  have htrig : (Real.cos t) ^ 2 = 1 - (Real.sin t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  rw [Real.cos_neg, Real.sin_neg]
  unfold leeYangRootWeight
  field_simp [h1re]
  linear_combination ((1 - ζ.re) ^ 2) * htrig - (Real.sin t) ^ 2 * hsq

omit [DecidableEq V] in
/-- Global spin-flip invariance of `isingWeight G β 0` and oddness of `∑ x, spin s x`. -/
private lemma sum_spin_leeYangFlip (s : ConfigSpace V) :
    ∑ x : V, spin (leeYangFlip s) x = -(∑ x : V, spin s x) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold spin leeYangFlip
  cases s x <;> norm_num

omit [DecidableEq V] in
private lemma isingWeight_zero_eq_zeroFieldInteractionWeight (β : ℝ) (s : ConfigSpace V) :
    isingWeight G β 0 s = zeroFieldInteractionWeight G β s := by
  unfold isingWeight hamiltonian zeroFieldInteractionWeight
  congr 1; ring

/-- Complex exponential representation of `totalSpinCharFun` via `leeYangComplexPolynomial`. -/
lemma totalSpinCharFun_ofReal_eq_eval_leeYang (β t : ℝ) :
    ((totalSpinCharFun G β t : ℝ) : ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (Fintype.card V : ℂ)) *
        (leeYangComplexPolynomial G β).eval (Complex.exp (-2 * Complex.I * (t : ℂ))) /
        (leeYangComplexPolynomial G β).eval 1 := by
  have hsin0 : ∑ s : ConfigSpace V,
      isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x) = 0 := by
    have hflip : ∑ s : ConfigSpace V,
        isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x) =
      -(∑ s : ConfigSpace V, isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x)) := by
      calc (∑ s : ConfigSpace V, isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x))
          = ∑ s : ConfigSpace V,
              isingProb G β 0 (leeYangFlipEquiv s) *
                Real.sin (t * ∑ x : V, spin (leeYangFlipEquiv s) x) :=
            (Equiv.sum_comp leeYangFlipEquiv _).symm
        _ = ∑ s : ConfigSpace V,
              -(isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [leeYangFlipEquiv_apply, sum_spin_leeYangFlip, mul_neg, Real.sin_neg]
            unfold isingProb
            rw [isingWeight_zero_eq_zeroFieldInteractionWeight,
              isingWeight_zero_eq_zeroFieldInteractionWeight,
              zeroFieldInteractionWeight_flip]
        _ = -(∑ s : ConfigSpace V, isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x)) := by
            rw [Finset.sum_neg_distrib]
    linarith
  have hcharC : ((totalSpinCharFun G β t : ℝ) : ℂ) =
      (∑ s : ConfigSpace V,
        (zeroFieldInteractionWeight G β s : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((∑ x : V, spin s x : ℝ) : ℂ))) /
        (isingZ G β 0 : ℂ) := by
    have h1 : ((totalSpinCharFun G β t : ℝ) : ℂ) =
        ∑ s : ConfigSpace V, (isingProb G β 0 s : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((∑ x : V, spin s x : ℝ) : ℂ)) := by
      have hexp : ∀ s : ConfigSpace V,
          Complex.exp (Complex.I * (t : ℂ) * ((∑ x : V, spin s x : ℝ) : ℂ)) =
            (Real.cos (t * ∑ x : V, spin s x) : ℂ) +
              (Real.sin (t * ∑ x : V, spin s x) : ℂ) * Complex.I := by
        intro s
        rw [show Complex.I * (t : ℂ) * ((∑ x : V, spin s x : ℝ) : ℂ) =
            ((t * ∑ x : V, spin s x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      have him : ∑ s : ConfigSpace V,
          (isingProb G β 0 s : ℂ) * ((Real.sin (t * ∑ x : V, spin s x) : ℂ) * Complex.I) = 0 := by
        have hfac : (∑ s : ConfigSpace V,
              (isingProb G β 0 s : ℂ) * ((Real.sin (t * ∑ x : V, spin s x) : ℂ) * Complex.I)) =
            ((∑ s : ConfigSpace V,
                isingProb G β 0 s * Real.sin (t * ∑ x : V, spin s x) : ℝ) : ℂ) * Complex.I := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hfac, hsin0, Complex.ofReal_zero, zero_mul]
      rw [him, add_zero]
      unfold totalSpinCharFun isingExpectation
      push_cast; rfl
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold isingProb
    rw [isingWeight_zero_eq_zeroFieldInteractionWeight, Complex.ofReal_div]
    ring
  have hP1 : (leeYangComplexPolynomial G β).eval 1 = (isingZ G β 0 : ℂ) := by
    have h1 := eval_leeYangComplexPolynomial_ofReal G β 1
    have h2 := eval_leeYangPolynomial_at_fugacity G β 0
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at h2
    simpa [h2] using h1
  have hPz : (leeYangComplexPolynomial G β).eval (Complex.exp (-2 * Complex.I * (t : ℂ))) =
      ∑ s : ConfigSpace V, (zeroFieldInteractionWeight G β s : ℂ) *
        Complex.exp (-2 * Complex.I * (t : ℂ)) ^ minusSpinCount s := by
    unfold leeYangComplexPolynomial leeYangPolynomial
    rw [Polynomial.map_sum]
    change (Polynomial.evalRingHom (Complex.exp (-2 * Complex.I * (t : ℂ)))) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_pow]
  rw [hcharC, hP1, hPz, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Complex.exp_nat_mul]
  have hspin : ((∑ x : V, spin s x : ℝ) : ℂ) =
      (Fintype.card V : ℂ) - 2 * (minusSpinCount s : ℂ) := by
    have h := sum_spin_eq_card_sub_two_mul_minusSpinCount s
    exact_mod_cast h
  rw [hspin]
  calc (zeroFieldInteractionWeight G β s : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((Fintype.card V : ℂ) - 2 * (minusSpinCount s : ℂ)))
      = (zeroFieldInteractionWeight G β s : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (Fintype.card V : ℂ)) *
            Complex.exp ((minusSpinCount s : ℂ) * (-2 * Complex.I * (t : ℂ)))) := by
        rw [← Complex.exp_add]
        congr 2; ring
    _ = Complex.exp (Complex.I * (t : ℂ) * (Fintype.card V : ℂ)) *
          ((zeroFieldInteractionWeight G β s : ℂ) *
            Complex.exp ((minusSpinCount s : ℂ) * (-2 * Complex.I * (t : ℂ)))) := by ring

/-- Every root `ζ` of `leeYangComplexPolynomial G β` (`β ≥ 0`) satisfies `‖ζ‖ = 1` and `ζ ≠ 1`. -/
lemma leeYangComplexPolynomial_root_unitCircle_ne_one {β : ℝ} (hβ : 0 ≤ β)
    {ζ : ℂ} (hζ : ζ ∈ (leeYangComplexPolynomial G β).roots) :
    ‖ζ‖ = 1 ∧ ζ ≠ 1 := by
  have heval : (leeYangComplexPolynomial G β).eval ζ = 0 :=
    (Polynomial.mem_roots (leeYangComplexPolynomial_ne_zero G β)).mp hζ
  refine ⟨finiteGraph_hasLeeYangCircle G hβ ζ heval, ?_⟩
  intro h1
  subst h1
  have hP1 : (leeYangComplexPolynomial G β).eval 1 = (isingZ G β 0 : ℂ) := by
    have h1 := eval_leeYangComplexPolynomial_ofReal G β 1
    have h2 := eval_leeYangPolynomial_at_fugacity G β 0
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul] at h2
    simpa [h2] using h1
  have hzero : ((isingZ G β 0 : ℝ) : ℂ) = 0 := by rw [← hP1, heval]
  exact isingZ_ne_zero G β 0 (Complex.ofReal_eq_zero.mp hzero)

/-- **Exact Lee–Yang product formula for `(totalSpinCharFun G β t)²`:**
on **any** finite ferromagnetic Ising graph `(V, G, β)` (`β ≥ 0`) and for **all** `t : ℝ`,
`(totalSpinCharFun G β t)² = ∏_{ζ ∈ roots(P_{G,β})} (1 - leeYangRootWeight ζ · sin² t)`. -/
theorem totalSpinCharFun_sq_eq_prod_leeYangRoots {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    (totalSpinCharFun G β t) ^ 2 =
      ((leeYangComplexPolynomial G β).roots.map fun ζ =>
        1 - leeYangRootWeight ζ * (Real.sin t) ^ 2).prod := by
  set P := leeYangComplexPolynomial G β
  have hPne : P ≠ 0 := leeYangComplexPolynomial_ne_zero G β
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hdeg : P.natDegree = Fintype.card V := leeYangComplexPolynomial_natDegree G β
  have hfac : P = C P.leadingCoeff * (P.roots.map fun ζ => X - C ζ).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hphi_prod : ∀ u : ℝ,
      totalSpinCharFun G β u =
        (P.roots.map fun ζ => Real.cos u + (ζ.im / (1 - ζ.re)) * Real.sin u).prod := by
    intro u
    have hC := totalSpinCharFun_ofReal_eq_eval_leeYang G β u
    have heval_z : P.eval (Complex.exp (-2 * Complex.I * (u : ℂ))) =
        P.leadingCoeff *
          (P.roots.map fun ζ => Complex.exp (-2 * Complex.I * (u : ℂ)) - ζ).prod := by
      conv_lhs => rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
    have heval_1 : P.eval 1 = P.leadingCoeff * (P.roots.map fun ζ => (1 : ℂ) - ζ).prod := by
      conv_lhs => rw [hfac]
      simp [Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
    have hexp_card : Complex.exp (Complex.I * (u : ℂ) * (Fintype.card V : ℂ)) =
        (P.roots.map fun _ => Complex.exp (Complex.I * (u : ℂ))).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, hcard, hdeg, ← Complex.exp_nat_mul]
      congr 1; ring
    have hdenom_ne : (P.roots.map fun ζ => (1 : ℂ) - ζ).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      rcases Multiset.mem_map.mp h0 with ⟨ζ, hζ, h1z⟩
      exact (leeYangComplexPolynomial_root_unitCircle_ne_one G hβ hζ).2
        (sub_eq_zero.mp h1z).symm
    have hprod_div : ∀ (S : Multiset ℂ),
        (∀ ζ ∈ S, ‖ζ‖ = 1 ∧ ζ ≠ 1) →
        (S.map fun _ => Complex.exp (Complex.I * (u : ℂ))).prod *
          (S.map fun ζ => Complex.exp (-2 * Complex.I * (u : ℂ)) - ζ).prod /
          (S.map fun ζ => (1 : ℂ) - ζ).prod =
        (((S.map fun ζ => Real.cos u + (ζ.im / (1 - ζ.re)) * Real.sin u).prod : ℝ) : ℂ) := by
      intro S hS
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons ζ T ih =>
          have hζ := hS ζ (Multiset.mem_cons_self ζ T)
          have hT := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
          simp only [Multiset.map_cons, Multiset.prod_cons, Complex.ofReal_mul]
          rw [← hT, ← unitCircle_root_factor_eq hζ.1 hζ.2 u, ← mul_div_mul_comm]
          congr 1; ring
    have hC' : ((totalSpinCharFun G β u : ℝ) : ℂ) =
        (((P.roots.map fun ζ => Real.cos u + (ζ.im / (1 - ζ.re)) * Real.sin u).prod : ℝ) : ℂ) := by
      rw [hC, heval_z, heval_1, hexp_card]
      have hcancel :
          (P.roots.map fun _ => Complex.exp (Complex.I * (u : ℂ))).prod *
              (P.leadingCoeff *
                (P.roots.map fun ζ => Complex.exp (-2 * Complex.I * (u : ℂ)) - ζ).prod) /
              (P.leadingCoeff * (P.roots.map fun ζ => (1 : ℂ) - ζ).prod) =
            (P.roots.map fun _ => Complex.exp (Complex.I * (u : ℂ))).prod *
              (P.roots.map fun ζ => Complex.exp (-2 * Complex.I * (u : ℂ)) - ζ).prod /
              (P.roots.map fun ζ => (1 : ℂ) - ζ).prod := by
        field_simp [hlc_ne, hdenom_ne]
      rw [hcancel]
      exact hprod_div P.roots (fun ζ hζ => leeYangComplexPolynomial_root_unitCircle_ne_one G hβ hζ)
    exact Complex.ofReal_injective hC'
  have heven : totalSpinCharFun G β (-t) = totalSpinCharFun G β t := by
    unfold totalSpinCharFun isingExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [neg_mul, Real.cos_neg]
  have hpair_prod : ∀ (S : Multiset ℂ),
      (∀ ζ ∈ S, ‖ζ‖ = 1 ∧ ζ ≠ 1) →
      (S.map fun ζ => Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t).prod *
        (S.map fun ζ => Real.cos (-t) + (ζ.im / (1 - ζ.re)) * Real.sin (-t)).prod =
      (S.map fun ζ => 1 - leeYangRootWeight ζ * (Real.sin t) ^ 2).prod := by
    intro S hS
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons ζ T ih =>
        have hζ := hS ζ (Multiset.mem_cons_self ζ T)
        have hT := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        calc (Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t) *
                (T.map fun w => Real.cos t + (w.im / (1 - w.re)) * Real.sin t).prod *
              ((Real.cos (-t) + (ζ.im / (1 - ζ.re)) * Real.sin (-t)) *
                (T.map fun w => Real.cos (-t) + (w.im / (1 - w.re)) * Real.sin (-t)).prod)
            = ((Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t) *
                (Real.cos (-t) + (ζ.im / (1 - ζ.re)) * Real.sin (-t))) *
              ((T.map fun w => Real.cos t + (w.im / (1 - w.re)) * Real.sin t).prod *
                (T.map fun w => Real.cos (-t) + (w.im / (1 - w.re)) * Real.sin (-t)).prod) := by
              ring
          _ = (1 - leeYangRootWeight ζ * (Real.sin t) ^ 2) *
                (T.map fun w => 1 - leeYangRootWeight w * (Real.sin t) ^ 2).prod := by
              rw [unitCircle_root_pair_product hζ.1 hζ.2 t, hT]
  calc (totalSpinCharFun G β t) ^ 2
      = totalSpinCharFun G β t * totalSpinCharFun G β (-t) := by rw [sq, heven]
    _ = (P.roots.map fun ζ => Real.cos t + (ζ.im / (1 - ζ.re)) * Real.sin t).prod *
          (P.roots.map fun ζ => Real.cos (-t) + (ζ.im / (1 - ζ.re)) * Real.sin (-t)).prod := by
        rw [hphi_prod t, hphi_prod (-t)]
    _ = (P.roots.map fun ζ => 1 - leeYangRootWeight ζ * (Real.sin t) ^ 2).prod :=
        hpair_prod P.roots (fun ζ hζ => leeYangComplexPolynomial_root_unitCircle_ne_one G hβ hζ)

end LeeYangProduct

/-! ## C. Exact Moment–Root Identities via Zero-Frequency Limits -/

section MomentIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma tendsto_finset_sum_nhdsWithin {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (h : ∀ x ∈ s, Tendsto (f x) (nhdsWithin 0 ({0}ᶜ)) (nhds (g x))) :
    Tendsto (fun t => ∑ x ∈ s, f x t) (nhdsWithin 0 ({0}ᶜ)) (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : ∀ t, ∑ x ∈ insert a s, f x t = f a t + ∑ x ∈ s, f x t :=
        fun t => Finset.sum_insert ha
      simp_rw [h1, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma totalSpinCharFun_continuous (β : ℝ) : Continuous (totalSpinCharFun G β) := by
  unfold totalSpinCharFun isingExpectation
  fun_prop

private lemma totalSpinCharFun_zero (β : ℝ) : totalSpinCharFun G β 0 = 1 := by
  unfold totalSpinCharFun isingExpectation
  simp [isingProb_sum_eq_one]

/-- **Exact 2nd-moment Lee–Yang root identity:**
for every finite ferromagnetic Ising graph `(V, G, β)` (`β ≥ 0`),
`∑_{ζ ∈ roots(P_{G,β})} leeYangRootWeight ζ = ⟨(∑_x σ_x)²⟩_{G, β, 0}`. -/
theorem leeYangRootWeight_sum_eq_secondMoment {β : ℝ} (hβ : 0 ≤ β) :
    ((leeYangComplexPolynomial G β).roots.map leeYangRootWeight).sum =
      isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 2) := by
  set S := (leeYangComplexPolynomial G β).roots.map leeYangRootWeight
  set m2 := isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 2)
  have hlhs : Tendsto (fun t : ℝ => (1 - (totalSpinCharFun G β t) ^ 2) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds S.sum) := by
    have h1 := (tendsto_multiset_prod_linear_one S).comp tendsto_sin_sq_nhdsWithin_zero
    have h2 := h1.mul tendsto_sin_sq_div_sq
    rw [mul_one] at h2
    refine h2.congr' ?_
    have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
    have hsin_ne : Real.sin t ≠ 0 := by
      rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · have hpos : 0 < Real.sin (-t) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])
        rw [Real.sin_neg] at hpos; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [ht.2])).ne'
    have hsq := totalSpinCharFun_sq_eq_prod_leeYangRoots G hβ t
    have hmap : (S.map fun b => 1 - b * (Real.sin t) ^ 2) =
        (leeYangComplexPolynomial G β).roots.map fun ζ =>
          1 - leeYangRootWeight ζ * (Real.sin t) ^ 2 := by
      simp [S, Multiset.map_map]
    simp only [Function.comp_apply, hmap, ← hsq]
    field_simp [hsin_ne, ht0]
  have hphi0 : Tendsto (totalSpinCharFun G β) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have h : Tendsto (totalSpinCharFun G β) (nhdsWithin 0 ({0}ᶜ))
        (nhds (totalSpinCharFun G β 0)) :=
      ((totalSpinCharFun_continuous G β).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [totalSpinCharFun_zero] at h
  have h1mphi : Tendsto (fun t : ℝ => (1 - totalSpinCharFun G β t) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (m2 / 2)) := by
    have hsum : Tendsto
        (fun t : ℝ => ∑ s : ConfigSpace V,
          isingProb G β 0 s * ((1 - Real.cos (t * ∑ x : V, spin s x)) / t ^ 2))
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 2 / 2))) :=
      tendsto_finset_sum_nhdsWithin Finset.univ fun s _ =>
        (tendsto_one_sub_cos_div_sq (∑ x : V, spin s x)).const_mul (isingProb G β 0 s)
    have hrhs_eq : (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 2 / 2)) =
        m2 / 2 := by
      unfold m2 isingExpectation
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrhs_eq] at hsum
    refine hsum.congr fun t => ?_
    unfold totalSpinCharFun isingExpectation
    have h1 : (1 : ℝ) - ∑ s : ConfigSpace V, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x) =
        ∑ s : ConfigSpace V, isingProb G β 0 s * (1 - Real.cos (t * ∑ x : V, spin s x)) := by
      calc (1 : ℝ) - ∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)
          = (∑ s : ConfigSpace V, isingProb G β 0 s) -
              ∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x) := by
            rw [isingProb_sum_eq_one]
        _ = ∑ s : ConfigSpace V,
              (isingProb G β 0 s - isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = _ := Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hrhs : Tendsto (fun t : ℝ => (1 - (totalSpinCharFun G β t) ^ 2) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds m2) := by
    have h := (hphi0.const_add (1 : ℝ)).mul h1mphi
    have hval : ((1 : ℝ) + 1) * (m2 / 2) = m2 := by ring
    rw [hval] at h
    refine h.congr fun t => by ring
  exact tendsto_nhds_unique hlhs hrhs

/-- **Exact 4th-cumulant Lee–Yang root identity:**
for every finite ferromagnetic Ising graph `(V, G, β)` (`β ≥ 0`),
`6 · ∑_{ζ ∈ roots(P_{G,β})} (leeYangRootWeight ζ)² - 4 ⟨M²⟩ = 3 ⟨M²⟩² - ⟨M⁴⟩`. -/
theorem leeYangRootWeight_sq_sum_eq_fourthCumulant {β : ℝ} (hβ : 0 ≤ β) :
    let m2 := isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 2)
    let m4 := isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 4)
    6 * ((leeYangComplexPolynomial G β).roots.map fun ζ => (leeYangRootWeight ζ) ^ 2).sum -
        4 * m2 =
      3 * m2 ^ 2 - m4 := by
  intro m2 m4
  set S := (leeYangComplexPolynomial G β).roots.map leeYangRootWeight
  have hS1 : S.sum = m2 := leeYangRootWeight_sum_eq_secondMoment G hβ
  have hS2 : (S.map fun b => b ^ 2).sum =
      ((leeYangComplexPolynomial G β).roots.map fun ζ => (leeYangRootWeight ζ) ^ 2).sum := by
    simp [S, Multiset.map_map]
  have hlhs : Tendsto (fun t : ℝ => ((totalSpinCharFun G β t) ^ 2 - 1 + m2 * t ^ 2) / t ^ 4)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((S.sum ^ 2 - (S.map fun b => b ^ 2).sum) / 2 + m2 / 3)) := by
    have h1 := (tendsto_multiset_prod_linear_two S).comp tendsto_sin_sq_nhdsWithin_zero
    have h2 := h1.mul (tendsto_sin_sq_div_sq.pow 2)
    have h3 := tendsto_sq_sub_sin_sq_div_pow4.const_mul m2
    have h4 := h2.add h3
    have hval : ((S.sum ^ 2 - (S.map fun b => b ^ 2).sum) / 2) * (1 : ℝ) ^ 2 + m2 * (1 / 3) =
        (S.sum ^ 2 - (S.map fun b => b ^ 2).sum) / 2 + m2 / 3 := by ring
    rw [hval] at h4
    refine h4.congr' ?_
    have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
    have hsin_ne : Real.sin t ≠ 0 := by
      rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · have hpos : 0 < Real.sin (-t) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])
        rw [Real.sin_neg] at hpos; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [ht.2])).ne'
    have hsq := totalSpinCharFun_sq_eq_prod_leeYangRoots G hβ t
    have hmap : (S.map fun b => 1 - b * (Real.sin t) ^ 2) =
        (leeYangComplexPolynomial G β).roots.map fun ζ =>
          1 - leeYangRootWeight ζ * (Real.sin t) ^ 2 := by
      simp [S, Multiset.map_map]
    simp only [Function.comp_apply, hmap, ← hsq, hS1]
    field_simp [hsin_ne, ht0]
    ring
  have hphi0 : Tendsto (totalSpinCharFun G β) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have h : Tendsto (totalSpinCharFun G β) (nhdsWithin 0 ({0}ᶜ))
        (nhds (totalSpinCharFun G β 0)) :=
      ((totalSpinCharFun_continuous G β).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [totalSpinCharFun_zero] at h
  have h1mphi : Tendsto (fun t : ℝ => (1 - totalSpinCharFun G β t) / t ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (m2 / 2)) := by
    have hsum : Tendsto
        (fun t : ℝ => ∑ s : ConfigSpace V,
          isingProb G β 0 s * ((1 - Real.cos (t * ∑ x : V, spin s x)) / t ^ 2))
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 2 / 2))) :=
      tendsto_finset_sum_nhdsWithin Finset.univ fun s _ =>
        (tendsto_one_sub_cos_div_sq (∑ x : V, spin s x)).const_mul (isingProb G β 0 s)
    have hrhs_eq : (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 2 / 2)) =
        m2 / 2 := by
      unfold m2 isingExpectation
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrhs_eq] at hsum
    refine hsum.congr fun t => ?_
    unfold totalSpinCharFun isingExpectation
    have h1 : (1 : ℝ) - ∑ s : ConfigSpace V, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x) =
        ∑ s : ConfigSpace V, isingProb G β 0 s * (1 - Real.cos (t * ∑ x : V, spin s x)) := by
      calc (1 : ℝ) - ∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)
          = (∑ s : ConfigSpace V, isingProb G β 0 s) -
              ∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x) := by
            rw [isingProb_sum_eq_one]
        _ = ∑ s : ConfigSpace V,
              (isingProb G β 0 s - isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = _ := Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have h4phi : Tendsto (fun t : ℝ => (totalSpinCharFun G β t - 1 + m2 * t ^ 2 / 2) / t ^ 4)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (m4 / 24)) := by
    have hsum : Tendsto
        (fun t : ℝ => ∑ s : ConfigSpace V,
          isingProb G β 0 s *
            ((Real.cos (t * ∑ x : V, spin s x) - 1 + (t * ∑ x : V, spin s x) ^ 2 / 2) / t ^ 4))
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 4 / 24))) :=
      tendsto_finset_sum_nhdsWithin Finset.univ fun s _ =>
        (tendsto_cos_taylor4_div_pow4 (∑ x : V, spin s x)).const_mul (isingProb G β 0 s)
    have hrhs_eq : (∑ s : ConfigSpace V, isingProb G β 0 s * ((∑ x : V, spin s x) ^ 4 / 24)) =
        m4 / 24 := by
      unfold m4 isingExpectation
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrhs_eq] at hsum
    refine hsum.congr fun t => ?_
    unfold totalSpinCharFun m2 isingExpectation
    have hnum :
        (∑ s : ConfigSpace V, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)) - 1 +
          (∑ s : ConfigSpace V, isingProb G β 0 s * (∑ x : V, spin s x) ^ 2) * t ^ 2 / 2 =
        ∑ s : ConfigSpace V,
          isingProb G β 0 s *
            (Real.cos (t * ∑ x : V, spin s x) - 1 + (t * ∑ x : V, spin s x) ^ 2 / 2) := by
      calc (∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)) - 1 +
              (∑ s, isingProb G β 0 s * (∑ x : V, spin s x) ^ 2) * t ^ 2 / 2
          = (∑ s, isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x)) -
              (∑ s : ConfigSpace V, isingProb G β 0 s) +
              (∑ s, isingProb G β 0 s * (∑ x : V, spin s x) ^ 2) * t ^ 2 / 2 := by
            rw [isingProb_sum_eq_one]
        _ = (∑ s, (isingProb G β 0 s * Real.cos (t * ∑ x : V, spin s x) - isingProb G β 0 s)) +
              ∑ s, isingProb G β 0 s * ((t * ∑ x : V, spin s x) ^ 2 / 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s, isingProb G β 0 s *
              (Real.cos (t * ∑ x : V, spin s x) - 1 + (t * ∑ x : V, spin s x) ^ 2 / 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hrhs : Tendsto (fun t : ℝ => ((totalSpinCharFun G β t) ^ 2 - 1 + m2 * t ^ 2) / t ^ 4)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (m4 / 12 + m2 ^ 2 / 4)) := by
    have hcomb := ((hphi0.add_const (1 : ℝ)).mul h4phi).add (h1mphi.mul_const (m2 / 2))
    have hval : ((1 : ℝ) + 1) * (m4 / 24) + (m2 / 2) * (m2 / 2) = m4 / 12 + m2 ^ 2 / 4 := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    field_simp [pow_ne_zero 2 ht0, pow_ne_zero 4 ht0]
    ring
  have heq := tendsto_nhds_unique hlhs hrhs
  rw [hS1, hS2] at heq
  linarith

end MomentIdentities

/-! ## D. Newman (1975) Quantitative Gaussian Characteristic-Function Bounds -/

section NewmanGaussianBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bridge between `isingExpectation G β 0 F` and `expectationObsJ G β (unitEdgeCoupling G) F`. -/
lemma isingExpectation_eq_expectationObsJ_unitEdge (β : ℝ) (F : ConfigSpace V → ℝ) :
    isingExpectation G β 0 F = expectationObsJ G β (unitEdgeCoupling G) F := by
  have hw : ∀ s : ConfigSpace V, isingWeight G β 0 s = boltzmannJ G β (unitEdgeCoupling G) s := by
    intro s
    unfold isingWeight hamiltonian boltzmannJ
    have harg : -β * (-(∑ e ∈ G.edgeFinset, bond s e) - 0 * ∑ x, spin s x) =
        β * ∑ e ∈ G.edgeFinset, bond s e := by ring
    rw [harg]
    congr 2
    refine Finset.sum_congr rfl fun e he => ?_
    rw [unitEdgeCoupling_edgeFinset G he, one_mul]
  have hZ : isingZ G β 0 = partitionJ G β (unitEdgeCoupling G) := by
    unfold isingZ partitionJ
    exact Finset.sum_congr rfl fun s _ => hw s
  unfold isingExpectation expectationObsJ isingProb
  rw [hZ, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hw s]; ring

/-- On any nonempty finite graph `(V, G, β)` (`β ≥ 0`), `⟨(∑_x σ_x)²⟩_{G, β, 0} ≥ |V| > 0`. -/
lemma totalSpin_secondMoment_ge_card {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card V : ℝ) ≤ isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 2) := by
  rw [isingExpectation_eq_expectationObsJ_unitEdge]
  have h1 := expectationObsJ_sq_eq_sum_twoPt G β (unitEdgeCoupling G) (fun _ => (1 : ℝ))
  simp only [one_mul] at h1
  rw [h1]
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e :=
    fun e _ => unitEdgeCoupling_nonneg G e
  have hdiag : ∀ x : V, twoPt G β (unitEdgeCoupling G) x x = 1 := by
    intro x
    unfold twoPt
    rw [pairSrc_self, current_representation]
    exact div_self (currentSum_empty_pos G β _).ne'
  calc (Fintype.card V : ℝ)
      = ∑ _x : V, (1 : ℝ) := by simp
    _ = ∑ x : V, twoPt G β (unitEdgeCoupling G) x x :=
        Finset.sum_congr rfl fun x _ => (hdiag x).symm
    _ ≤ ∑ x : V, ∑ y : V, twoPt G β (unitEdgeCoupling G) x y :=
        Finset.sum_le_sum fun x _ =>
          Finset.single_le_sum (fun y _ => twoPt_nonneg_of_ferro G hβ hJ x y) (Finset.mem_univ x)

private lemma multiset_prod_one_sub_le_exp (S : Multiset ℝ) {u : ℝ}
    (hS : ∀ b ∈ S, 0 ≤ b ∧ b * u ≤ 1) :
    (S.map fun b => 1 - b * u).prod ≤ Real.exp (-S.sum * u) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons b T ih =>
      have hb := hS b (Multiset.mem_cons_self b T)
      have hT := ih fun a ha => hS a (Multiset.mem_cons_of_mem ha)
      have h1 : 1 - b * u ≤ Real.exp (-b * u) := by
        have := Real.add_one_le_exp (-b * u)
        linarith
      have hnn1 : 0 ≤ 1 - b * u := by linarith [hb.2]
      have hnnT : 0 ≤ (T.map fun a => 1 - a * u).prod := by
        refine Multiset.prod_nonneg ?_
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨a, ha, rfl⟩
        linarith [(hS a (Multiset.mem_cons_of_mem ha)).2]
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      calc (1 - b * u) * (T.map fun a => 1 - a * u).prod
          ≤ Real.exp (-b * u) * Real.exp (-T.sum * u) :=
            mul_le_mul h1 hT hnnT (Real.exp_pos _).le
        _ = Real.exp (-(b + T.sum) * u) := by rw [← Real.exp_add]; congr 1; ring

private lemma multiset_prod_one_sub_ge_exp (S : Multiset ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ b ∈ S, 0 ≤ b ∧ b * u ≤ 1 / 2) :
    Real.exp (-S.sum * u - (S.map fun b => b ^ 2).sum * u ^ 2) ≤
      (S.map fun b => 1 - b * u).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons b T ih =>
      have hb := hS b (Multiset.mem_cons_self b T)
      have hT := ih fun a ha => hS a (Multiset.mem_cons_of_mem ha)
      have h1 : Real.exp (-b * u - b ^ 2 * u ^ 2) ≤ 1 - b * u := by
        have h := exp_neg_sub_sq_le_one_sub (mul_nonneg hb.1 hu) hb.2
        convert h using 2; ring
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      calc Real.exp (-(b + T.sum) * u - (b ^ 2 + (T.map fun a => a ^ 2).sum) * u ^ 2)
          = Real.exp (-b * u - b ^ 2 * u ^ 2) *
              Real.exp (-T.sum * u - (T.map fun a => a ^ 2).sum * u ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (1 - b * u) * (T.map fun a => 1 - a * u).prod :=
            mul_le_mul h1 hT (Real.exp_pos _).le (by linarith [hb.2])

/-- **Newman (1975) unconditional finite-graph Lee–Yang Gaussianity theorem:**
on **any** nonempty finite ferromagnetic Ising graph `(V, G, β)` (`β ≥ 0`), let
`m2 = ⟨M²⟩_{G, β, 0} > 0`, `m4 = ⟨M⁴⟩_{G, β, 0}`, and
`η = (3 m2² - m4) / (6 m2²) + 2 / (3 m2) ≥ 0`.
Then for every `t : ℝ` satisfying `t² √η ≤ 1 / 2`:
`exp (-t² / 2 - η t⁴ / 2) ≤ totalSpinCharFun G β (t / √m2) ≤ exp (-t² / 2 + t⁴ / (6 m2))`. -/
theorem newman_leeYang_charFun_gaussian_bounds [Nonempty V] {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    let m2 := isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 2)
    let m4 := isingExpectation G β 0 (fun s => (∑ x : V, spin s x) ^ 4)
    let η := (3 * m2 ^ 2 - m4) / (6 * m2 ^ 2) + 2 / (3 * m2)
    t ^ 2 * Real.sqrt η ≤ 1 / 2 →
      Real.exp (-t ^ 2 / 2 - η * t ^ 4 / 2) ≤ totalSpinCharFun G β (t / Real.sqrt m2) ∧
      totalSpinCharFun G β (t / Real.sqrt m2) ≤ Real.exp (-t ^ 2 / 2 + t ^ 4 / (6 * m2)) := by
  intro m2 m4 η ht
  set S := (leeYangComplexPolynomial G β).roots.map leeYangRootWeight
  have hm2_ge : (1 : ℝ) ≤ m2 := by
    have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    exact hcard.trans (totalSpin_secondMoment_ge_card G hβ)
  have hm2_pos : 0 < m2 := by linarith
  have hS_pos : ∀ b ∈ S, 0 < b := by
    intro b hb
    rcases Multiset.mem_map.mp hb with ⟨ζ, hζ, rfl⟩
    have hr := leeYangComplexPolynomial_root_unitCircle_ne_one G hβ hζ
    exact leeYangRootWeight_pos hr.1 hr.2
  have hS1 : S.sum = m2 := leeYangRootWeight_sum_eq_secondMoment G hβ
  have hS2_id : 6 * (S.map fun b => b ^ 2).sum - 4 * m2 = 3 * m2 ^ 2 - m4 := by
    have h := leeYangRootWeight_sq_sum_eq_fourthCumulant G hβ
    have hmap : (S.map fun b => b ^ 2) =
        (leeYangComplexPolynomial G β).roots.map fun ζ => (leeYangRootWeight ζ) ^ 2 := by
      simp [S, Multiset.map_map]
    rwa [hmap]
  have hS2_eq : (S.map fun b => b ^ 2).sum = η * m2 ^ 2 := by
    have hm2_ne : m2 ≠ 0 := hm2_pos.ne'
    dsimp only [η]
    field_simp [hm2_ne]
    linarith
  have hS2_nn : 0 ≤ (S.map fun b => b ^ 2).sum := by
    refine Multiset.sum_nonneg ?_
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨b, _, rfl⟩
    exact sq_nonneg b
  have hη_nn : 0 ≤ η := by
    have : 0 ≤ η * m2 ^ 2 := hS2_eq ▸ hS2_nn
    exact nonneg_of_mul_nonneg_left this (sq_pos_of_pos hm2_pos)
  have hb_le_sqrt : ∀ b ∈ S, b ≤ m2 * Real.sqrt η := by
    intro b hb
    have hmem2 : b ^ 2 ∈ S.map fun a => a ^ 2 := Multiset.mem_map_of_mem _ hb
    have hb2_le : b ^ 2 ≤ (S.map fun a => a ^ 2).sum :=
      Multiset.single_le_sum (fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩; exact sq_nonneg a) (b ^ 2) hmem2
    rw [hS2_eq] at hb2_le
    have hsq : b ^ 2 ≤ (m2 * Real.sqrt η) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hη_nn]; linarith
    have hnn : 0 ≤ m2 * Real.sqrt η := by positivity
    nlinarith [hS_pos b hb]
  -- Pointwise bound on `b * sin²(s / √m2)` for every `|s| ≤ |t|`
  have hbu_le : ∀ (s : ℝ), |s| ≤ |t| → ∀ b ∈ S,
      b * (Real.sin (s / Real.sqrt m2)) ^ 2 ≤ 1 / 2 := by
    intro s hs b hb
    have hsin : (Real.sin (s / Real.sqrt m2)) ^ 2 ≤ s ^ 2 / m2 := by
      calc (Real.sin (s / Real.sqrt m2)) ^ 2
          ≤ (s / Real.sqrt m2) ^ 2 := sin_sq_le_sq _
        _ = s ^ 2 / m2 := by rw [div_pow, Real.sq_sqrt hm2_pos.le]
    have hs2 : s ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs s, ← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    calc b * (Real.sin (s / Real.sqrt m2)) ^ 2
        ≤ b * (s ^ 2 / m2) := mul_le_mul_of_nonneg_left hsin (hS_pos b hb).le
      _ ≤ (m2 * Real.sqrt η) * (t ^ 2 / m2) :=
          mul_le_mul (hb_le_sqrt b hb)
            (div_le_div_of_nonneg_right hs2 hm2_pos.le) (by positivity) (by positivity)
      _ = t ^ 2 * Real.sqrt η := by field_simp [hm2_pos.ne']
      _ ≤ 1 / 2 := ht
  -- Show `totalSpinCharFun G β (t / √m2) > 0` by IVT on `[0, |t|]`
  have hphi_pos : 0 < totalSpinCharFun G β (t / Real.sqrt m2) := by
    have heven : totalSpinCharFun G β (|t| / Real.sqrt m2) =
        totalSpinCharFun G β (t / Real.sqrt m2) := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div]
        unfold totalSpinCharFun isingExpectation
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only
        rw [neg_mul, Real.cos_neg]
    rw [← heven]
    by_contra hle
    push Not at hle
    let f : ℝ → ℝ := fun s => totalSpinCharFun G β (s / Real.sqrt m2)
    have hf_cont : ContinuousOn f (Set.Icc 0 |t|) :=
      ((totalSpinCharFun_continuous G β).comp (continuous_id.div_const _)).continuousOn
    have hf0 : f 0 = 1 := by simp [f, totalSpinCharFun_zero]
    have h0mem : (0 : ℝ) ∈ Set.Icc (f |t|) (f 0) := ⟨hle, by linarith⟩
    obtain ⟨s₀, hs₀, hfs₀⟩ :=
      intermediate_value_Icc' (abs_nonneg t) hf_cont h0mem
    have hsq0 : (totalSpinCharFun G β (s₀ / Real.sqrt m2)) ^ 2 = 0 := by
      have hs0' : totalSpinCharFun G β (s₀ / Real.sqrt m2) = 0 := hfs₀
      rw [hs0', zero_pow (by norm_num : 2 ≠ 0)]
    have hprod_pos : 0 < (S.map fun b => 1 - b * (Real.sin (s₀ / Real.sqrt m2)) ^ 2).prod := by
      refine Multiset.prod_pos ?_
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨b, hb, rfl⟩
      have habs : |s₀| ≤ |t| := by rw [abs_of_nonneg hs₀.1]; exact hs₀.2
      linarith [hbu_le s₀ habs b hb]
    have hprod_eq : (totalSpinCharFun G β (s₀ / Real.sqrt m2)) ^ 2 =
        (S.map fun b => 1 - b * (Real.sin (s₀ / Real.sqrt m2)) ^ 2).prod := by
      rw [totalSpinCharFun_sq_eq_prod_leeYangRoots G hβ]
      simp [S, Multiset.map_map]
    linarith
  -- Apply the upper and lower exponential bounds on `(totalSpinCharFun G β (t / √m2)) ^ 2`
  set u := (Real.sin (t / Real.sqrt m2)) ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hprod_eq : (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 =
      (S.map fun b => 1 - b * u).prod := by
    rw [totalSpinCharFun_sq_eq_prod_leeYangRoots G hβ]
    simp [S, u, Multiset.map_map]
  have hsq_upper : (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 ≤
      Real.exp (-t ^ 2 + t ^ 4 / (3 * m2)) := by
    rw [hprod_eq]
    have h1 := multiset_prod_one_sub_le_exp S fun b hb =>
      ⟨(hS_pos b hb).le, (hbu_le t le_rfl b hb).trans (by norm_num)⟩
    have hu_low : t ^ 2 / m2 - t ^ 4 / (3 * m2 ^ 2) ≤ u := by
      have h := sq_sub_pow4_div_three_le_sin_sq (t / Real.sqrt m2)
      have h2 : (t / Real.sqrt m2) ^ 2 = t ^ 2 / m2 := by
        rw [div_pow, Real.sq_sqrt hm2_pos.le]
      have h4 : (t / Real.sqrt m2) ^ 4 = t ^ 4 / m2 ^ 2 := by
        calc (t / Real.sqrt m2) ^ 4 = ((t / Real.sqrt m2) ^ 2) ^ 2 := by ring
          _ = (t ^ 2 / m2) ^ 2 := by rw [h2]
          _ = t ^ 4 / m2 ^ 2 := by ring
      rw [h2, h4, div_div, mul_comm (m2 ^ 2) 3] at h
      exact h
    have hexp_le : -S.sum * u ≤ -t ^ 2 + t ^ 4 / (3 * m2) := by
      rw [hS1]
      have hmul := mul_le_mul_of_nonneg_left hu_low hm2_pos.le
      have halg : m2 * (t ^ 2 / m2 - t ^ 4 / (3 * m2 ^ 2)) = t ^ 2 - t ^ 4 / (3 * m2) := by
        field_simp [hm2_pos.ne']
      linarith
    exact h1.trans (Real.exp_le_exp.mpr hexp_le)
  have hsq_lower : Real.exp (-t ^ 2 - η * t ^ 4) ≤
      (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 := by
    rw [hprod_eq]
    have h1 := multiset_prod_one_sub_ge_exp S hu_nn fun b hb =>
      ⟨(hS_pos b hb).le, hbu_le t le_rfl b hb⟩
    have hu_up : u ≤ t ^ 2 / m2 := by
      calc u ≤ (t / Real.sqrt m2) ^ 2 := sin_sq_le_sq _
        _ = t ^ 2 / m2 := by rw [div_pow, Real.sq_sqrt hm2_pos.le]
    have hu2_up : u ^ 2 ≤ t ^ 4 / m2 ^ 2 := by
      calc u ^ 2 ≤ (t ^ 2 / m2) ^ 2 := pow_le_pow_left₀ hu_nn hu_up 2
        _ = t ^ 4 / m2 ^ 2 := by ring
    have hexp_ge : -t ^ 2 - η * t ^ 4 ≤ -S.sum * u - (S.map fun b => b ^ 2).sum * u ^ 2 := by
      rw [hS1, hS2_eq]
      have hA : m2 * u ≤ t ^ 2 := by
        calc m2 * u ≤ m2 * (t ^ 2 / m2) := mul_le_mul_of_nonneg_left hu_up hm2_pos.le
          _ = t ^ 2 := mul_div_cancel₀ _ hm2_pos.ne'
      have hB : η * m2 ^ 2 * u ^ 2 ≤ η * t ^ 4 := by
        calc η * m2 ^ 2 * u ^ 2
            ≤ η * m2 ^ 2 * (t ^ 4 / m2 ^ 2) :=
              mul_le_mul_of_nonneg_left hu2_up (by positivity)
          _ = η * t ^ 4 := by field_simp [hm2_pos.ne']
      linarith
    exact (Real.exp_le_exp.mpr hexp_ge).trans h1
  -- Take square roots using `0 < totalSpinCharFun G β (t / √m2)`
  constructor
  · have hsq_L : (Real.exp (-t ^ 2 / 2 - η * t ^ 4 / 2)) ^ 2 ≤
        (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 := by
      calc (Real.exp (-t ^ 2 / 2 - η * t ^ 4 / 2)) ^ 2
          = Real.exp (-t ^ 2 - η * t ^ 4) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
        _ ≤ (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 := hsq_lower
    nlinarith [Real.exp_pos (-t ^ 2 / 2 - η * t ^ 4 / 2)]
  · have hsq_U : (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2 ≤
        (Real.exp (-t ^ 2 / 2 + t ^ 4 / (6 * m2))) ^ 2 := by
      calc (totalSpinCharFun G β (t / Real.sqrt m2)) ^ 2
          ≤ Real.exp (-t ^ 2 + t ^ 4 / (3 * m2)) := hsq_upper
        _ = (Real.exp (-t ^ 2 / 2 + t ^ 4 / (6 * m2))) ^ 2 := by
            symm; rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-t ^ 2 / 2 + t ^ 4 / (6 * m2))]

end NewmanGaussianBounds

/-! ## E. Scaling-Limit Gaussianity & Unconditional Subcritical Torus Ising CLT -/

section ScalingLimitGaussianity

/-- **Newman (1975) scaling-limit Gaussianity theorem:**
for any sequence of nonempty finite ferromagnetic Ising graphs `(V_k, G_k, β_k)` (`β_k ≥ 0`),
if the total-spin variance diverges (`⟨M_k²⟩ → +∞`) and the normalized 4th cumulant vanishes
(`(3 ⟨M_k²⟩² - ⟨M_k⁴⟩) / ⟨M_k²⟩² → 0`), then the rescaled total spin `M_k / √⟨M_k²⟩` converges in
distribution (via its characteristic function) to the exact standard Gaussian `N(0, 1)`:
`∀ t : ℝ, ⟨cos (t M_k / √⟨M_k²⟩)⟩ → exp (-t² / 2)`. -/
theorem newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
    (V : ℕ → Type*) [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] [∀ k, Nonempty (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (hm2_atTop : Tendsto
      (fun k : ℕ => isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 2))
      atTop atTop)
    (hcum_zero : Tendsto
      (fun k : ℕ =>
        let m2 := isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 2)
        let m4 := isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0))
    (t : ℝ) :
    Tendsto
      (fun k : ℕ =>
        let m2 := isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 2)
        totalSpinCharFun (G k) (β k) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  let m2 : ℕ → ℝ := fun k =>
    isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 2)
  let m4 : ℕ → ℝ := fun k =>
    isingExpectation (G k) (β k) 0 (fun s => (∑ x : V k, spin s x) ^ 4)
  let η : ℕ → ℝ := fun k => (3 * m2 k ^ 2 - m4 k) / (6 * m2 k ^ 2) + 2 / (3 * m2 k)
  have hη_zero : Tendsto η atTop (nhds 0) := by
    have h1 : Tendsto (fun k => (3 * m2 k ^ 2 - m4 k) / (6 * m2 k ^ 2)) atTop (nhds 0) := by
      have h := hcum_zero.div_const 6
      rw [zero_div] at h
      refine h.congr fun k => by ring
    have h2 : Tendsto (fun k => 2 / (3 * m2 k)) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (2 / 3 : ℝ))).div_atTop hm2_atTop
      refine h.congr fun k => by ring
    simpa [η] using h1.add h2
  have hsqrt_zero : Tendsto (fun k => t ^ 2 * Real.sqrt (η k)) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hη_zero
    rw [Real.sqrt_zero] at h
    simpa using h.const_mul (t ^ 2)
  have hlow_lim : Tendsto (fun k => Real.exp (-t ^ 2 / 2 - η k * t ^ 4 / 2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
    have harg : Tendsto (fun k => -t ^ 2 / 2 - η k * t ^ 4 / 2)
        atTop (nhds (-t ^ 2 / 2)) := by
      have h := (tendsto_const_nhds (x := -t ^ 2 / 2)).sub
        ((hη_zero.mul_const (t ^ 4)).div_const 2)
      simpa using h
    exact (Real.continuous_exp.tendsto (-t ^ 2 / 2)).comp harg
  have hup_lim : Tendsto (fun k => Real.exp (-t ^ 2 / 2 + t ^ 4 / (6 * m2 k)))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
    have h2 : Tendsto (fun k => t ^ 4 / (6 * m2 k)) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := t ^ 4 / 6)).div_atTop hm2_atTop
      refine h.congr fun k => by ring
    have harg : Tendsto (fun k => -t ^ 2 / 2 + t ^ 4 / (6 * m2 k))
        atTop (nhds (-t ^ 2 / 2)) := by
      simpa using tendsto_const_nhds.add h2
    exact (Real.continuous_exp.tendsto (-t ^ 2 / 2)).comp harg
  have hsmall : ∀ᶠ k in atTop, t ^ 2 * Real.sqrt (η k) ≤ 1 / 2 :=
    ((tendsto_order.mp hsqrt_zero).2 (1 / 2) (by norm_num)).mono fun _ hk => hk.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [hsmall] with k hk
    exact (newman_leeYang_charFun_gaussian_bounds (G k) (hβ k) t hk).1
  · filter_upwards [hsmall] with k hk
    exact (newman_leeYang_charFun_gaussian_bounds (G k) (hβ k) t hk).2

/-- **Unconditional subcritical Gaussian Central Limit Theorem on `d`-dimensional dyadic Ising
tori (`d ≥ 2`):**
for every dimension `d ≥ 2`, every subcritical `0 ≤ β < Ising.betaC d`, and every `t : ℝ`,
the rescaled total spin `M_k / √⟨M_k²⟩` on `IsingDyadicTorus d k` converges to `N(0, 1)`:
`⟨cos (t · M_k / √⟨M_k²⟩)⟩_{T_k, β, 0} → exp (-t² / 2)` as `k → ∞`.

This combines the Lee–Yang circle theorem (`LeeYangAsano`), Newman's (1975) characteristic-function
Gaussianity bound (`newman_leeYang_charFun_gaussian_bounds`), Aizenman's (1982) 4-point switching
and tree-graph inequality (`UrsellSwitching`), and Simon's subcritical susceptibility bound
(`TorusEmbedding`). -/
theorem isingTorus_subcritical_gaussian_clt
    {d : ℕ} (hd : 2 ≤ d) {beta : ℝ} (hbeta : 0 ≤ beta) (hlt : beta < Ising.betaC d) (t : ℝ) :
    Tendsto
      (fun k : ℕ =>
        let G := isingTorusGraph d k
        let m2 := isingExpectation G beta 0
          (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 2)
        totalSpinCharFun G beta (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  have hsideNat : Tendsto isingDyadicSide atTop atTop := by
    unfold isingDyadicSide
    rw [Filter.tendsto_add_atTop_iff_nat]
    exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hcardTendsto : Tendsto (fun k => (Fintype.card (IsingDyadicTorus d k) : ℝ))
      atTop atTop := by
    have h1 : ∀ k, (isingDyadicSide k : ℝ) ≤ (Fintype.card (IsingDyadicTorus d k) : ℝ) := by
      intro k
      rw [isingDyadicTorus_card, Nat.cast_pow]
      have hge1 : (1 : ℝ) ≤ isingDyadicSide k := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (isingDyadicSide_pos k).ne')
      simpa only [pow_one] using pow_le_pow_right₀ hge1 (by omega : 1 ≤ d)
    exact tendsto_atTop_mono h1 (tendsto_natCast_atTop_atTop.comp hsideNat)
  have hm2_atTop : Tendsto
      (fun k : ℕ => isingExpectation (isingTorusGraph d k) beta 0
        (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 2))
      atTop atTop :=
    tendsto_atTop_mono (fun k => totalSpin_secondMoment_ge_card (isingTorusGraph d k) hbeta)
      hcardTendsto
  have hcum_zero : Tendsto
      (fun k : ℕ =>
        let G := isingTorusGraph d k
        let m2 := isingExpectation G beta 0
          (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 2)
        let m4 := isingExpectation G beta 0
          (fun s => (∑ x : IsingDyadicTorus d k, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
    have h := isingTorus_totalSpin_fourth_cumulant_tendsto_zero_subcritical hd hbeta hlt
    refine h.congr fun k => ?_
    simp only [isingExpectation_eq_expectationObsJ_unitEdge]
  exact newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero
    (fun k => IsingDyadicTorus d k) (fun k => isingTorusGraph d k) (fun _ => beta)
    (fun _ => hbeta) hm2_atTop hcum_zero t

end ScalingLimitGaussianity

end Triviality
end Ising
end StatMech
