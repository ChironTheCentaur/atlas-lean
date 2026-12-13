/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Derivatives of Polynomials on Connected Lemniscates (Erdős Problem #115)

Proves the sharp Markov-type theorem of A. Erëmenko and L. Lempert
(*An extremal problem for polynomials*, Proc. Amer. Math. Soc. 122 (1994), 191–193),
resolving Erdős Problem #115:

For every integer `n ≥ 1`, every monic complex polynomial `p` of degree `n` whose filled unit
lemniscate `E = {z : ℂ | ‖p.eval z‖ ≤ 1}` is connected, and every `z ∈ E`,
`‖p.derivative.eval z‖ ≤ 2 ^ ((1 : ℝ) / n - 1) * n ^ 2`.

In particular, for every `ε > 0` and all sufficiently large `n`,
`‖p.derivative.eval z‖ ≤ (1 / 2 + ε) * n ^ 2` on `E`.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace MathlibExt.Analysis.ConnectedLemniscateDerivative

open Filter Polynomial Topology

section Helpers

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

private lemma neg_one_pow_succ_mul (k : ℕ) : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
  calc
    (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k
      = (-1 : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    _ = -1 := by rw [neg_one_pow_mul_self]; ring

/-- Any monic complex polynomial of degree `n` factors as `∏ i : Fin n, (X - C (ζ i))`. -/
private lemma complex_monic_eq_prod_roots {p : Polynomial ℂ} {n : ℕ}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    ∃ ζ : Fin n → ℂ, p = ∏ i : Fin n, (X - C (ζ i)) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := by
    rw [← hdeg]
    exact hsplit.natDegree_eq_card_roots.symm
  let rList : List ℂ := p.roots.toList
  have hlen : rList.length = n := by simp [rList, hcard]
  let ζ : Fin n → ℂ := fun i => rList.get ⟨i.1, by omega⟩
  refine ⟨ζ, ?_⟩
  rw [hsplit.eq_prod_roots_of_monic hp]
  have h1 : (p.roots.map fun a => X - C a).prod = (rList.map fun a => X - C a).prod := by
    simp [rList]
  rw [h1, ← List.prod_ofFn]
  have hofFn : List.ofFn (fun i : Fin n => X - C (ζ i)) = rList.map fun a => X - C a := by
    refine List.ext_get (by simp [hlen]) fun k hk1 hk2 => ?_
    simp [ζ]
  rw [hofFn]

/-- Derivative of a linear-factor product `∏ i, (X - C (ζ i))` evaluated at `0`,
bounded in norm when `‖∏ i, (0 - ζ i)‖ = 1`. -/
private lemma norm_deriv_prod_X_sub_C_eval_zero {n : ℕ} (ζ : Fin n → ℂ)
    (hprod_norm : ‖∏ i : Fin n, (0 - ζ i)‖ = 1) :
    ‖(∏ i : Fin n, (X - C (ζ i))).derivative.eval 0‖ ≤ ∑ i : Fin n, ‖ζ i‖⁻¹ := by
  have hderiv : (∏ i : Fin n, (X - C (ζ i))).derivative =
      ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (X - C (ζ j)) := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (X - C (ζ i))).derivative =
          ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (ζ j)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha]
        have hda : (X - C (ζ a)).derivative = 1 := by simp
        rw [hda, one_mul, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    exact hgen Finset.univ
  rw [hderiv]
  change ‖(Polynomial.evalRingHom (0 : ℂ))
      (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (X - C (ζ j)))‖ ≤ ∑ i : Fin n, ‖ζ i‖⁻¹
  rw [map_sum]
  change ‖∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (X - C (ζ j))).eval 0‖ ≤ _
  calc
    ‖∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (X - C (ζ j))).eval 0‖
      ≤ ∑ i : Fin n, ‖(∏ j ∈ Finset.univ.erase i, (X - C (ζ j))).eval 0‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin n, ‖ζ i‖⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval_prod]
        have hmul : (0 - ζ i) * ∏ j ∈ Finset.univ.erase i, (0 - ζ j) =
            ∏ j : Fin n, (0 - ζ j) :=
          Finset.mul_prod_erase Finset.univ (fun j => (0 - ζ j)) (Finset.mem_univ i)
        have hnm := congrArg norm hmul
        rw [norm_mul, hprod_norm, zero_sub, norm_neg] at hnm
        have hval : ‖∏ j ∈ Finset.univ.erase i, (0 - ζ j)‖ = ‖ζ i‖⁻¹ :=
          eq_inv_of_mul_eq_one_right hnm
        simpa using hval

/-- Alternating-sign root counting: a nonzero real polynomial that strictly alternates sign at
`m + 1` strictly increasing points has `natDegree ≥ m`. -/
private lemma alternating_roots_le_natDegree {m : ℕ} {p : Polynomial ℝ} (hp : p ≠ 0)
    (u : Fin (m + 1) → ℝ) (hu : StrictMono u)
    (hsign : ∀ k : Fin m, p.eval (u k.castSucc) * p.eval (u k.succ) < 0) :
    m ≤ p.natDegree := by
  have hroot : ∀ k : Fin m, ∃ r ∈ Set.Ioo (u k.castSucc) (u k.succ), p.eval r = 0 := by
    intro k
    have hlt : u k.castSucc < u k.succ := hu Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (u k.castSucc) (u k.succ)) :=
      p.continuous.continuousOn
    have hs := hsign k
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hs.ne) with hneg | hpos
    · have hpos2 : 0 < p.eval (u k.succ) := by nlinarith
      obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo hlt.le hcont ⟨hneg, hpos2⟩
      exact ⟨r, hr, hre⟩
    · have hneg2 : p.eval (u k.succ) < 0 := by nlinarith
      obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' hlt.le hcont ⟨hneg2, hpos⟩
      exact ⟨r, hr, hre⟩
  choose r hr_mem hr_zero using hroot
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : u i.succ ≤ u j.castSucc := hu.monotone (by
        change (i.1 + 1 : ℕ) ≤ j.1
        exact hlt)
      have hlt_r : r i < r j := lt_trans (lt_of_lt_of_le (hr_mem i).2 hle) (hr_mem j).1
      exact hlt_r.ne hij
    · have hle : u j.succ ≤ u i.castSucc := hu.monotone (by
        change (j.1 + 1 : ℕ) ≤ i.1
        exact hgt)
      have hlt_r : r j < r i := lt_trans (lt_of_lt_of_le (hr_mem j).2 hle) (hr_mem i).1
      exact hlt_r.ne hij.symm
  classical
  have hsub : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hr_zero k
  have hcard1 : (Finset.univ.image r).card = m := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hcard2 : (Finset.univ.image r).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hcard3 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hcard4 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Auxiliary: if `p` and `q` have the same `natDegree = n ≥ 1` and the same `leadingCoeff`,
then `(p - q).natDegree ≤ n - 1`. -/
private lemma natDegree_sub_le_pred_of_leadingCoeff_eq {n : ℕ} (hn : 1 ≤ n)
    {p q : Polynomial ℝ} (hp_deg : p.natDegree = n) (hq_deg : q.natDegree = n)
    (hlc : p.leadingCoeff = q.leadingCoeff) :
    (p - q).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [Polynomial.coeff_sub]
  by_cases hkn : k = n
  · rw [hkn]
    have h1 : p.coeff n = p.leadingCoeff := by rw [← hp_deg]; rfl
    have h2 : q.coeff n = q.leadingCoeff := by rw [← hq_deg]; rfl
    rw [h1, h2, hlc, sub_self]
  · have hgt : n < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg.symm ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg.symm ▸ hgt), sub_self]

/-- Degree and leading coefficient of a nonconstant linear polynomial `C c * X + 1`. -/
private lemma natDegree_leadingCoeff_linear_add_one {c : ℝ} (hc : c ≠ 0) :
    (C c * X + (1 : Polynomial ℝ)).natDegree = 1 ∧
      (C c * X + (1 : Polynomial ℝ)).leadingCoeff = c := by
  have h1 : (C c * X + (1 : Polynomial ℝ)).coeff 1 = c := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    simp
  have hdeg_le : (C c * X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hne1 : k ≠ 1 := by omega
    have hne0 : k ≠ 0 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    simp [hne1.symm, hne0]
  have hdeg_ge : 1 ≤ (C c * X + (1 : Polynomial ℝ)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (h1.symm ▸ hc)
  have hdeg : (C c * X + (1 : Polynomial ℝ)).natDegree = 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, h1]

/-- Chebyshev extremal points on `[b, 0]` (`b < 0`) in strictly increasing order:
`x k = (b / 2) * (1 - cos ((n - k) * π / n))`. -/
private noncomputable def chebNode (n : ℕ) (b : ℝ) (k : Fin (n + 1)) : ℝ :=
  (b / 2) * (1 - Real.cos (((n - k.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))

private lemma chebNode_strictMono {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b < 0) :
    StrictMono (chebNode n b) := by
  intro i j hij
  dsimp only [chebNode]
  have hlt_ang : ((n - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) <
      ((n - i.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have hnat : n - j.1 < n - i.1 := by omega
    have hcast : ((n - j.1 : ℕ) : ℝ) < ((n - i.1 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcast Real.pi_pos) hn_pos
  have hmem_j : ((n - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have hle : ((n - j.1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Real.pi_pos]
  have hmem_i : ((n - i.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have hle : ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (((n - i.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) <
      Real.cos (((n - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
    Real.strictAntiOn_cos hmem_j hmem_i hlt_ang
  nlinarith

private lemma chebNode_mem_Icc {n : ℕ} {b : ℝ} (hb : b < 0) (k : Fin (n + 1)) :
    chebNode n b k ∈ Set.Icc b 0 := by
  dsimp only [chebNode]
  have hc := Real.cos_mem_Icc (((n - k.1 : ℕ) : ℝ) * Real.pi / (n : ℝ))
  constructor <;> nlinarith [hc.1, hc.2]

private lemma chebNode_last (n : ℕ) (b : ℝ) :
    chebNode n b ⟨n, Nat.lt_succ_self n⟩ = 0 := by
  simp [chebNode]

/-- Affine Chebyshev polynomial on `[b, 0]` (`b < 0`): `g(X) = T_n((2/(-b)) X + 1)`. -/
private noncomputable def affineCheb (n : ℕ) (b : ℝ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp (C (2 / (-b)) * X + 1)

private lemma affineCheb_natDegree {n : ℕ} {b : ℝ} (hb : b < 0) :
    (affineCheb n b).natDegree = n := by
  dsimp only [affineCheb]
  have hnb : 0 < -b := neg_pos.mpr hb
  have hne : (2 / (-b) : ℝ) ≠ 0 := by positivity
  have hL_deg := (natDegree_leadingCoeff_linear_add_one hne).1
  rw [Polynomial.natDegree_comp, hL_deg, mul_one, Polynomial.Chebyshev.natDegree_T]
  simp

private lemma affineCheb_leadingCoeff {n : ℕ} {b : ℝ} (hb : b < 0) :
    (affineCheb n b).leadingCoeff = 2 ^ (n - 1) * (2 / (-b)) ^ n := by
  dsimp only [affineCheb]
  have hnb : 0 < -b := neg_pos.mpr hb
  have hne : (2 / (-b) : ℝ) ≠ 0 := by positivity
  have ⟨hL_deg, hL_lc⟩ := natDegree_leadingCoeff_linear_add_one hne
  rw [Polynomial.leadingCoeff_comp (by omega : (C (2 / (-b)) * X + 1).natDegree ≠ 0),
    Polynomial.Chebyshev.leadingCoeff_T, Polynomial.Chebyshev.natDegree_T, hL_lc]
  simp

private lemma affineCheb_eval_chebNode {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b < 0)
    (k : Fin (n + 1)) :
    (affineCheb n b).eval (chebNode n b k) = (-1 : ℝ) ^ (n - k.1) := by
  dsimp only [affineCheb, chebNode]
  rw [Polynomial.eval_comp]
  have hlin : (C (2 / (-b)) * X + 1).eval
      ((b / 2) * (1 - Real.cos (((n - k.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))) =
      Real.cos (((n - k.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hb_ne : b ≠ 0 := hb.ne
    field_simp [hb_ne]
    ring
  rw [hlin, Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega : n ≠ 0)]
  rw [Int.cast_negOnePow_natCast]

private lemma affineCheb_abs_le_one {n : ℕ} {b : ℝ} (hb : b < 0) {x : ℝ}
    (hx : x ∈ Set.Icc b 0) :
    |(affineCheb n b).eval x| ≤ 1 := by
  dsimp only [affineCheb]
  rw [Polynomial.eval_comp]
  apply Polynomial.Chebyshev.abs_eval_T_real_le_one
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [abs_le]
  have hpos : 0 < -b := neg_pos.mpr hb
  have h1 := hx.1
  have h2 := hx.2
  constructor
  · have hdiv : -2 ≤ 2 / (-b) * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
    linarith
  · have hmul : 2 / (-b) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    linarith

private lemma affineCheb_eval_zero (n : ℕ) (b : ℝ) : (affineCheb n b).eval 0 = 1 := by
  simp [affineCheb, Polynomial.eval_comp, Polynomial.Chebyshev.T_eval_one]

private lemma affineCheb_deriv_eval_zero (n : ℕ) (b : ℝ) :
    (affineCheb n b).derivative.eval 0 = (n : ℝ) ^ 2 * (2 / (-b)) := by
  dsimp only [affineCheb]
  rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
  have hL0 : (C (2 / (-b)) * X + (1 : Polynomial ℝ)).eval 0 = 1 := by simp
  have hLd : (C (2 / (-b)) * X + (1 : Polynomial ℝ)).derivative = C (2 / (-b)) := by simp
  rw [hL0, hLd, Polynomial.eval_C, Polynomial.Chebyshev.derivative_T_eval_one]
  push_cast
  ring

/-- Chebyshev lower bound on interval width: if a monic real polynomial `f` of degree `n ≥ 1`
satisfies `|f(x)| ≤ 1` on `[-R, 0]` (`R > 0`), then `R ≤ 4`. -/
private lemma monic_bound_interval_le_four {n : ℕ} (hn : 1 ≤ n) {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n) {R : ℝ} (hR : 0 < R)
    (hf_le : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1) : R ≤ 4 := by
  by_contra hgt
  push Not at hgt
  have hnegR : -R < 0 := neg_lt_zero.mpr hR
  let g := affineCheb n (-R)
  have hg_deg : g.natDegree = n := affineCheb_natDegree hnegR
  have hg_lc : g.leadingCoeff = 2 ^ (n - 1) * (2 / R) ^ n := by
    simpa [g] using affineCheb_leadingCoeff (n := n) hnegR
  have hlc_lt : g.leadingCoeff < 1 := by
    rw [hg_lc]
    have h2R : 2 / R < 1 / 2 := by
      rw [div_lt_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]; linarith
    have hpow : (2 / R) ^ n < (1 / 2 : ℝ) ^ n :=
      pow_lt_pow_left₀ h2R (by positivity) (by omega : n ≠ 0)
    have h2pos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    have hprod : 2 ^ (n - 1) * (2 / R) ^ n < 2 ^ (n - 1) * (1 / 2 : ℝ) ^ n :=
      mul_lt_mul_of_pos_left hpow h2pos
    have hval : (2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) ^ n = 1 / 2 := by
      have hsplit : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hsplit, ← mul_assoc, ← mul_pow]
      norm_num
    linarith
  have hlc_pos : 0 < g.leadingCoeff := by rw [hg_lc]; positivity
  let H : Polynomial ℝ := g - C g.leadingCoeff * f
  have hcf_deg : (C g.leadingCoeff * f).natDegree = n := by
    rw [Polynomial.natDegree_C_mul hlc_pos.ne', hf_deg]
  have hcf_lc : (C g.leadingCoeff * f).leadingCoeff = g.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_monic.leadingCoeff, mul_one]
  have hH_deg : H.natDegree ≤ n - 1 :=
    natDegree_sub_le_pred_of_leadingCoeff_eq hn hg_deg hcf_deg hcf_lc.symm
  have hH_sign : ∀ k : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - k.1) * H.eval (chebNode n (-R) k) := by
    intro k
    have hg_val : g.eval (chebNode n (-R) k) = (-1 : ℝ) ^ (n - k.1) :=
      affineCheb_eval_chebNode hn hnegR k
    have hf_val : |f.eval (chebNode n (-R) k)| ≤ 1 := hf_le _ (chebNode_mem_Icc hnegR k)
    have hH_val : H.eval (chebNode n (-R) k) =
        (-1 : ℝ) ^ (n - k.1) - g.leadingCoeff * f.eval (chebNode n (-R) k) := by
      simp [H, hg_val]
    rw [hH_val, mul_sub, neg_one_pow_mul_self]
    have hbound : |(-1 : ℝ) ^ (n - k.1) * (g.leadingCoeff * f.eval (chebNode n (-R) k))| ≤
        g.leadingCoeff := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hlc_pos]
      nlinarith
    linarith [(abs_le.mp hbound).2]
  have hH_ne : H ≠ 0 := by
    intro h0
    have hpos := hH_sign ⟨0, Nat.zero_lt_succ n⟩
    rw [h0, Polynomial.eval_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_alt : ∀ k : Fin n,
      H.eval (chebNode n (-R) k.castSucc) * H.eval (chebNode n (-R) k.succ) < 0 := by
    intro k
    have hprod := mul_pos (hH_sign k.castSucc) (hH_sign k.succ)
    have hsub : n - k.castSucc.1 = (n - k.succ.1) + 1 := by
      change n - k.1 = n - (k.1 + 1) + 1; omega
    have hpow : (-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1) = -1 := by
      rw [hsub]; exact neg_one_pow_succ_mul _
    have hrew : ((-1 : ℝ) ^ (n - k.castSucc.1) * H.eval (chebNode n (-R) k.castSucc)) *
        ((-1 : ℝ) ^ (n - k.succ.1) * H.eval (chebNode n (-R) k.succ)) =
        -(H.eval (chebNode n (-R) k.castSucc) * H.eval (chebNode n (-R) k.succ)) := by
      calc
        _ = ((-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1)) *
              (H.eval (chebNode n (-R) k.castSucc) * H.eval (chebNode n (-R) k.succ)) := by ring
        _ = _ := by rw [hpow]; ring
    linarith
  have hle := alternating_roots_le_natDegree hH_ne (chebNode n (-R))
    (chebNode_strictMono hn hnegR) hH_alt
  omega

/-- If a real polynomial `q` of degree `d` is monic and vanishes on `d` distinct points `s`,
then `q = ∏ a ∈ s, (X - C a)`. -/
private lemma monic_eq_prod_of_roots_finset {q : Polynomial ℝ} (hq : q.Monic)
    {s : Finset ℝ} (hcard : s.card = q.natDegree) (hroots : ∀ a ∈ s, q.eval a = 0) :
    q = ∏ a ∈ s, (X - C a) := by
  have hdvd : ∀ (u : Finset ℝ) (r : Polynomial ℝ),
      (∀ b ∈ u, r.eval b = 0) → (∏ b ∈ u, (X - C b)) ∣ r := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert c u hc ihu =>
      intro r hr
      rw [Finset.prod_insert hc]
      obtain ⟨r', hr'⟩ := Polynomial.dvd_iff_isRoot.mpr (hr c (Finset.mem_insert_self _ _))
      have hru : ∀ b ∈ u, r'.eval b = 0 := by
        intro b hb
        have hbc : b ≠ c := fun h => hc (h ▸ hb)
        have hev := hr b (Finset.mem_insert_of_mem hb)
        rw [hr', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hev
        exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hbc)
      obtain ⟨w, hw⟩ := ihu r' hru
      exact ⟨w, by rw [hr', hw]; ring⟩
  obtain ⟨u, hu⟩ := hdvd s q hroots
  let p_s : Polynomial ℝ := ∏ a ∈ s, (X - C a)
  have hps_monic : p_s.Monic :=
    Polynomial.monic_prod_of_monic s _ fun a _ => Polynomial.monic_X_sub_C a
  have hps_deg : p_s.natDegree = s.card := by
    dsimp only [p_s]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hq.ne_zero hu
  have hdeg_add : q.natDegree = p_s.natDegree + u.natDegree := by
    rw [hu, Polynomial.natDegree_mul hps_monic.ne_zero hu_ne]
  have hu_deg : u.natDegree = 0 := by omega
  have hu_lc : u.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hq.leadingCoeff, Polynomial.leadingCoeff_mul, hps_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hu_one : u = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
    have h0 : u.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hu_deg] using hu_lc
    rw [h0, map_one]
  rw [hu, hu_one, mul_one]

/-- Derivative degree and leading coefficient of a monic real polynomial of degree `n ≥ 1`. -/
private lemma monic_derivative_natDegree_leadingCoeff {n : ℕ} (hn : 1 ≤ n) {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    f.derivative.natDegree = n - 1 ∧ f.derivative.leadingCoeff = (n : ℝ) := by
  have hcoeff_top : f.derivative.coeff (n - 1) = (n : ℝ) := by
    rw [Polynomial.coeff_derivative]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub]
    have htop : f.coeff n = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
    rw [htop, one_mul]
    norm_cast
  have htop_ne : f.derivative.coeff (n - 1) ≠ 0 := by
    rw [hcoeff_top]; positivity
  have hdeg_le : f.derivative.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_derivative]
    have hgt : n < k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hgt), zero_mul]
  have hdeg_ge : n - 1 ≤ f.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero htop_ne
  have hdeg_eq : f.derivative.natDegree = n - 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

/-- Product of `X + C (r i)` is monic of degree `n`. -/
private lemma prod_X_add_C_monic_deg {n : ℕ} (r : Fin n → ℝ) :
    (∏ i : Fin n, (X + C (r i))).Monic ∧ (∏ i : Fin n, (X + C (r i))).natDegree = n := by
  have hm : (∏ i : Fin n, (X + C (r i))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ => Polynomial.monic_X_add_C (r i)
  have hd : (∏ i : Fin n, (X + C (r i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (r i))]
    simp
  exact ⟨hm, hd⟩

/-- Derivative of `∏ i, (X + C (r i))` at `0` when `∏ i, r i = 1`. -/
private lemma deriv_prod_X_add_C_eval_zero {n : ℕ} (r : Fin n → ℝ)
    (hprod : ∏ i : Fin n, r i = 1) :
    (∏ i : Fin n, (X + C (r i))).derivative.eval 0 = ∑ i : Fin n, (r i)⁻¹ := by
  have hgen : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (X + C (r i))).derivative =
        ∑ i ∈ s, ∏ j ∈ s.erase i, (X + C (r j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha]
      have hda : (X + C (r a)).derivative = 1 := by simp
      rw [hda, one_mul, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
  rw [hgen Finset.univ]
  change (Polynomial.evalRingHom (0 : ℝ))
      (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (X + C (r j))) = ∑ i : Fin n, (r i)⁻¹
  rw [map_sum]
  change ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (X + C (r j))).eval 0 = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_prod]
  have hmul : r i * ∏ j ∈ Finset.univ.erase i, r j = ∏ j : Fin n, r j :=
    Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)
  rw [hprod] at hmul
  have hval : ∏ j ∈ Finset.univ.erase i, r j = (r i)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  simpa using hval

/-- Monotonicity of finite products of nonnegative real functions. -/
private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))

/-- Continuity of finite products of continuous functions `X → ℝ`. -/
private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, F i x) = fun x => F a x * ∏ i ∈ s, F i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Continuity on a set of finite sums of functions `X → ℝ`. -/
private lemma continuousOn_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (u : Set X) (F : ι → X → ℝ) (hF : ∀ i ∈ s, ContinuousOn (F i) u) :
    ContinuousOn (fun x => ∑ i ∈ s, F i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end Helpers

section RealExtremal

/-- The admissible real root-moduli set `Admissible n` obtained after circular symmetrization:
positive `r : Fin n → ℝ` with `∏ i, r i = 1` and `|∏ i, (x + r i)| ≤ 1` for all
`x ∈ [-max_i r i, 0]`. -/
private def Admissible (n : ℕ) : Set (Fin n → ℝ) :=
  {r | (∀ i, 0 < r i) ∧ (∏ i : Fin n, r i = 1) ∧
    ∀ x : ℝ, (∃ i : Fin n, -r i ≤ x) → x ≤ 0 → |∏ i : Fin n, (x + r i)| ≤ 1}

/-- Upper bound `r i ≤ 4` for every admissible tuple (`n ≥ 1`). -/
private lemma admissible_le_four {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ} (hr : r ∈ Admissible n) :
    ∀ i : Fin n, r i ≤ 4 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ r hne
  let R := r i₀
  have hR_pos : 0 < R := hr.1 i₀
  let f : Polynomial ℝ := ∏ i : Fin n, (X + C (r i))
  have ⟨hf_monic, hf_deg⟩ := prod_X_add_C_monic_deg r
  have hf_le : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1 := by
    intro x hx
    have hev : f.eval x = ∏ i : Fin n, (x + r i) := by simp [f, eval_prod]
    rw [hev]
    exact hr.2.2 x ⟨i₀, hx.1⟩ hx.2
  have hR_le : R ≤ 4 := monic_bound_interval_le_four hn hf_monic hf_deg hR_pos hf_le
  intro i
  exact le_trans (hi₀ i (Finset.mem_univ i)) hR_le

/-- Positive lower bound `(4 : ℝ)⁻¹ ^ (n - 1) ≤ r i` for every admissible tuple (`n ≥ 1`). -/
private lemma admissible_ge_inv_pow {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ} (hr : r ∈ Admissible n) :
    ∀ i : Fin n, (4 : ℝ)⁻¹ ^ (n - 1) ≤ r i := by
  intro i
  have hmul : r i * ∏ j ∈ Finset.univ.erase i, r j = 1 := by
    rw [Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i), hr.2.1]
  have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, r j :=
    Finset.prod_pos fun j _ => hr.1 j
  have hprod_le : ∏ j ∈ Finset.univ.erase i, r j ≤ (4 : ℝ) ^ (n - 1) := by
    calc
      ∏ j ∈ Finset.univ.erase i, r j
        ≤ ∏ _j ∈ Finset.univ.erase i, (4 : ℝ) :=
          finset_prod_le_prod_real (Finset.univ.erase i) r (fun _ => (4 : ℝ))
            (fun j _ => (hr.1 j).le) (fun j _ => admissible_le_four hn hr j)
      _ = (4 : ℝ) ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hri : r i = (∏ j ∈ Finset.univ.erase i, r j)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [hri, inv_pow]
  exact inv_anti₀ hprod_pos hprod_le

/-- `Admissible n` is nonempty (`r i = 1`) and compact for `n ≥ 1`. -/
private lemma admissible_nonempty_compact {n : ℕ} (hn : 1 ≤ n) :
    (Admissible n).Nonempty ∧ IsCompact (Admissible n) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => 1, fun _ => zero_lt_one, by simp, ?_⟩
    intro x ⟨_, hx1⟩ hx2
    have h01 : 0 ≤ x + 1 ∧ x + 1 ≤ 1 := ⟨by linarith, by linarith⟩
    rw [Finset.prod_const, Finset.card_fin, abs_of_nonneg (pow_nonneg h01.1 n)]
    exact pow_le_one₀ h01.1 h01.2
  · let lo : ℝ := (4 : ℝ)⁻¹ ^ (n - 1)
    have hlo_pos : 0 < lo := by positivity
    let box : Set (Fin n → ℝ) := Set.Icc (fun _ => lo) (fun _ => 4)
    have hbox_compact : IsCompact box := isCompact_Icc
    have hsub : Admissible n ⊆ box := fun r hr =>
      ⟨fun i => admissible_ge_inv_pow hn hr i, fun i => admissible_le_four hn hr i⟩
    have hclosed : IsClosed (Admissible n) := by
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let maxR : (Fin n → ℝ) → ℝ := fun r => Finset.univ.sup' hne_fin r
      have hmaxR_cont : Continuous maxR := by
        have hgen : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
            Continuous (fun r : Fin n → ℝ => s.sup' hs r) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
          | @insert a s ha ih =>
            intro hs_ins
            by_cases hs : s.Nonempty
            · have heq : (fun r : Fin n → ℝ => (insert a s).sup' hs_ins r) =
                  fun r => max (r a) (s.sup' hs r) := by
                funext r; exact Finset.sup'_insert hs r
              rw [heq]
              exact (continuous_apply a).max (ih hs)
            · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
              have heq : (fun r : Fin n → ℝ => (insert a s).sup' hs_ins r) = fun r => r a := by
                funext r; subst hse; simp
              rw [heq]
              exact continuous_apply a
        exact hgen Finset.univ hne_fin
      have hprod_cont : Continuous (fun r : Fin n → ℝ => ∏ i : Fin n, r i) :=
        continuous_finset_prod_real Finset.univ (fun (i : Fin n) (r : Fin n → ℝ) => r i)
          fun i _ => continuous_apply i
      have hset_eq : Admissible n =
          box ∩ {r | ∏ i : Fin n, r i = 1} ∩
            ⋂ t ∈ Set.Icc (0 : ℝ) 1,
              {r | |∏ i : Fin n, ((-t) * maxR r + r i)| ≤ 1} := by
        ext r
        constructor
        · intro hr
          refine ⟨⟨hsub hr, hr.2.1⟩, ?_⟩
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          intro t ht
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ r hne_fin
          have hmax_eq : maxR r = r i₀ := le_antisymm
            (Finset.sup'_le _ _ fun i hi => hi₀ i hi) (Finset.le_sup' r (Finset.mem_univ i₀))
          have hr0_pos : 0 < r i₀ := hr.1 i₀
          refine hr.2.2 ((-t) * maxR r) ⟨i₀, ?_⟩ ?_
          · rw [hmax_eq]; nlinarith [ht.2]
          · rw [hmax_eq]; nlinarith [ht.1]
        · rintro ⟨⟨hbox, hprod⟩, hI⟩
          have hr_pos : ∀ i, 0 < r i := fun i => lt_of_lt_of_le hlo_pos (hbox.1 i)
          refine ⟨hr_pos, hprod, ?_⟩
          intro x ⟨i₁, hxi₁⟩ hx0
          have hmax_pos : 0 < maxR r :=
            lt_of_lt_of_le (hr_pos i₁) (Finset.le_sup' r (Finset.mem_univ i₁))
          have hle_max : r i₁ ≤ maxR r := Finset.le_sup' r (Finset.mem_univ i₁)
          let t : ℝ := (-x) / maxR r
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
            constructor
            · exact div_nonneg (neg_nonneg.mpr hx0) hmax_pos.le
            · rw [div_le_one hmax_pos]; linarith
          have hx_eq : (-t) * maxR r = x := by
            dsimp only [t]
            field_simp [hmax_pos.ne']
          have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hI t) ht_mem
          change |∏ i : Fin n, ((-t) * maxR r + r i)| ≤ 1 at hmem
          simpa [hx_eq] using hmem
      rw [hset_eq]
      refine (isClosed_Icc.inter (isClosed_eq hprod_cont continuous_const)).inter ?_
      refine isClosed_biInter fun t _ => ?_
      refine isClosed_le ?_ continuous_const
      refine Continuous.abs (continuous_finset_prod_real Finset.univ
        (fun i r => (-t) * maxR r + r i) fun i _ => ?_)
      exact (continuous_const.mul hmaxR_cont).add (continuous_apply i)
    exact hbox_compact.of_isClosed_subset hclosed hsub

/-- Existence of a maximizer `r* ∈ Admissible n` of `r ↦ ∑ i, (r i)⁻¹` (`n ≥ 1`). -/
private lemma exists_maximizer_admissible {n : ℕ} (hn : 1 ≤ n) :
    ∃ r ∈ Admissible n, ∀ s ∈ Admissible n, ∑ i : Fin n, (s i)⁻¹ ≤ ∑ i : Fin n, (r i)⁻¹ := by
  obtain ⟨hne, hcomp⟩ := admissible_nonempty_compact hn
  have hcont : ContinuousOn (fun r : Fin n → ℝ => ∑ i : Fin n, (r i)⁻¹) (Admissible n) :=
    continuousOn_finset_sum_real Finset.univ (Admissible n) (fun i r => (r i)⁻¹) fun i _ =>
      ContinuousOn.inv₀ (continuous_apply i).continuousOn fun r hr => (hr.1 i).ne'
  obtain ⟨r, hr, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨r, hr, fun s hs => hmax hs⟩

/-- Helper 3a: given `a 0 = 0 > a 1 > ... > a m` and signs `s k ∈ {1, -1}` with `s 0 = 1`,
construct a real polynomial `q` of degree `≤ m` with `q(0) > 0` and `s k * q(a k) > 0` for all `k`.
-/
private lemma exists_sign_matching_poly {m : ℕ} (a : Fin (m + 1) → ℝ) (ha_anti : StrictAnti a)
    (ha0 : a 0 = 0) (s : Fin (m + 1) → ℝ) (hs0 : s 0 = 1) (hs_abs : ∀ k, |s k| = 1) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ m ∧ 0 < q.eval 0 ∧
      ∀ k : Fin (m + 1), 0 < s k * q.eval (a k) := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter (fun k => s k.castSucc * s k.succ < 0)
  let mid : Fin m → ℝ := fun k => (a k.castSucc + a k.succ) / 2
  let q : Polynomial ℝ := ∏ k ∈ J, (X - C (mid k))
  have hq_deg : q.natDegree ≤ m := by
    dsimp only [q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hq0_pos : 0 < q.eval (a 0) := by
    dsimp only [q]
    rw [eval_prod]
    refine Finset.prod_pos fun k _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mid]
    have h1 : a k.castSucc ≤ a 0 := ha_anti.antitone (Fin.zero_le _)
    have h2 : a k.succ < a k.castSucc := ha_anti Fin.castSucc_lt_succ
    linarith
  have hsq_pos : ∀ k : Fin (m + 1), 0 < s k * q.eval (a k) := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hs0, one_mul]; exact hq0_pos
    | succ j ih =>
      have hfac_sign : ∀ i ∈ J,
          (if i = j then (a j.castSucc - mid i) * (a j.succ - mid i) < 0
           else 0 < (a j.castSucc - mid i) * (a j.succ - mid i)) := by
        intro i _
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, mid]
          have hlt : a i.succ < a i.castSucc := ha_anti Fin.castSucc_lt_succ
          exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
        · simp only [hij, ↓reduceIte, mid]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h1 : a j.castSucc ≤ a i.succ := ha_anti.antitone (by
              change i.1 + 1 ≤ j.1; exact hlt)
            have h2 : a j.succ < a j.castSucc := ha_anti Fin.castSucc_lt_succ
            have h3 : a i.succ < a i.castSucc := ha_anti Fin.castSucc_lt_succ
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · have h1 : a i.castSucc ≤ a j.succ := ha_anti.antitone (by
              change j.1 + 1 ≤ i.1; exact hgt)
            have h2 : a j.succ < a j.castSucc := ha_anti Fin.castSucc_lt_succ
            have h3 : a i.succ < a i.castSucc := ha_anti Fin.castSucc_lt_succ
            exact mul_pos (by linarith) (by linarith)
      have hprod_eq : q.eval (a j.castSucc) * q.eval (a j.succ) =
          ∏ i ∈ J, ((a j.castSucc - mid i) * (a j.succ - mid i)) := by
        dsimp only [q]
        simp only [eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          ← Finset.prod_mul_distrib]
      have hprod_sign :
          0 < (s j.castSucc * s j.succ) * (q.eval (a j.castSucc) * q.eval (a j.succ)) := by
        rw [hprod_eq]
        by_cases hjJ : j ∈ J
        · have hs_neg : s j.castSucc * s j.succ < 0 := (Finset.mem_filter.mp hjJ).2
          rw [← Finset.mul_prod_erase J _ hjJ]
          have hjj : (a j.castSucc - mid j) * (a j.succ - mid j) < 0 := by
            simpa using hfac_sign j hjJ
          have herase_pos : 0 < ∏ i ∈ J.erase j,
              ((a j.castSucc - mid i) * (a j.succ - mid i)) := by
            refine Finset.prod_pos fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            have hiJ : i ∈ J := (Finset.mem_erase.mp hi).2
            simpa [hne] using hfac_sign i hiJ
          exact mul_pos_of_neg_of_neg hs_neg (mul_neg_of_neg_of_pos hjj herase_pos)
        · have hs_nonneg : 0 ≤ s j.castSucc * s j.succ := by
            by_contra hlt; push Not at hlt
            exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          have hs_ne : s j.castSucc * s j.succ ≠ 0 := by
            have h1 : s j.castSucc ≠ 0 := fun h0 => by
              have := hs_abs j.castSucc; rw [h0, abs_zero] at this; linarith
            have h2 : s j.succ ≠ 0 := fun h0 => by
              have := hs_abs j.succ; rw [h0, abs_zero] at this; linarith
            exact mul_ne_zero h1 h2
          have hs_pos : 0 < s j.castSucc * s j.succ := lt_of_le_of_ne hs_nonneg hs_ne.symm
          have hrest_pos : 0 < ∏ i ∈ J, ((a j.castSucc - mid i) * (a j.succ - mid i)) := by
            refine Finset.prod_pos fun i hi => ?_
            have hne : i ≠ j := fun h => hjJ (h ▸ hi)
            simpa [hne] using hfac_sign i hi
          exact mul_pos hs_pos hrest_pos
      have hre : 0 < (s j.castSucc * q.eval (a j.castSucc)) * (s j.succ * q.eval (a j.succ)) := by
        linarith
      nlinarith
  exact ⟨q, hq_deg, ha0 ▸ hq0_pos, hsq_pos⟩

/-- Helper 3b: real-interval bound `|(f + ε X q)(x)| ≤ 1` on `[-R, 0]` for all sufficiently small
`ε > 0`. -/
private lemma perturbed_poly_real_bound {m : ℕ} {f q : Polynomial ℝ} {R : ℝ} (hR : 0 < R)
    (hf0 : f.eval 0 = 1) (hf_negR : f.eval (-R) = 0) (hfd0_pos : 0 < f.derivative.eval 0)
    (hf_le : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1)
    (a : Fin m → ℝ) (ha_mem : ∀ k, -R < a k ∧ a k < 0)
    (ha_ext : ∀ k, |f.eval (a k)| = 1)
    (ha_cover : ∀ x ∈ Set.Ioo (-R) 0, f.derivative.eval x = 0 → |f.eval x| = 1 →
      ∃ k : Fin m, a k = x)
    (hq_sign : ∀ k : Fin m, 0 < f.eval (a k) * q.eval (a k)) :
    ∃ ε_r > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε_r →
      ∀ x ∈ Set.Icc (-R) 0, |(f + C ε * (X * q)).eval x| ≤ 1 := by
  let Xq : Polynomial ℝ := X * q
  have hIcc_ne : (Set.Icc (-R) 0).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne Xq.continuous.abs.continuousOn
  let M₀ : ℝ := |Xq.eval x₀| + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀ : ∀ x ∈ Set.Icc (-R) 0, |Xq.eval x| ≤ M₀ := fun x hx =>
    le_trans (hx₀ hx) (by dsimp [M₀]; linarith)
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    Xq.derivative.continuous.abs.continuousOn
  let M₁ : ℝ := |Xq.derivative.eval x₁| + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₁ : ∀ x ∈ Set.Icc (-R) 0, |Xq.derivative.eval x| ≤ M₁ := fun x hx =>
    le_trans (hx₁ hx) (by dsimp [M₁]; linarith)
  -- Region 1: `[-δ₀, 0]` where `f'(x) ≥ f'(0)/2` and `f(x) ≥ 0`.
  have hreg0 : ∃ δ₀ > 0, ∀ x ∈ Set.Icc (-δ₀) 0,
      f.derivative.eval 0 / 2 ≤ f.derivative.eval x ∧ 0 ≤ f.eval x := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), f.derivative.eval 0 / 2 < f.derivative.eval x :=
      f.derivative.continuous.continuousAt.eventually
        (Ioi_mem_nhds (by change f.derivative.eval 0 / 2 < f.derivative.eval 0; linarith))
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f.eval x :=
      f.continuous.continuousAt.eventually
        (Ioi_mem_nhds (by change (0 : ℝ) < f.eval 0; rw [hf0]; norm_num))
    rw [Metric.eventually_nhds_iff] at h1 h2
    obtain ⟨d1, hd1, h1⟩ := h1
    obtain ⟨d2, hd2, h2⟩ := h2
    refine ⟨min d1 d2 / 2, by positivity, fun x hx => ?_⟩
    have hdist : dist x 0 < min d1 d2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hx.2]
      linarith [hx.1, lt_min hd1 hd2]
    exact ⟨(h1 (lt_of_lt_of_le hdist (min_le_left _ _))).le,
      (h2 (lt_of_lt_of_le hdist (min_le_right _ _))).le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hreg0
  -- Region 2: open balls around each `a k`.
  have hregk : ∀ k : Fin m, ∃ δ > 0, ∀ x ∈ Metric.ball (a k) δ,
      0 ≤ f.eval (a k) * f.eval x ∧ f.eval (a k) * Xq.eval x ≤ 0 := by
    intro k
    have hfk_pos : 0 < f.eval (a k) * f.eval (a k) := by
      rw [← sq, ← sq_abs, ha_ext k]; norm_num
    have hXqk_neg : f.eval (a k) * Xq.eval (a k) < 0 := by
      have hev : f.eval (a k) * Xq.eval (a k) = a k * (f.eval (a k) * q.eval (a k)) := by
        simp [Xq]; ring
      rw [hev]
      exact mul_neg_of_neg_of_pos (ha_mem k).2 (hq_sign k)
    have h1 : ∀ᶠ x in 𝓝 (a k), 0 < f.eval (a k) * f.eval x :=
      (continuous_const.mul f.continuous).continuousAt.eventually (Ioi_mem_nhds hfk_pos)
    have h2 : ∀ᶠ x in 𝓝 (a k), f.eval (a k) * Xq.eval x < 0 :=
      (continuous_const.mul Xq.continuous).continuousAt.eventually (Iio_mem_nhds hXqk_neg)
    rw [Metric.eventually_nhds_iff] at h1 h2
    obtain ⟨d1, hd1, h1⟩ := h1
    obtain ⟨d2, hd2, h2⟩ := h2
    refine ⟨min d1 d2, lt_min hd1 hd2, fun x hx => ?_⟩
    rw [Metric.mem_ball] at hx
    exact ⟨(h1 (lt_of_lt_of_le hx (min_le_left _ _))).le,
      (h2 (lt_of_lt_of_le hx (min_le_right _ _))).le⟩
  choose δk hδk_pos hδk using hregk
  -- Region 3: compact remainder `K = [-R, 0] \ (Ioi (-δ₀) ∪ ⋃ k, ball (a k) (δk k))`.
  let U_open : Set ℝ := Set.Ioi (-δ₀) ∪ ⋃ k : Fin m, Metric.ball (a k) (δk k)
  have hU_open : IsOpen U_open := isOpen_Ioi.union (isOpen_iUnion fun _ => Metric.isOpen_ball)
  let K : Set ℝ := Set.Icc (-R) 0 \ U_open
  have hK_compact : IsCompact K := isCompact_Icc.diff hU_open
  have hK_lt_one : ∀ x ∈ K, |f.eval x| < 1 := by
    intro x hx
    refine lt_of_le_of_ne (hf_le x hx.1) fun heq1 => ?_
    have hx_lt0 : x < 0 := by
      have : ¬ (-δ₀ < x) := fun h => hx.2 (Or.inl h)
      linarith
    have hx_gtR : -R < x := lt_of_le_of_ne hx.1.1 fun hEq => by
      rw [← hEq, hf_negR, abs_zero] at heq1; norm_num at heq1
    have hnhds : Set.Icc (-R) 0 ∈ 𝓝 x := Icc_mem_nhds hx_gtR hx_lt0
    have hderiv0 : f.derivative.eval x = 0 := by
      have hhas : HasDerivAt (fun y => f.eval y) (f.derivative.eval x) x := f.hasDerivAt x
      rcases eq_or_eq_neg_of_abs_eq heq1 with hf1 | hfm1
      · have hloc : IsLocalMax (fun y => f.eval y) x := by
          filter_upwards [hnhds] with y hy
          rw [hf1]; exact (abs_le.mp (hf_le y hy)).2
        rw [← hhas.deriv]; exact hloc.deriv_eq_zero
      · have hloc : IsLocalMin (fun y => f.eval y) x := by
          filter_upwards [hnhds] with y hy
          rw [hfm1]; exact (abs_le.mp (hf_le y hy)).1
        rw [← hhas.deriv]; exact hloc.deriv_eq_zero
    obtain ⟨k, hk⟩ := ha_cover x ⟨hx_gtR, hx_lt0⟩ hderiv0 heq1
    have hmem_ball : x ∈ Metric.ball (a k) (δk k) := by
      rw [← hk]; exact Metric.mem_ball_self (hδk_pos k)
    exact hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨k, hmem_ball⟩))
  have hK_gap : ∃ ρ < 1, ∀ x ∈ K, |f.eval x| ≤ ρ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, hy₀K, hy₀max⟩ := hK_compact.exists_isMaxOn hKne f.continuous.abs.continuousOn
      exact ⟨|f.eval y₀|, hK_lt_one y₀ hy₀K, fun x hx => hy₀max hx⟩
    · exact ⟨0, zero_lt_one, fun x hx => (hKne ⟨x, hx⟩).elim⟩
  obtain ⟨ρ, hρ_lt, hK_le⟩ := hK_gap
  let ε_r : ℝ := min (f.derivative.eval 0 / (4 * M₁)) (min (1 / (2 * M₀)) ((1 - ρ) / (2 * M₀)))
  have hε_r_pos : 0 < ε_r :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  refine ⟨ε_r, hε_r_pos, fun ε hε_pos hε_le x hx => ?_⟩
  let P : Polynomial ℝ := f + C ε * Xq
  have hε_M1 : ε * M₁ ≤ f.derivative.eval 0 / 4 := by
    have hle : ε ≤ f.derivative.eval 0 / (4 * M₁) := le_trans hε_le (min_le_left _ _)
    calc
      ε * M₁ ≤ (f.derivative.eval 0 / (4 * M₁)) * M₁ := mul_le_mul_of_nonneg_right hle hM₁_pos.le
      _ = f.derivative.eval 0 / 4 := by field_simp [hM₁_pos.ne']
  have hε_M0_1 : ε * M₀ ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * M₀) := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc
      ε * M₀ ≤ (1 / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right hle hM₀_pos.le
      _ = 1 / 2 := by field_simp [hM₀_pos.ne']
  have hε_M0_ρ : ε * M₀ ≤ (1 - ρ) / 2 := by
    have hle : ε ≤ (1 - ρ) / (2 * M₀) :=
      le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
    calc
      ε * M₀ ≤ ((1 - ρ) / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right hle hM₀_pos.le
      _ = (1 - ρ) / 2 := by field_simp [hM₀_pos.ne']
  by_cases h1 : -δ₀ < x
  · have hP0 : P.eval 0 = 1 := by simp [P, Xq, hf0]
    have hP_mono : MonotoneOn (fun y => P.eval y) (Set.Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0) P.continuous.continuousOn
        P.differentiable.differentiableOn fun y hy => ?_
      rw [interior_Icc] at hy
      have hy_Icc : y ∈ Set.Icc (-R) 0 := ⟨le_trans hx.1 hy.1.le, hy.2.le⟩
      have hy_δ : y ∈ Set.Icc (-δ₀) 0 := ⟨by linarith [hy.1], hy.2.le⟩
      rw [P.deriv]
      have hPdy : P.derivative.eval y = f.derivative.eval y + ε * Xq.derivative.eval y := by
        simp [P]
      rw [hPdy]
      have hfd_ge := (hδ₀ y hy_δ).1
      have hterm : -(ε * M₁) ≤ ε * Xq.derivative.eval y := by
        nlinarith [(abs_le.mp (hM₁ y hy_Icc)).1]
      linarith
    have hP_le1 : P.eval x ≤ 1 := by
      rw [← hP0]
      exact hP_mono (Set.left_mem_Icc.mpr hx.2) (Set.right_mem_Icc.mpr hx.2) hx.2
    have hP_ge_neg1 : -1 ≤ P.eval x := by
      have hf_ge0 := (hδ₀ x ⟨h1.le, hx.2⟩).2
      have hPx : P.eval x = f.eval x + ε * Xq.eval x := by simp [P]
      rw [hPx]
      nlinarith [(abs_le.mp (hM₀ x hx)).1]
    exact abs_le.mpr ⟨hP_ge_neg1, hP_le1⟩
  · by_cases h2 : ∃ k : Fin m, x ∈ Metric.ball (a k) (δk k)
    · obtain ⟨k, hkx⟩ := h2
      have ⟨hf_s_ge, hXq_s_le⟩ := hδk k x hkx
      let sk : ℝ := f.eval (a k)
      have hsk_abs : |sk| = 1 := ha_ext k
      have hPx : sk * P.eval x = sk * f.eval x + ε * (sk * Xq.eval x) := by simp [P]; ring
      have hf_s_le1 : sk * f.eval x ≤ 1 := by
        have habs : |sk * f.eval x| ≤ 1 := by
          rw [abs_mul, hsk_abs, one_mul]; exact hf_le x hx
        exact (abs_le.mp habs).2
      have hXq_s_ge : -M₀ ≤ sk * Xq.eval x := by
        have habs : |sk * Xq.eval x| ≤ M₀ := by
          rw [abs_mul, hsk_abs, one_mul]; exact hM₀ x hx
        exact (abs_le.mp habs).1
      have hupper : sk * P.eval x ≤ 1 := by
        rw [hPx]
        have : ε * (sk * Xq.eval x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hXq_s_le
        linarith
      have hlower : -1 ≤ sk * P.eval x := by rw [hPx]; nlinarith
      have habs_sP : |sk * P.eval x| ≤ 1 := abs_le.mpr ⟨hlower, hupper⟩
      rwa [abs_mul, hsk_abs, one_mul] at habs_sP
    · have hxK : x ∈ K := by
        refine ⟨hx, ?_⟩
        rintro (h1' | h2')
        · exact h1 h1'
        · exact h2 (Set.mem_iUnion.mp h2')
      have hPx : P.eval x = f.eval x + ε * Xq.eval x := by simp [P]
      rw [hPx]
      have hε_x : ε * |Xq.eval x| ≤ ε * M₀ := mul_le_mul_of_nonneg_left (hM₀ x hx) hε_pos.le
      calc
        |f.eval x + ε * Xq.eval x| ≤ |f.eval x| + |ε * Xq.eval x| := abs_add_le _ _
        _ = |f.eval x| + ε * |Xq.eval x| := by rw [abs_mul, abs_of_pos hε_pos]
        _ ≤ ρ + ε * M₀ := by linarith [hK_le x hxK]
        _ ≤ 1 := by linarith

/-- Helper 3c: complex root localization — for `f = ∏ i, (X + C (r i))` (`n ≥ 2`) and `Xq` of
degree `≤ n - 1`, there exist `δc > 0` and `ε_c > 0` such that for all `0 < ε ≤ ε_c`, every complex
root of `(f + C ε * Xq).map (algebraMap ℝ ℂ)` lies in `⋃ i, ball (-r i : ℂ) δc`, on which the
polynomial has norm `≤ 1`. -/
private lemma perturbed_poly_complex_roots_in_balls {n : ℕ} (hn : 2 ≤ n)
    (r : Fin n → ℝ) (hr_pos : ∀ i, 0 < r i) {R : ℝ} (hR_ge : ∀ i, r i ≤ R)
    (Xq : Polynomial ℝ) (hXq_deg : Xq.natDegree ≤ n - 1) :
    ∃ δc > 0, ∃ ε_c > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε_c →
      (∀ i : Fin n, ∀ z ∈ Metric.ball (-(r i : ℂ)) δc,
        ‖((∏ j : Fin n, (X + C (r j))) + C ε * Xq).map (algebraMap ℝ ℂ) |>.eval z‖ ≤ 1) ∧
      (∀ ζ : ℂ, (((∏ j : Fin n, (X + C (r j))) + C ε * Xq).map (algebraMap ℝ ℂ)).eval ζ = 0 →
        ∃ i : Fin n, ζ ∈ Metric.ball (-(r i : ℂ)) δc) := by
  have hn1 : 1 ≤ n := by omega
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
  let f : Polynomial ℝ := ∏ j : Fin n, (X + C (r j))
  let fC : Polynomial ℂ := f.map (algebraMap ℝ ℂ)
  let XqC : Polynomial ℂ := Xq.map (algebraMap ℝ ℂ)
  have hfC_eval : ∀ z : ℂ, fC.eval z = ∏ j : Fin n, (z + (r j : ℂ)) := by
    intro z
    simp [fC, f, Polynomial.map_prod, eval_prod]
  have hR_pos : 0 < R := lt_of_lt_of_le (hr_pos ⟨0, hn1⟩) (hR_ge ⟨0, hn1⟩)
  -- Choose `δc > 0` so `‖fC z‖ ≤ 1/2` on every `ball (-(r i : ℂ)) δc`.
  have hδc_ex : ∃ δc > 0, ∀ i : Fin n, ∀ z ∈ Metric.ball (-(r i : ℂ)) δc,
      ‖fC.eval z‖ ≤ 1 / 2 := by
    have hper : ∀ i : Fin n, ∃ δ > 0, ∀ z ∈ Metric.ball (-(r i : ℂ)) δ,
        ‖fC.eval z‖ ≤ 1 / 2 := by
      intro i
      have h0 : fC.eval (-(r i : ℂ)) = 0 := by
        rw [hfC_eval]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
      have hev : ∀ᶠ z in 𝓝 (-(r i : ℂ)), ‖fC.eval z‖ < 1 / 2 :=
        fC.continuous.norm.continuousAt.eventually
          (Iio_mem_nhds (by change ‖fC.eval (-(r i : ℂ))‖ < 1 / 2; rw [h0, norm_zero]; norm_num))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hspec⟩ := hev
      exact ⟨δ, hδ, fun z hz => (hspec hz).le⟩
    choose δi hδi_pos hδi using hper
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ δi hne_fin
    refine ⟨δi i₀, hδi_pos i₀, fun i z hz => hδi i z ?_⟩
    exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (hi₀ i (Finset.mem_univ i))
  obtain ⟨δc, hδc_pos, hδc⟩ := hδc_ex
  -- Global polynomial growth bound `‖XqC z‖ ≤ Cp * (1 + ‖z‖^(n - 1))`.
  let Cp : ℝ := (∑ k ∈ Finset.range n, ‖XqC.coeff k‖) + 1
  have hCp_pos : 0 < Cp := by positivity
  have hXqC_le : ∀ z : ℂ, ‖XqC.eval z‖ ≤ Cp * (1 + ‖z‖ ^ (n - 1)) := by
    intro z
    have hdeg_lt : XqC.natDegree < n := by
      have : XqC.natDegree ≤ Xq.natDegree := Polynomial.natDegree_map_le
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    calc
      ‖∑ k ∈ Finset.range n, XqC.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖XqC.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖XqC.coeff k‖ * ‖z‖ ^ k :=
          Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range n, ‖XqC.coeff k‖ * (1 + ‖z‖ ^ (n - 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
          have hpow : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (n - 1) := by
            by_cases hz1 : ‖z‖ ≤ 1
            · have h1 := pow_le_one₀ (norm_nonneg z) hz1 (n := k)
              have h2 := pow_nonneg (norm_nonneg z) (n - 1)
              linarith
            · push Not at hz1
              have hmono : ‖z‖ ^ k ≤ ‖z‖ ^ (n - 1) := pow_le_pow_right₀ hz1.le hk_le
              linarith
          exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖XqC.coeff k‖) * (1 + ‖z‖ ^ (n - 1)) := by rw [← Finset.sum_mul]
      _ ≤ Cp * (1 + ‖z‖ ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right (by dsimp [Cp]; linarith) (by positivity)
  let B_rad : ℝ := max (2 * R + 2) (max 1 (2 ^ (n + 1) * Cp + 1))
  have hB_ge_2R : 2 * R + 2 ≤ B_rad := le_max_left _ _
  have hB_ge_1 : 1 ≤ B_rad := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_ge_Cp : 2 ^ (n + 1) * Cp + 1 ≤ B_rad := le_trans (le_max_right _ _) (le_max_right _ _)
  let R_cap : ℝ := max B_rad (R + δc)
  let M_C : ℝ := Cp * (1 + R_cap ^ (n - 1)) + 1
  have hM_C_pos : 0 < M_C := by positivity
  have hXqC_on_cap : ∀ z : ℂ, ‖z‖ ≤ R_cap → ‖XqC.eval z‖ ≤ M_C := fun z hz => by
    have hpow : ‖z‖ ^ (n - 1) ≤ R_cap ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg z) hz (n - 1)
    have hle := hXqC_le z
    have : Cp * (1 + ‖z‖ ^ (n - 1)) ≤ Cp * (1 + R_cap ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCp_pos.le
    dsimp only [M_C]
    linarith
  let ε_c : ℝ := min (1 / (2 * M_C)) (min (δc ^ n / (2 * M_C)) (1 / 4))
  have hε_c_pos : 0 < ε_c := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  refine ⟨δc, hδc_pos, ε_c, hε_c_pos, fun ε hε_pos hε_le => ?_⟩
  have hε_MC_half : ε * M_C ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * M_C) := le_trans hε_le (min_le_left _ _)
    calc
      ε * M_C ≤ (1 / (2 * M_C)) * M_C := mul_le_mul_of_nonneg_right hle hM_C_pos.le
      _ = 1 / 2 := by field_simp [hM_C_pos.ne']
  have hε_MC_δ : ε * M_C ≤ δc ^ n / 2 := by
    have hle : ε ≤ δc ^ n / (2 * M_C) :=
      le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
    calc
      ε * M_C ≤ (δc ^ n / (2 * M_C)) * M_C := mul_le_mul_of_nonneg_right hle hM_C_pos.le
      _ = δc ^ n / 2 := by field_simp [hM_C_pos.ne']
  have hε_quarter : ε ≤ 1 / 4 := le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hPC_eval : ∀ z : ℂ,
      ((f + C ε * Xq).map (algebraMap ℝ ℂ)).eval z = fC.eval z + (ε : ℂ) * XqC.eval z := by
    intro z
    simp [fC, XqC, Polynomial.eval_map]
  constructor
  · intro i z hz
    have hnorm_z : ‖z‖ ≤ R_cap := by
      have hdist : ‖z - (-(r i : ℂ))‖ < δc := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have htri : ‖z‖ ≤ ‖-(r i : ℂ)‖ + ‖z - (-(r i : ℂ))‖ := by
        simpa using norm_add_le (-(r i : ℂ)) (z - (-(r i : ℂ)))
      have hri_le : ‖-(r i : ℂ)‖ ≤ R := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos i)]
        exact hR_ge i
      exact le_trans (by linarith) (le_max_right B_rad (R + δc))
    change ‖((f + C ε * Xq).map (algebraMap ℝ ℂ)).eval z‖ ≤ 1
    rw [hPC_eval]
    calc
      ‖fC.eval z + (ε : ℂ) * XqC.eval z‖
        ≤ ‖fC.eval z‖ + ‖(ε : ℂ) * XqC.eval z‖ := norm_add_le _ _
      _ = ‖fC.eval z‖ + ε * ‖XqC.eval z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      _ ≤ 1 / 2 + ε * M_C := by
          linarith [hδc i z hz, mul_le_mul_of_nonneg_left (hXqC_on_cap z hnorm_z) hε_pos.le]
      _ ≤ 1 := by linarith
  · intro ζ hζ
    by_contra hnot
    push Not at hnot
    have hfc_eq : ‖fC.eval ζ‖ = ε * ‖XqC.eval ζ‖ := by
      have h0 : fC.eval ζ = -((ε : ℂ) * XqC.eval ζ) := by
        have := hPC_eval ζ
        change ((f + C ε * Xq).map (algebraMap ℝ ℂ)).eval ζ = 0 at hζ
        rw [hζ] at this
        linear_combination -this
      rw [h0, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    by_cases hbig : B_rad ≤ ‖ζ‖
    · have hfac_ge : ∀ i : Fin n, ‖ζ‖ / 2 ≤ ‖ζ + (r i : ℂ)‖ := fun i => by
        have hri_le : ‖(r i : ℂ)‖ ≤ R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos i)]
          exact hR_ge i
        have hrev : ‖ζ‖ - ‖(r i : ℂ)‖ ≤ ‖ζ + (r i : ℂ)‖ := by
          simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le ζ (-(r i : ℂ))
        linarith
      have hf_ge : (‖ζ‖ / 2) ^ n ≤ ‖fC.eval ζ‖ := by
        rw [hfC_eval, norm_prod]
        calc
          (‖ζ‖ / 2) ^ n = ∏ _i : Fin n, (‖ζ‖ / 2) := by rw [Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ i : Fin n, ‖ζ + (r i : ℂ)‖ :=
            finset_prod_le_prod_real Finset.univ (fun _ => ‖ζ‖ / 2)
              (fun i => ‖ζ + (r i : ℂ)‖) (fun _ _ => by positivity) (fun i _ => hfac_ge i)
      have hζ_ge1 : 1 ≤ ‖ζ‖ := le_trans hB_ge_1 hbig
      have hpow_ge1 : 1 ≤ ‖ζ‖ ^ (n - 1) := one_le_pow₀ hζ_ge1
      have hXq_ub : ε * ‖XqC.eval ζ‖ ≤ (1 / 2) * Cp * ‖ζ‖ ^ (n - 1) := by
        have h1 := hXqC_le ζ
        have h2 : 1 + ‖ζ‖ ^ (n - 1) ≤ 2 * ‖ζ‖ ^ (n - 1) := by linarith
        have h3 : ‖XqC.eval ζ‖ ≤ 2 * Cp * ‖ζ‖ ^ (n - 1) := by nlinarith
        have hnn : 0 ≤ 2 * Cp * ‖ζ‖ ^ (n - 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hε_quarter hnn]
      have hsplit : (‖ζ‖ / 2) ^ n = (‖ζ‖ / 2 ^ n) * ‖ζ‖ ^ (n - 1) := by
        rw [div_pow]
        have hpn : ‖ζ‖ ^ n = ‖ζ‖ * ‖ζ‖ ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpn]; ring
      have hstrict : (1 / 2) * Cp < ‖ζ‖ / 2 ^ n := by
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [lt_div_iff₀ h2n_pos]
        have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
        have hle1 : (1 / 2) * Cp * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) * Cp := by
          rw [hpow2]; nlinarith [hCp_pos, h2n_pos]
        linarith
      have hpow_pos : 0 < ‖ζ‖ ^ (n - 1) := by positivity
      have : (1 / 2) * Cp * ‖ζ‖ ^ (n - 1) < (‖ζ‖ / 2) ^ n := by
        rw [hsplit]
        exact mul_lt_mul_of_pos_right hstrict hpow_pos
      linarith
    · push Not at hbig
      have hfac_ge : ∀ i : Fin n, δc ≤ ‖ζ + (r i : ℂ)‖ := fun i => by
        have hni := hnot i
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt] at hni
        exact hni
      have hf_ge : δc ^ n ≤ ‖fC.eval ζ‖ := by
        rw [hfC_eval, norm_prod]
        calc
          δc ^ n = ∏ _i : Fin n, δc := by rw [Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ i : Fin n, ‖ζ + (r i : ℂ)‖ :=
            finset_prod_le_prod_real Finset.univ (fun _ => δc)
              (fun i => ‖ζ + (r i : ℂ)‖) (fun _ _ => hδc_pos.le) (fun i _ => hfac_ge i)
      have hXq_ub : ε * ‖XqC.eval ζ‖ ≤ δc ^ n / 2 := by
        have hle_cap : ‖ζ‖ ≤ R_cap := le_trans hbig.le (le_max_left _ _)
        have := mul_le_mul_of_nonneg_left (hXqC_on_cap ζ hle_cap) hε_pos.le
        linarith
      have hδn_pos : 0 < δc ^ n := by positivity
      linarith

/-- Step 3 (Erëmenko–Lempert variational perturbation): for a maximizer `r* ∈ Admissible n`
(`n ≥ 2`), the polynomial `f = ∏ i, (X + C (r* i))` has `n - 1` distinct critical points
in `(-max_i r* i, 0)` where `|f(c)| = 1`. -/
private lemma maximizer_has_n_sub_one_extreme_crit {n : ℕ} (hn : 2 ≤ n)
    {r : Fin n → ℝ} (hr : r ∈ Admissible n)
    (hmax : ∀ s ∈ Admissible n, ∑ i : Fin n, (s i)⁻¹ ≤ ∑ i : Fin n, (r i)⁻¹) :
    ∃ S : Finset ℝ, S.card = n - 1 ∧
      ∀ c ∈ S, (∃ i : Fin n, -r i < c) ∧ c < 0 ∧
        (∏ i : Fin n, (X + C (r i))).derivative.eval c = 0 ∧
        |(∏ i : Fin n, (X + C (r i))).eval c| = 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  let f : Polynomial ℝ := ∏ i : Fin n, (X + C (r i))
  have ⟨hf_monic, hf_deg⟩ := prod_X_add_C_monic_deg r
  have ⟨hfd_deg, hfd_lc⟩ := monic_derivative_natDegree_leadingCoeff hn1 hf_monic hf_deg
  have hfd_ne : f.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hfd_lc
    have : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ r hne_fin
  let R : ℝ := r i_max
  have hR_pos : 0 < R := hr.1 i_max
  have hf_le_Icc : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1 := fun x hx => by
    have hev : f.eval x = ∏ i : Fin n, (x + r i) := by simp [f, eval_prod]
    rw [hev]; exact hr.2.2 x ⟨i_max, hx.1⟩ hx.2
  have hf0 : f.eval 0 = 1 := by simp [f, eval_prod, hr.2.1]
  have hf_negR : f.eval (-R) = 0 := by
    simp only [f, eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i_max) (by simp [R])
  have hfd0 : f.derivative.eval 0 = ∑ i : Fin n, (r i)⁻¹ :=
    deriv_prod_X_add_C_eval_zero r hr.2.1
  have hfd0_pos : 0 < f.derivative.eval 0 := by
    rw [hfd0]; exact Finset.sum_pos (fun i _ => inv_pos.mpr (hr.1 i)) hne_fin
  let S : Finset ℝ :=
    f.derivative.roots.toFinset.filter (fun c => -R < c ∧ c < 0 ∧ |f.eval c| = 1)
  have hS_spec : ∀ c ∈ S, (∃ i : Fin n, -r i < c) ∧ c < 0 ∧
      f.derivative.eval c = 0 ∧ |f.eval c| = 1 := by
    intro c hc
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hfd_ne,
      Polynomial.IsRoot] at hc
    exact ⟨⟨i_max, hc.2.1⟩, hc.2.2.1, hc.1, hc.2.2.2⟩
  have hS_card_le : S.card ≤ n - 1 := by
    calc
      S.card ≤ f.derivative.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ f.derivative.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.derivative.natDegree := Polynomial.card_roots' _
      _ = n - 1 := hfd_deg
  by_cases hcard_eq : S.card = n - 1
  · exact ⟨S, hcard_eq, hS_spec⟩
  exfalso
  set m : ℕ := S.card
  have hm_le : m ≤ n - 2 := by omega
  have h0_notMem : (0 : ℝ) ∉ S := fun h => lt_irrefl 0 (hS_spec 0 h).2.1
  let S0 : Finset ℝ := insert 0 S
  have hS0_card : S0.card = m + 1 := Finset.card_insert_of_notMem h0_notMem
  let emb := S0.orderEmbOfFin hS0_card
  let a : Fin (m + 1) → ℝ := fun k => emb ⟨m - k.1, by omega⟩
  have ha_anti : StrictAnti a := fun i j hij =>
    emb.strictMono (by change m - j.1 < m - i.1; omega)
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ S0 := fun k => Finset.orderEmbOfFin_mem S0 hS0_card _
  have ha0 : a 0 = 0 := by
    have hle0 : ∀ x ∈ S0, x ≤ 0 := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact (hS_spec x hxS).2.1.le
    have hmem_range : (0 : ℝ) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 S
    obtain ⟨idx, hidx⟩ := hmem_range
    have hge : 0 ≤ a 0 := by
      have hle_idx : idx ≤ ⟨m - (0 : Fin (m + 1)).1, by omega⟩ := by
        change idx.1 ≤ m - 0; omega
      simpa [a, hidx] using emb.monotone hle_idx
    exact le_antisymm (hle0 _ (ha_mem 0)) hge
  have ha_pos_in_S : ∀ k : Fin m, a k.succ ∈ S := fun k => by
    have hlt : a k.succ < 0 := ha0 ▸ ha_anti (by change 0 < k.1 + 1; omega)
    rcases Finset.mem_insert.mp (ha_mem k.succ) with h0 | hS
    · linarith
    · exact hS
  have hS_in_a : ∀ c ∈ S, ∃ k : Fin m, a k.succ = c := by
    intro c hc
    have hmem_range : c ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hc
    obtain ⟨idx, hidx⟩ := hmem_range
    have hidx_lt : idx.1 < m := by
      have hidx_bound : idx.1 < m + 1 := idx.2
      by_contra hge
      have heq : idx = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change idx.1 = m; omega)
      have hc0 : c = 0 := by
        calc
          c = emb idx := hidx.symm
          _ = a 0 := by simp [a, heq]
          _ = 0 := ha0
      exact h0_notMem (hc0 ▸ hc)
    refine ⟨⟨m - 1 - idx.1, by omega⟩, ?_⟩
    dsimp only [a]
    convert hidx using 2
    ext; change m - (m - 1 - idx.1 + 1) = idx.1; omega
  let s : Fin (m + 1) → ℝ := fun k => f.eval (a k)
  have hs0 : s 0 = 1 := by simp [s, ha0, hf0]
  have hs_abs : ∀ k : Fin (m + 1), |s k| = 1 := fun k => by
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0
      rw [hk]; simp [hs0]
    · have hk : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk]; exact (hS_spec _ (ha_pos_in_S ⟨k.1 - 1, by omega⟩)).2.2.2
  obtain ⟨q, hq_deg, hq0_pos, hsq_pos⟩ := exists_sign_matching_poly a ha_anti ha0 s hs0 hs_abs
  let Xq : Polynomial ℝ := X * q
  have hXq_deg : Xq.natDegree ≤ n - 1 := by
    by_cases hq0 : q = 0
    · simp [Xq, hq0]
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X]; omega
  -- Apply Helper 3b (real bound) and Helper 3c (complex root localization).
  obtain ⟨ε_r, hε_r_pos, hreal_bd⟩ := perturbed_poly_real_bound hR_pos hf0 hf_negR hfd0_pos
    hf_le_Icc (fun k : Fin m => a k.succ)
    (fun k => by
      have hmem := ha_pos_in_S k
      rw [Finset.mem_filter] at hmem
      exact ⟨hmem.2.1, hmem.2.2.1⟩)
    (fun k => (hS_spec _ (ha_pos_in_S k)).2.2.2)
    (fun x hx hdx hax => by
      have hxS : x ∈ S := by
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hfd_ne,
          Polynomial.IsRoot]
        exact ⟨hdx, hx.1, hx.2, hax⟩
      exact hS_in_a x hxS)
    (fun k => hsq_pos k.succ)
  obtain ⟨δc, hδc_pos, ε_c, hε_c_pos, hcomplex_bd⟩ :=
    perturbed_poly_complex_roots_in_balls hn r hr.1 (fun i => hi_max i (Finset.mem_univ i))
      Xq hXq_deg
  let ε : ℝ := min ε_r ε_c
  have hε_pos : 0 < ε := lt_min hε_r_pos hε_c_pos
  have hP_real_le := hreal_bd ε hε_pos (min_le_left _ _)
  obtain ⟨hPC_on_ball, hroot_in_balls⟩ := hcomplex_bd ε hε_pos (min_le_right _ _)
  let P : Polynomial ℝ := f + C ε * Xq
  have hP0 : P.eval 0 = 1 := by simp [P, Xq, hf0]
  have hP_deg_lt : (C ε * Xq).natDegree < f.natDegree := by
    have h1 : (C ε * Xq).natDegree ≤ Xq.natDegree := Polynomial.natDegree_C_mul_le _ _
    have hf_d : f.natDegree = n := hf_deg
    omega
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic]
    change (f + C ε * Xq).leadingCoeff = 1
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hP_deg_lt)]
    exact hf_monic.leadingCoeff
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hP_deg_lt, hf_deg]
  have hPd0_gt : f.derivative.eval 0 < P.derivative.eval 0 := by
    have hPd : P.derivative = f.derivative + C ε * (q + X * q.derivative) := by
      simp [P, Xq, Polynomial.derivative_add, Polynomial.derivative_mul]
    rw [hPd]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero]
    linarith [mul_pos hε_pos hq0_pos]
  let PC : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPC_monic : PC.Monic := hP_monic.map _
  have hPC_deg : PC.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hP_deg]
  have hPC_real : ∀ x : ℝ, PC.eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := fun x => by
    simpa [PC] using Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := x)
  obtain ⟨ζ, hζ_prod⟩ := complex_monic_eq_prod_roots hPC_monic hPC_deg
  have hPC0_norm : ‖∏ k : Fin n, (0 - ζ k)‖ = 1 := by
    have hev0 : PC.eval 0 = ∏ k : Fin n, (0 - ζ k) := by
      conv_lhs => rw [hζ_prod]
      simp only [eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hev0, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hPC_real 0, hP0]
    simp
  let r' : Fin n → ℝ := fun k => ‖ζ k‖
  have hr'_prod : ∏ k : Fin n, r' k = 1 := by
    have h := hPC0_norm; rw [norm_prod] at h; simpa [r'] using h
  have hr'_pos : ∀ k : Fin n, 0 < r' k := fun k =>
    lt_of_le_of_ne (norm_nonneg _) fun h0 => by
      have hzero : ∏ j : Fin n, r' j = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0.symm
      linarith
  have hr'_adm : r' ∈ Admissible n := by
    refine ⟨hr'_pos, hr'_prod, ?_⟩
    intro x ⟨k₀, hxk₀⟩ hx0
    have ht_le : -x ≤ ‖ζ k₀‖ := by dsimp [r'] at hxk₀; linarith
    have hz_ex : ∃ z : ℂ, ‖z‖ = -x ∧ ‖PC.eval z‖ ≤ 1 := by
      by_cases hxR : -x ≤ R
      · refine ⟨(x : ℂ), ?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx0]
        · rw [hPC_real x, Complex.norm_real, Real.norm_eq_abs]
          exact hP_real_le x ⟨by linarith, hx0⟩
      · push Not at hxR
        have hζ_zero : PC.eval (ζ k₀) = 0 := by
          rw [hζ_prod, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp)
        obtain ⟨i_b, hib⟩ := hroot_in_balls (ζ k₀) hζ_zero
        let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (-(r i_b : ℂ)) + (t : ℂ) * ζ k₀
        have hγ_cont : Continuous (fun t : ℝ => ‖γ t‖) := Continuous.norm <|
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
            continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
        have hγ0 : ‖γ 0‖ ≤ -x := by
          have h0 : γ 0 = -(r i_b : ℂ) := by simp [γ]
          rw [h0, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 i_b)]
          exact le_trans (hi_max i_b (Finset.mem_univ i_b)) hxR.le
        have hγ1 : -x ≤ ‖γ 1‖ := by
          have h1 : γ 1 = ζ k₀ := by simp [γ]
          rw [h1]; exact ht_le
        obtain ⟨t₀, ht₀, hnorm_t₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
          hγ_cont.continuousOn ⟨hγ0, hγ1⟩
        refine ⟨γ t₀, hnorm_t₀, hPC_on_ball i_b (γ t₀) ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : γ t₀ - (-(r i_b : ℂ)) = (t₀ : ℂ) * (ζ k₀ - (-(r i_b : ℂ))) := by
          dsimp only [γ]; push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀.1]
        have hlt_δ : ‖ζ k₀ - (-(r i_b : ℂ))‖ < δc := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hib
        nlinarith [ht₀.2, norm_nonneg (ζ k₀ - (-(r i_b : ℂ)))]
    obtain ⟨z, hz_norm, hPC_z⟩ := hz_ex
    calc
      |∏ k : Fin n, (x + r' k)| = ∏ k : Fin n, |x + r' k| := Finset.abs_prod _ _
      _ ≤ ∏ k : Fin n, ‖z - ζ k‖ := by
          refine finset_prod_le_prod_real Finset.univ (fun k => |x + r' k|)
            (fun k => ‖z - ζ k‖) (fun _ _ => abs_nonneg _) fun k _ => ?_
          have hrev := abs_norm_sub_norm_le z (ζ k)
          have heq : |x + r' k| = |‖z‖ - ‖ζ k‖| := by
            rw [hz_norm]; dsimp only [r']
            have : -x - ‖ζ k‖ = -(x + ‖ζ k‖) := by ring
            rw [this, abs_neg]
          rw [heq]; exact hrev
      _ = ‖PC.eval z‖ := by rw [hζ_prod, eval_prod, norm_prod]; simp
      _ ≤ 1 := hPC_z
  have hsum_gt : ∑ i : Fin n, (r i)⁻¹ < ∑ k : Fin n, (r' k)⁻¹ := by
    have hderiv_le : ‖PC.derivative.eval 0‖ ≤ ∑ k : Fin n, (r' k)⁻¹ := by
      rw [hζ_prod]; exact norm_deriv_prod_X_sub_C_eval_zero ζ hPC0_norm
    have hPCd0 : PC.derivative.eval 0 = ((P.derivative.eval 0 : ℝ) : ℂ) := by
      have hmap : PC.derivative = P.derivative.map (algebraMap ℝ ℂ) := by
        simp [PC, Polynomial.derivative_map]
      rw [hmap, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
      exact Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P.derivative) (x := 0)
    have hnorm_P : ‖PC.derivative.eval 0‖ = P.derivative.eval 0 := by
      rw [hPCd0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans hfd0_pos hPd0_gt)]
    linarith [hfd0, hPd0_gt, hderiv_le, hnorm_P]
  linarith [hmax r' hr'_adm]

/-- Helper 4a: for a monic real polynomial `f` of degree `m + 1` (`m ≥ 1`) with `f(0) = 1`,
`|f| ≤ 1` on `[-R, 0]`, and `m` distinct critical points `S ⊆ (-R, 0)` where `|f(c)| = 1`,
there exists `b < 0` and strictly increasing `u : Fin (m + 2) → ℝ` with `u 0 = b`, `u (m + 1) = 0`,
`f(u k) = (-1)^(m + 1 - k)`, and `|f(x)| ≤ 1` for all `x ∈ [b, 0]`. -/
private lemma extreme_crit_alternating_on_b0 {m : ℕ} (hm : 1 ≤ m) {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = m + 1) (hf0 : f.eval 0 = 1)
    {R : ℝ} (hf_le : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1)
    {S : Finset ℝ} (hS_card : S.card = m)
    (hS_spec : ∀ c ∈ S, -R < c ∧ c < 0 ∧ f.derivative.eval c = 0 ∧ |f.eval c| = 1) :
    ∃ (b : ℝ) (u : Fin (m + 2) → ℝ), b < 0 ∧ StrictMono u ∧
      (∀ k, u k ∈ Set.Icc b 0) ∧
      (∀ k, f.eval (u k) = (-1 : ℝ) ^ (m + 1 - k.1)) ∧
      (∀ x ∈ Set.Icc b 0, |f.eval x| ≤ 1) := by
  have hn1 : 1 ≤ m + 1 := by omega
  have ⟨hfd_deg, hfd_lc⟩ := monic_derivative_natDegree_leadingCoeff hn1 hf_monic hf_deg
  have hfd_fac : f.derivative = C ((m + 1 : ℕ) : ℝ) * ∏ c ∈ S, (X - C c) := by
    let q : Polynomial ℝ := C (((m + 1 : ℕ) : ℝ)⁻¹) * f.derivative
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hfd_lc,
        inv_mul_cancel₀ hn_ne]
    have hq_deg : q.natDegree = m := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hn_ne), hfd_deg]; omega
    have hq_roots : ∀ c ∈ S, q.eval c = 0 := fun c hc => by simp [q, (hS_spec c hc).2.2.1]
    have hq_eq := monic_eq_prod_of_roots_finset hq_monic (by omega) hq_roots
    calc
      f.derivative = C ((m + 1 : ℕ) : ℝ) * q := by
        dsimp only [q]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hn_ne, map_one, one_mul]
      _ = C ((m + 1 : ℕ) : ℝ) * ∏ c ∈ S, (X - C c) := by rw [hq_eq]
  -- Sort `S` in decreasing order: `a 0 = 0 > a 1 > ... > a m`.
  let emb := S.orderEmbOfFin hS_card
  let a : Fin (m + 1) → ℝ := fun k =>
    if hk : k.1 = 0 then 0 else emb ⟨m - k.1, by omega⟩
  have ha0 : a 0 = 0 := by simp [a]
  have ha_succ : ∀ j : Fin m, a j.succ = emb ⟨m - 1 - j.1, by omega⟩ := fun j => by
    simp only [a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    congr 1; ext; change m - (j.1 + 1) = m - 1 - j.1; omega
  have ha_mem_S : ∀ j : Fin m, a j.succ ∈ S := fun j => by
    rw [ha_succ]; exact Finset.orderEmbOfFin_mem S hS_card _
  have ha_anti : StrictAnti a := by
    intro i j hij
    by_cases hi0 : i.1 = 0
    · have hj_eq : j = Fin.succ ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, ha0, hj_eq]
      exact (hS_spec _ (ha_mem_S ⟨j.1 - 1, by omega⟩)).2.1
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [a, hi0, hj0, ↓reduceDIte]
      exact emb.strictMono (by change m - j.1 < m - i.1; omega)
  have hS_prod : ∀ x : ℝ, (∏ c ∈ S, (X - C c)).eval x = ∏ j : Fin m, (x - a j.succ) := by
    intro x
    rw [eval_prod]
    have hbij : ∏ c ∈ S, (x - c) = ∏ j : Fin m, (x - a j.succ) := by
      refine Finset.prod_bij (fun c hc =>
        ⟨m - 1 - ((S.orderIsoOfFin hS_card).symm ⟨c, hc⟩).1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        have hv : ((S.orderIsoOfFin hS_card).symm ⟨c₁, hc₁⟩).1 =
            ((S.orderIsoOfFin hS_card).symm ⟨c₂, hc₂⟩).1 := by
          have := congrArg Fin.val heq; dsimp at this; omega
        have := (S.orderIsoOfFin hS_card).symm.injective (Fin.ext hv)
        exact congrArg Subtype.val this
      · intro j _
        refine ⟨a j.succ, ha_mem_S j, ?_⟩
        have hidx : (S.orderIsoOfFin hS_card).symm ⟨a j.succ, ha_mem_S j⟩ =
            ⟨m - 1 - j.1, by omega⟩ := by
          apply (S.orderIsoOfFin hS_card).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext (ha_succ j)
        have hidx_val : ((S.orderIsoOfFin hS_card).symm ⟨a j.succ, ha_mem_S j⟩).1 = m - 1 - j.1 :=
          congrArg Fin.val hidx
        ext
        change m - 1 - ((S.orderIsoOfFin hS_card).symm ⟨a j.succ, ha_mem_S j⟩).1 = j.1
        rw [hidx_val]; omega
      · intro c hc
        set idx := (S.orderIsoOfFin hS_card).symm ⟨c, hc⟩
        have hc_eq : c = emb idx := by
          have := congrArg Subtype.val ((S.orderIsoOfFin hS_card).apply_symm_apply ⟨c, hc⟩)
          exact this.symm
        have hc_val : c = a (Fin.succ ⟨m - 1 - idx.1, by omega⟩) := by
          rw [ha_succ]
          have hidx_eq : idx = ⟨m - 1 - (m - 1 - idx.1), by omega⟩ :=
            Fin.ext (by change idx.1 = m - 1 - (m - 1 - idx.1); omega)
          exact hc_eq.trans (congrArg emb hidx_eq)
        exact congrArg (x - ·) hc_val
    simpa using hbij
  have hfd_sign : ∀ k : Fin m, ∀ x ∈ Set.Ioo (a k.succ) (a k.castSucc),
      0 < (-1 : ℝ) ^ k.1 * f.derivative.eval x := by
    intro k x hx
    rw [hfd_fac, Polynomial.eval_mul, Polynomial.eval_C, hS_prod x]
    have hcard_lt : (Finset.univ.filter (fun j : Fin m => j.1 < k.1)).card = k.1 := by
      have hbij : Finset.univ.filter (fun j : Fin m => j.1 < k.1) =
          (Finset.range k.1).attach.map
            ⟨fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) k.2⟩,
              fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hj; exact ⟨j.1, Finset.mem_range.mpr hj, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact Finset.mem_range.mp ht
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hneg_prod : (-1 : ℝ) ^ k.1 * ∏ j : Fin m, (x - a j.succ) =
        ∏ j : Fin m, (if j.1 < k.1 then a j.succ - x else x - a j.succ) := by
      have hpow_prod : (-1 : ℝ) ^ k.1 = ∏ j : Fin m, (if j.1 < k.1 then (-1 : ℝ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_lt]
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hpos_rhs : 0 < ∏ j : Fin m, (if j.1 < k.1 then a j.succ - x else x - a j.succ) := by
      refine Finset.prod_pos fun j _ => ?_
      split_ifs with hjk
      · have hle : a k.castSucc ≤ a j.succ := ha_anti.antitone (by change j.1 + 1 ≤ k.1; exact hjk)
        linarith [hx.2]
      · have hle : a j.succ ≤ a k.succ := ha_anti.antitone (by change k.1 + 1 ≤ j.1 + 1; omega)
        linarith [hx.1]
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      0 < ((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, (if j.1 < k.1 then a j.succ - x else x - a j.succ) :=
        mul_pos hn_pos hpos_rhs
      _ = (-1 : ℝ) ^ k.1 * (((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, (x - a j.succ)) := by
        rw [← hneg_prod]; ring
  have hf_ak : ∀ k : Fin (m + 1), f.eval (a k) = (-1 : ℝ) ^ k.1 := by
    intro k
    induction k using Fin.induction with
    | zero => simp [ha0, hf0]
    | succ j ih =>
      have hlt : a j.succ < a j.castSucc := ha_anti Fin.castSucc_lt_succ
      have hstrict : StrictMonoOn (fun x => (-1 : ℝ) ^ j.1 * f.eval x)
          (Set.Icc (a j.succ) (a j.castSucc)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_const.mul f.continuous).continuousOn fun x hx => ?_
        rw [interior_Icc] at hx
        rw [((f.hasDerivAt x).const_mul _).deriv]
        exact hfd_sign j x hx
      have hlt_val := hstrict (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
      dsimp only at hlt_val
      rw [ih, Fin.val_castSucc, neg_one_pow_mul_self] at hlt_val
      have habs1 : |f.eval (a j.succ)| = 1 := (hS_spec _ (ha_mem_S j)).2.2.2
      have hprod_abs : |(-1 : ℝ) ^ j.1 * f.eval (a j.succ)| = 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, habs1]
      have hprod_eq : (-1 : ℝ) ^ j.1 * f.eval (a j.succ) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hprod_abs with h1 | hm1
        · linarith
        · exact hm1
      have hmul : (-1 : ℝ) ^ j.1 * ((-1 : ℝ) ^ j.1 * f.eval (a j.succ)) = (-1 : ℝ) ^ j.1 * (-1) :=
        congrArg (fun t => (-1 : ℝ) ^ j.1 * t) hprod_eq
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul] at hmul
      rw [hmul, Fin.val_succ, pow_succ]
  -- Left tail `(-∞, a last]`: `(-1)^m * f` is strictly increasing and crosses `-1` at `b < a last`.
  let k_last : Fin (m + 1) := Fin.last m
  have hlast_mem_S : a k_last ∈ S := by
    have heq : k_last = Fin.succ ⟨m - 1, by omega⟩ := Fin.ext (by simp [k_last]; omega)
    rw [heq]; exact ha_mem_S ⟨m - 1, by omega⟩
  have hlast_val : (-1 : ℝ) ^ m * f.eval (a k_last) = 1 := by
    rw [hf_ak k_last]
    exact neg_one_pow_mul_self m
  have hleft_deriv : ∀ x < a k_last, 0 < (-1 : ℝ) ^ m * f.derivative.eval x := by
    intro x hx
    rw [hfd_fac, Polynomial.eval_mul, Polynomial.eval_C, hS_prod x]
    have hprod_neg : (-1 : ℝ) ^ m * ∏ j : Fin m, (x - a j.succ) =
        ∏ j : Fin m, (a j.succ - x) := by
      have hpow : (-1 : ℝ) ^ m = ∏ _j : Fin m, (-1 : ℝ) := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring
    have hpos_prod : 0 < ∏ j : Fin m, (a j.succ - x) := by
      refine Finset.prod_pos fun j _ => ?_
      have hle : a k_last ≤ a j.succ := ha_anti.antitone (Fin.le_last _)
      linarith
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      0 < ((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, (a j.succ - x) := mul_pos hn_pos hpos_prod
      _ = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, (x - a j.succ)) := by
        rw [← hprod_neg]; ring
  have hb_ex : ∃ b < a k_last, f.eval b = (-1 : ℝ) ^ (m + 1) := by
    let Csum : ℝ := ∑ k ∈ Finset.range (m + 1), |f.coeff k|
    let t : ℝ := max (Csum + 2) (|a k_last| + 2)
    have ht_ge_C : Csum + 2 ≤ t := le_max_left _ _
    have ht_ge_a : |a k_last| + 2 ≤ t := le_max_right _ _
    have ht_ge1 : 1 ≤ t := by
      have : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hneg_t_lt : -t < a k_last := by
      have := (abs_le.mp (le_refl |a k_last|)).1
      linarith
    have hval_big : 1 < (-1 : ℝ) ^ (m + 1) * f.eval (-t) := by
      have hsum : f.eval (-t) =
          (∑ k ∈ Finset.range (m + 1), f.coeff k * (-t) ^ k) + (-t) ^ (m + 1) := by
        rw [Polynomial.eval_eq_sum_range, hf_deg, Finset.sum_range_succ]
        have htop : f.coeff (m + 1) = 1 := by rw [← hf_deg]; exact hf_monic.leadingCoeff
        rw [htop, one_mul]
      rw [hsum, mul_add]
      have hlead : (-1 : ℝ) ^ (m + 1) * (-t) ^ (m + 1) = t ^ (m + 1) := by
        rw [← mul_pow]; simp
      rw [hlead]
      have htail : |(-1 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), f.coeff k * (-t) ^ k| ≤
          Csum * t ^ m := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc
          |∑ k ∈ Finset.range (m + 1), f.coeff k * (-t) ^ k|
            ≤ ∑ k ∈ Finset.range (m + 1), |f.coeff k * (-t) ^ k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range (m + 1), |f.coeff k| * t ^ k :=
              Finset.sum_congr rfl fun k _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t)]
          _ ≤ ∑ k ∈ Finset.range (m + 1), |f.coeff k| * t ^ m := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkle : k ≤ m := by have := Finset.mem_range.mp hk; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht_ge1 hkle) (abs_nonneg _)
          _ = Csum * t ^ m := by rw [← Finset.sum_mul]
      have hpow_ge1 : 1 ≤ t ^ m := one_le_pow₀ ht_ge1
      have hdiff : 2 ≤ t ^ (m + 1) - Csum * t ^ m := by
        rw [pow_succ, mul_comm (t ^ m) t, ← sub_mul]
        nlinarith
      linarith [(abs_le.mp htail).1]
    have hval_lt : (-1 : ℝ) ^ m * f.eval (-t) < -1 := by
      have hsign : (-1 : ℝ) ^ (m + 1) * f.eval (-t) = -((-1 : ℝ) ^ m * f.eval (-t)) := by
        rw [pow_succ]; ring
      linarith
    have hmem : (-1 : ℝ) ∈ Set.Icc ((-1 : ℝ) ^ m * f.eval (-t))
        ((-1 : ℝ) ^ m * f.eval (a k_last)) := by
      rw [hlast_val]; exact ⟨hval_lt.le, by norm_num⟩
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hneg_t_lt.le
      (continuous_const.mul f.continuous).continuousOn hmem
    have hb_eq' : (-1 : ℝ) ^ m * f.eval b = -1 := by simpa using hb_eq
    have hb_lt : b < a k_last := lt_of_le_of_ne hb_mem.2 fun hEq => by
      rw [hEq, hlast_val] at hb_eq'; norm_num at hb_eq'
    refine ⟨b, hb_lt, ?_⟩
    have hmul : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * f.eval b) = (-1 : ℝ) ^ m * (-1) :=
      congrArg (fun u => (-1 : ℝ) ^ m * u) hb_eq'
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul] at hmul
    rw [hmul, pow_succ]
  obtain ⟨b, hb_lt_last, hfb⟩ := hb_ex
  have hb_neg : b < 0 := lt_trans hb_lt_last (hS_spec _ hlast_mem_S).2.1
  have hf_le_b0 : ∀ x ∈ Set.Icc b 0, |f.eval x| ≤ 1 := by
    intro x hx
    by_cases hxa : a k_last ≤ x
    · exact hf_le x ⟨by linarith [(hS_spec _ hlast_mem_S).1], hx.2⟩
    · push Not at hxa
      have hmono : MonotoneOn (fun y => (-1 : ℝ) ^ m * f.eval y) (Set.Icc b (a k_last)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (continuous_const.mul f.continuous).continuousOn
          ((differentiable_const _).mul f.differentiable).differentiableOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [((f.hasDerivAt y).const_mul _).deriv]
        exact (hleft_deriv y hy.2).le
      have hfb_sign : (-1 : ℝ) ^ m * f.eval b = -1 := by
        rw [hfb, pow_succ, ← mul_assoc, neg_one_pow_mul_self, one_mul]
      have hlo : (-1 : ℝ) ^ m * f.eval b ≤ (-1 : ℝ) ^ m * f.eval x :=
        hmono (Set.left_mem_Icc.mpr hb_lt_last.le) ⟨hx.1, hxa.le⟩ hx.1
      have hhi : (-1 : ℝ) ^ m * f.eval x ≤ (-1 : ℝ) ^ m * f.eval (a k_last) :=
        hmono ⟨hx.1, hxa.le⟩ (Set.right_mem_Icc.mpr hb_lt_last.le) hxa.le
      rw [hfb_sign] at hlo
      rw [hlast_val] at hhi
      have habs : |(-1 : ℝ) ^ m * f.eval x| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
  let u : Fin (m + 2) → ℝ := fun k =>
    if hk : k.1 = 0 then b else a ⟨m + 1 - k.1, by omega⟩
  refine ⟨b, u, hb_neg, ?_, ?_, ?_, hf_le_b0⟩
  · intro i j hij
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [u, hi0, hj0, ↓reduceDIte]
      have hle : a k_last ≤ a ⟨m + 1 - j.1, by omega⟩ := ha_anti.antitone (Fin.le_last _)
      exact lt_of_lt_of_le hb_lt_last hle
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [u, hi0, hj0, ↓reduceDIte]
      exact ha_anti (by change m + 1 - j.1 < m + 1 - i.1; omega)
  · intro k
    by_cases hk0 : k.1 = 0
    · simp only [u, hk0, ↓reduceDIte]; exact ⟨le_rfl, hb_neg.le⟩
    · simp only [u, hk0, ↓reduceDIte]
      have h1 : a k_last ≤ a ⟨m + 1 - k.1, by omega⟩ := ha_anti.antitone (Fin.le_last _)
      have h2 : a ⟨m + 1 - k.1, by omega⟩ ≤ a 0 := ha_anti.antitone (Fin.zero_le _)
      rw [ha0] at h2
      exact ⟨(lt_of_lt_of_le hb_lt_last h1).le, h2⟩
  · intro k
    by_cases hk0 : k.1 = 0
    · simp only [u, hk0, ↓reduceDIte, Nat.sub_zero, hfb]
    · simp only [u, hk0, ↓reduceDIte]
      exact hf_ak ⟨m + 1 - k.1, by omega⟩

/-- Helper 4b: Chebyshev comparison — if a monic real polynomial `f` of degree `n ≥ 2` has
`f(0) = 1`, `|f| ≤ 1` on `[b, 0]` (`b < 0`), and achieves `f(u k) = (-1)^(n - k)` at `n + 1`
strictly increasing points in `[b, 0]`, then `f'(0) ≤ 2 ^ ((1 : ℝ) / n - 1) * n ^ 2`. -/
private lemma cheb_comparison_deriv_le {n : ℕ} (hn : 2 ≤ n) {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n) (hf0 : f.eval 0 = 1)
    {b : ℝ} (hb_neg : b < 0) (u : Fin (n + 1) → ℝ) (hu_strict : StrictMono u)
    (hu_mem : ∀ k, u k ∈ Set.Icc b 0) (hf_u : ∀ k, f.eval (u k) = (-1 : ℝ) ^ (n - k.1))
    (hf_le_b0 : ∀ x ∈ Set.Icc b 0, |f.eval x| ≤ 1) :
    f.derivative.eval 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  let g : Polynomial ℝ := affineCheb n b
  have hg_deg : g.natDegree = n := affineCheb_natDegree hb_neg
  have hg_lc_eq : g.leadingCoeff = 2 ^ (n - 1) * (2 / (-b)) ^ n := affineCheb_leadingCoeff hb_neg
  have hnb : 0 < -b := neg_pos.mpr hb_neg
  have hg_lc_pos : 0 < g.leadingCoeff := by rw [hg_lc_eq]; positivity
  have hg_lc_one : g.leadingCoeff = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · let H : Polynomial ℝ := g - C g.leadingCoeff * f
      have hcf_deg : (C g.leadingCoeff * f).natDegree = n := by
        rw [Polynomial.natDegree_C_mul hg_lc_pos.ne', hf_deg]
      have hcf_lc : (C g.leadingCoeff * f).leadingCoeff = g.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_monic.leadingCoeff, mul_one]
      have hH_deg : H.natDegree ≤ n - 1 :=
        natDegree_sub_le_pred_of_leadingCoeff_eq hn1 hg_deg hcf_deg hcf_lc.symm
      have hH_sign : ∀ k : Fin (n + 1),
          0 < (-1 : ℝ) ^ (n - k.1) * H.eval (chebNode n b k) := by
        intro k
        have hg_val := affineCheb_eval_chebNode hn1 hb_neg k
        have hf_val := hf_le_b0 _ (chebNode_mem_Icc hb_neg k)
        have hH_val : H.eval (chebNode n b k) =
            (-1 : ℝ) ^ (n - k.1) - g.leadingCoeff * f.eval (chebNode n b k) := by
          simp [H, g, hg_val]
        rw [hH_val, mul_sub, neg_one_pow_mul_self]
        have hbd : |(-1 : ℝ) ^ (n - k.1) * (g.leadingCoeff * f.eval (chebNode n b k))| ≤
            g.leadingCoeff := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hg_lc_pos]
          nlinarith
        linarith [(abs_le.mp hbd).2]
      have hH_ne : H ≠ 0 := fun h0 => by
        have hp := hH_sign ⟨0, Nat.zero_lt_succ n⟩
        rw [h0, Polynomial.eval_zero, mul_zero] at hp; exact lt_irrefl 0 hp
      have hH_alt : ∀ k : Fin n,
          H.eval (chebNode n b k.castSucc) * H.eval (chebNode n b k.succ) < 0 := by
        intro k
        have hprod := mul_pos (hH_sign k.castSucc) (hH_sign k.succ)
        have hsub : n - k.castSucc.1 = (n - k.succ.1) + 1 := by
          change n - k.1 = n - (k.1 + 1) + 1; omega
        have hpow : (-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1) = -1 := by
          rw [hsub]; exact neg_one_pow_succ_mul _
        have hrew : ((-1 : ℝ) ^ (n - k.castSucc.1) * H.eval (chebNode n b k.castSucc)) *
            ((-1 : ℝ) ^ (n - k.succ.1) * H.eval (chebNode n b k.succ)) =
            -(H.eval (chebNode n b k.castSucc) * H.eval (chebNode n b k.succ)) := by
          calc
            _ = ((-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1)) *
                  (H.eval (chebNode n b k.castSucc) * H.eval (chebNode n b k.succ)) := by ring
            _ = _ := by rw [hpow]; ring
        linarith
      have hle := alternating_roots_le_natDegree hH_ne (chebNode n b)
        (chebNode_strictMono hn1 hb_neg) hH_alt
      omega
    · let c : ℝ := g.leadingCoeff⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hg_lc_pos
      have hc_lt1 : c < 1 := inv_lt_one_of_one_lt₀ hgt1
      let H : Polynomial ℝ := f - C c * g
      have hcg_deg : (C c * g).natDegree = n := by
        rw [Polynomial.natDegree_C_mul hc_pos.ne', hg_deg]
      have hcg_lc : (C c * g).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hg_lc_pos.ne']
      have hH_deg : H.natDegree ≤ n - 1 :=
        natDegree_sub_le_pred_of_leadingCoeff_eq hn1 hf_deg hcg_deg
          (by rw [hf_monic.leadingCoeff, hcg_lc])
      have hH_sign : ∀ k : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - k.1) * H.eval (u k) := by
        intro k
        have hfv := hf_u k
        have hgv := affineCheb_abs_le_one (n := n) hb_neg (hu_mem k)
        have hH_val : H.eval (u k) = (-1 : ℝ) ^ (n - k.1) - c * g.eval (u k) := by
          simp [H, hfv]
        rw [hH_val, mul_sub, neg_one_pow_mul_self]
        have hbd : |(-1 : ℝ) ^ (n - k.1) * (c * g.eval (u k))| ≤ c := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hc_pos]
          nlinarith
        linarith [(abs_le.mp hbd).2]
      have hH_ne : H ≠ 0 := fun h0 => by
        have hp := hH_sign ⟨0, Nat.zero_lt_succ n⟩
        rw [h0, Polynomial.eval_zero, mul_zero] at hp; exact lt_irrefl 0 hp
      have hH_alt : ∀ k : Fin n, H.eval (u k.castSucc) * H.eval (u k.succ) < 0 := by
        intro k
        have hprod := mul_pos (hH_sign k.castSucc) (hH_sign k.succ)
        have hsub : n - k.castSucc.1 = (n - k.succ.1) + 1 := by
          change n - k.1 = n - (k.1 + 1) + 1; omega
        have hpow : (-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1) = -1 := by
          rw [hsub]; exact neg_one_pow_succ_mul _
        have hrew : ((-1 : ℝ) ^ (n - k.castSucc.1) * H.eval (u k.castSucc)) *
            ((-1 : ℝ) ^ (n - k.succ.1) * H.eval (u k.succ)) =
            -(H.eval (u k.castSucc) * H.eval (u k.succ)) := by
          calc
            _ = ((-1 : ℝ) ^ (n - k.castSucc.1) * (-1 : ℝ) ^ (n - k.succ.1)) *
                  (H.eval (u k.castSucc) * H.eval (u k.succ)) := by ring
            _ = _ := by rw [hpow]; ring
        linarith
      have hle := alternating_roots_le_natDegree hH_ne u hu_strict hH_alt
      omega
  have hg_deriv0 : g.derivative.eval 0 = (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) ^ 2 := by
    rw [affineCheb_deriv_eval_zero n b]
    have hpow_eq : (2 / (-b)) ^ n = ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1)) ^ n := by
      have h1 : (2 : ℝ) ^ (n - 1) * (2 / (-b)) ^ n = 1 := by rw [← hg_lc_eq, hg_lc_one]
      have h2 : (2 / (-b)) ^ n = ((2 : ℝ) ^ (n - 1))⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [h2]
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hexp : ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) = -((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_ne]; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hbase_eq : 2 / (-b) = (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) := by
      have hpos1 : 0 ≤ 2 / (-b) := by positivity
      have hpos2 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) := by positivity
      exact (pow_left_inj₀ hpos1 hpos2 (by omega : n ≠ 0)).mp hpow_eq
    rw [hbase_eq]; ring
  rw [← hg_deriv0]
  by_contra hgt_d
  push Not at hgt_d
  have hd_pos : 0 < (f - g).derivative.eval 0 := by
    simp only [Polynomial.derivative_sub, Polynomial.eval_sub]; linarith
  have hd0 : (f - g).eval 0 = 0 := by simp [hf0, g, affineCheb_eval_zero]
  have ht_ex : ∃ t > 0, g.eval t < f.eval t ∧ 0 < f.eval t := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp ((f - g).hasDerivAt 0)
    have h1 := hslope.eventually (Ioi_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ1, hδ1, h1⟩ := h1
    have h2 := f.continuous.continuousAt.eventually
      (Ioi_mem_nhds (by change (0 : ℝ) < f.eval 0; rw [hf0]; norm_num))
    rw [Metric.eventually_nhds_iff] at h2
    obtain ⟨δ2, hδ2, h2⟩ := h2
    let t : ℝ := min δ1 δ2 / 2
    have ht_pos : 0 < t := by positivity
    have hdist1 : dist t 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]
      linarith [min_le_left δ1 δ2, lt_min hδ1 hδ2]
    have hdist2 : dist t 0 < δ2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]
      linarith [min_le_right δ1 δ2, lt_min hδ1 hδ2]
    have hpos_slope := h1 hdist1 ht_pos.ne'
    rw [slope_def_field, sub_zero, hd0, sub_zero] at hpos_slope
    have hfg_pos : 0 < (f - g).eval t := by
      have := mul_pos hpos_slope ht_pos
      rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
    rw [Polynomial.eval_sub] at hfg_pos
    exact ⟨t, ht_pos, by linarith, h2 hdist2⟩
  obtain ⟨t, ht_pos, hgt_ft, hft_pos⟩ := ht_ex
  let ε : ℝ := min (1 / 2) ((f.eval t - g.eval t) / (2 * f.eval t))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hHt_neg : g.eval t - (1 - ε) * f.eval t < 0 := by
    have hle : ε ≤ (f.eval t - g.eval t) / (2 * f.eval t) := min_le_right _ _
    have hmul : ε * f.eval t ≤ (f.eval t - g.eval t) / 2 := by
      calc
        ε * f.eval t ≤ ((f.eval t - g.eval t) / (2 * f.eval t)) * f.eval t :=
          mul_le_mul_of_nonneg_right hle hft_pos.le
        _ = (f.eval t - g.eval t) / 2 := by field_simp [hft_pos.ne']
    linarith
  let H : Polynomial ℝ := g - C (1 - ε) * f
  have hH_deg : H.natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le hg_deg.le (le_trans (Polynomial.natDegree_C_mul_le _ _) hf_deg.le))
  have hH0 : H.eval 0 = ε := by simp [H, g, affineCheb_eval_zero, hf0]
  have hH_ne : H ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hH0; linarith
  let w : Fin (n + 2) → ℝ := fun k =>
    if hk : k.1 ≤ n then chebNode n b ⟨k.1, by omega⟩ else t
  have hw_strict : StrictMono w := by
    intro i j hij
    by_cases hj : j.1 ≤ n
    · have hi : i.1 ≤ n := by omega
      simp only [w, hi, hj, ↓reduceDIte]
      exact chebNode_strictMono hn1 hb_neg (by change i.1 < j.1; exact hij)
    · have hi : i.1 ≤ n := by omega
      simp only [w, hi, hj, ↓reduceDIte]
      exact lt_of_le_of_lt (chebNode_mem_Icc hb_neg ⟨i.1, by omega⟩).2 ht_pos
  have hH_sign_cheb : ∀ k : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - k.1) * H.eval (chebNode n b k) := by
    intro k
    have hg_val := affineCheb_eval_chebNode hn1 hb_neg k
    have hf_val := hf_le_b0 _ (chebNode_mem_Icc hb_neg k)
    have hH_val : H.eval (chebNode n b k) =
        (-1 : ℝ) ^ (n - k.1) - (1 - ε) * f.eval (chebNode n b k) := by
      simp [H, g, hg_val]
    rw [hH_val, mul_sub, neg_one_pow_mul_self]
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have h1m_pos : 0 < 1 - ε := by linarith
    have hbd : |(-1 : ℝ) ^ (n - k.1) * ((1 - ε) * f.eval (chebNode n b k))| ≤ 1 - ε := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos h1m_pos]
      nlinarith
    linarith [(abs_le.mp hbd).2]
  have hH_alt : ∀ k : Fin (n + 1), H.eval (w k.castSucc) * H.eval (w k.succ) < 0 := by
    intro k
    by_cases hk : k.1 < n
    · have h1 : k.castSucc.1 ≤ n := by change k.1 ≤ n; omega
      have h2 : k.succ.1 ≤ n := by change k.1 + 1 ≤ n; omega
      simp only [w, h1, h2, ↓reduceDIte]
      let k1 : Fin (n + 1) := ⟨k.castSucc.1, by omega⟩
      let k2 : Fin (n + 1) := ⟨k.succ.1, by omega⟩
      have hprod := mul_pos (hH_sign_cheb k1) (hH_sign_cheb k2)
      have hsub : n - k1.1 = (n - k2.1) + 1 := by
        change n - k.1 = n - (k.1 + 1) + 1; omega
      have hpow : (-1 : ℝ) ^ (n - k1.1) * (-1 : ℝ) ^ (n - k2.1) = -1 := by
        rw [hsub]; exact neg_one_pow_succ_mul _
      have hrew : ((-1 : ℝ) ^ (n - k1.1) * H.eval (chebNode n b k1)) *
          ((-1 : ℝ) ^ (n - k2.1) * H.eval (chebNode n b k2)) =
          -(H.eval (chebNode n b k1) * H.eval (chebNode n b k2)) := by
        calc
          _ = ((-1 : ℝ) ^ (n - k1.1) * (-1 : ℝ) ^ (n - k2.1)) *
                (H.eval (chebNode n b k1) * H.eval (chebNode n b k2)) := by ring
          _ = _ := by rw [hpow]; ring
      change H.eval (chebNode n b k1) * H.eval (chebNode n b k2) < 0
      linarith
    · have hkeq : k.1 = n := by omega
      have h1 : k.castSucc.1 ≤ n := by change k.1 ≤ n; omega
      have h2 : ¬ k.succ.1 ≤ n := by change ¬ (k.1 + 1 ≤ n); omega
      simp only [w, h1, h2, ↓reduceDIte]
      have hnode : chebNode n b ⟨k.castSucc.1, by omega⟩ = 0 := by
        have hfin : (⟨k.castSucc.1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext hkeq
        rw [hfin, chebNode_last n b]
      rw [hnode, hH0]
      have hHt : H.eval t = g.eval t - (1 - ε) * f.eval t := by simp [H]
      rw [hHt]
      exact mul_neg_of_pos_of_neg hε_pos hHt_neg
  have hle := alternating_roots_le_natDegree hH_ne w hw_strict hH_alt
  omega

/-- Combined real sharp bound: for every `n ≥ 1` and every `r ∈ Admissible n`,
`∑ i, (r i)⁻¹ ≤ 2 ^ ((1 : ℝ) / n - 1) * n ^ 2`. -/
private lemma admissible_sum_inv_le {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ} (hr : r ∈ Admissible n) :
    ∑ i : Fin n, (r i)⁻¹ ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hr0 : r 0 = 1 := by simpa using hr.2.1
    simp [hr0]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨r_opt, hr_opt, hmax⟩ := exists_maximizer_admissible hn
    refine le_trans (hmax r hr) ?_
    obtain ⟨S, hS_card, hS_spec⟩ := maximizer_has_n_sub_one_extreme_crit hn2 hr_opt hmax
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ r_opt hne_fin
    let R : ℝ := r_opt i_max
    let f : Polynomial ℝ := ∏ i : Fin n, (X + C (r_opt i))
    have ⟨hf_monic, hf_deg⟩ := prod_X_add_C_monic_deg r_opt
    have hf0 : f.eval 0 = 1 := by simp [f, eval_prod, hr_opt.2.1]
    have hf_le : ∀ x ∈ Set.Icc (-R) 0, |f.eval x| ≤ 1 := fun x hx => by
      have hev : f.eval x = ∏ i : Fin n, (x + r_opt i) := by simp [f, eval_prod]
      rw [hev]; exact hr_opt.2.2 x ⟨i_max, hx.1⟩ hx.2
    have hS_spec' : ∀ c ∈ S, -R < c ∧ c < 0 ∧ f.derivative.eval c = 0 ∧ |f.eval c| = 1 := by
      intro c hc
      obtain ⟨⟨i, hci⟩, hc0, hcd, hca⟩ := hS_spec c hc
      have hleR : r_opt i ≤ R := hi_max i (Finset.mem_univ i)
      exact ⟨by linarith, hc0, hcd, hca⟩
    rw [← deriv_prod_X_add_C_eval_zero r_opt hr_opt.2.1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    obtain ⟨b, u, hb_neg, hu_strict, hu_mem, hf_u, hf_le_b0⟩ :=
      extreme_crit_alternating_on_b0 hm1 hf_monic hf_deg hf0 hf_le
        (by simpa using hS_card) hS_spec'
    exact cheb_comparison_deriv_le hn2 hf_monic hf_deg hf0 hb_neg u hu_strict hu_mem hf_u hf_le_b0

end RealExtremal

section MainTheorem

/-- Step 1 (Circular symmetrization): if `p : Polynomial ℂ` is monic of degree `n ≥ 1`,
`‖p.eval 0‖ = 1`, and `{z : ℂ | ‖p.eval z‖ ≤ 1}` is connected, then
`‖p.derivative.eval 0‖ ≤ 2 ^ ((1 : ℝ) / n - 1) * n ^ 2`. -/
private lemma deriv_eval_zero_le_of_norm_eval_zero_eq_one {n : ℕ} (hn : 1 ≤ n)
    {p : Polynomial ℂ} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hp0 : ‖p.eval 0‖ = 1) (hconn : IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1}) :
    ‖p.derivative.eval 0‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) ^ 2 := by
  obtain ⟨ζ, hζ⟩ := complex_monic_eq_prod_roots hp hdeg
  have hprod_norm : ‖∏ i : Fin n, (0 - ζ i)‖ = 1 := by
    have hev : p.eval 0 = ∏ i : Fin n, (0 - ζ i) := by
      conv_lhs => rw [hζ]
      simp only [eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rwa [← hev]
  let r : Fin n → ℝ := fun i => ‖ζ i‖
  have hr_prod : ∏ i : Fin n, r i = 1 := by
    have h := hprod_norm; rw [norm_prod] at h; simpa [r] using h
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i =>
    lt_of_le_of_ne (norm_nonneg _) fun h0 => by
      have hzero : ∏ j : Fin n, r j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      linarith
  have hr_adm : r ∈ Admissible n := by
    refine ⟨hr_pos, hr_prod, ?_⟩
    intro x ⟨i₀, hxi₀⟩ hx0
    let E : Set ℂ := {z : ℂ | ‖p.eval z‖ ≤ 1}
    have h0E : (0 : ℂ) ∈ E := by simp [E, hp0]
    have hζE : ζ i₀ ∈ E := by
      have hz0 : p.eval (ζ i₀) = 0 := by
        rw [hζ, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
      simp [E, hz0]
    have hnorm_conn : IsPreconnected (norm '' E) :=
      hconn.isPreconnected.image norm continuous_norm.continuousOn
    have h0_img : (0 : ℝ) ∈ norm '' E := ⟨0, h0E, norm_zero⟩
    have hr_img : r i₀ ∈ norm '' E := ⟨ζ i₀, hζE, rfl⟩
    have hmx_img : -x ∈ norm '' E :=
      hnorm_conn.Icc_subset h0_img hr_img ⟨by linarith, by linarith⟩
    obtain ⟨z, hzE, hz_norm⟩ := hmx_img
    calc
      |∏ i : Fin n, (x + r i)| = ∏ i : Fin n, |x + r i| := Finset.abs_prod _ _
      _ ≤ ∏ i : Fin n, ‖z - ζ i‖ := by
          refine finset_prod_le_prod_real Finset.univ (fun i => |x + r i|)
            (fun i => ‖z - ζ i‖) (fun _ _ => abs_nonneg _) fun i _ => ?_
          have hrev := abs_norm_sub_norm_le z (ζ i)
          have heq : |x + r i| = |‖z‖ - ‖ζ i‖| := by
            rw [hz_norm]; dsimp only [r]
            have : -x - ‖ζ i‖ = -(x + ‖ζ i‖) := by ring
            rw [this, abs_neg]
          rw [heq]; exact hrev
      _ = ‖p.eval z‖ := by rw [hζ, eval_prod, norm_prod]; simp
      _ ≤ 1 := hzE
  have hderiv_le : ‖p.derivative.eval 0‖ ≤ ∑ i : Fin n, (r i)⁻¹ := by
    rw [hζ]; exact norm_deriv_prod_X_sub_C_eval_zero ζ hprod_norm
  exact le_trans hderiv_le (admissible_sum_inv_le hn hr_adm)

/-- **Erëmenko–Lempert Theorem (1994):** for every `n ≥ 1`, every monic complex polynomial `p` of
degree `n` whose filled unit lemniscate `{z : ℂ | ‖p.eval z‖ ≤ 1}` is connected, and every `z`
with `‖p.eval z‖ ≤ 1`,
`‖p.derivative.eval z‖ ≤ 2 ^ ((1 : ℝ) / n - 1) * n ^ 2`. -/
public theorem eremenko_lempert_derivative_bound {n : ℕ} (hn : 1 ≤ n)
    (p : Polynomial ℂ) (hp : p.Monic) (hdeg : p.natDegree = n)
    (hconn : IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1})
    (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖p.derivative.eval z‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) * (n : ℝ) ^ 2 := by
  let E : Set ℂ := {w : ℂ | ‖p.eval w‖ ≤ 1}
  have hE_closed : IsClosed E := isClosed_le p.continuous.norm continuous_const
  obtain ⟨ζ, hζ⟩ := complex_monic_eq_prod_roots hp hdeg
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖ζ i‖) hne_fin
  let M : ℝ := ‖ζ i₀‖ + 2
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) M := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hfac : ∀ i : Fin n, 2 ≤ ‖w - ζ i‖ := fun i => by
      have h1 := norm_sub_norm_le w (ζ i)
      have h2 : ‖ζ i‖ ≤ ‖ζ i₀‖ := hi₀ i (Finset.mem_univ i)
      linarith
    have hprod : (2 : ℝ) ^ n ≤ ‖p.eval w‖ := by
      rw [hζ, eval_prod, norm_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      calc
        (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ i : Fin n, ‖w - ζ i‖ :=
          finset_prod_le_prod_real Finset.univ (fun _ => (2 : ℝ))
            (fun i => ‖w - ζ i‖) (fun _ _ => by norm_num) (fun i _ => hfac i)
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have : ‖p.eval w‖ ≤ 1 := hw
    linarith
  have hE_bdd : Bornology.IsBounded E := Metric.isBounded_closedBall.subset hE_sub
  have hE_compact : IsCompact E :=
    (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset hE_closed hE_sub
  have hfr_sub : frontier E ⊆ E := by
    rw [frontier, hE_closed.closure_eq]; exact Set.sdiff_subset
  have hfr_compact : IsCompact (frontier E) :=
    hE_compact.of_isClosed_subset isClosed_frontier hfr_sub
  have hfr_ne : (frontier E).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen E := ⟨hE_closed, by
      have hsub : E ⊆ interior E := by
        intro w hw
        by_contra hnot
        have : w ∈ frontier E := ⟨subset_closure hw, hnot⟩
        rw [hempty] at this
        exact this
      exact interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset hsub)⟩
    have hE_univ := hclopen.eq_univ ⟨z, hz⟩
    have hM1 : (((M + 1 : ℝ) : ℂ)) ∈ E := by rw [hE_univ]; trivial
    have hM1_le := hE_sub hM1
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by dsimp [M]; positivity)] at hM1_le
    linarith
  have hfr_norm_one : ∀ w ∈ frontier E, ‖p.eval w‖ = 1 := by
    intro w hw
    have hw_le : ‖p.eval w‖ ≤ 1 := hfr_sub hw
    refine le_antisymm hw_le (le_of_not_gt fun hlt => ?_)
    have hopen : IsOpen {u : ℂ | ‖p.eval u‖ < 1} := isOpen_lt p.continuous.norm continuous_const
    have hsub : {u : ℂ | ‖p.eval u‖ < 1} ⊆ E := fun u (hu : ‖p.eval u‖ < 1) => le_of_lt hu
    exact hw.2 (interior_maximal hsub hopen hlt)
  obtain ⟨w₀, hw₀_fr, hw₀_max⟩ :=
    hfr_compact.exists_isMaxOn hfr_ne p.derivative.continuous.norm.continuousOn
  have hz_le_w₀ : ‖p.derivative.eval z‖ ≤ ‖p.derivative.eval w₀‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (U := E) hE_bdd
      p.derivative.differentiable.diffContOnCl
      (fun w hw => hw₀_max hw) (subset_closure hz)
  let q : Polynomial ℂ := p.comp (X + C w₀)
  have hq_monic : q.Monic := hp.comp (Polynomial.monic_X_add_C w₀) (by simp)
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hdeg]
  have hq_eval : ∀ u : ℂ, q.eval u = p.eval (u + w₀) := fun u => by
    simp [q, Polynomial.eval_comp]
  have hq0 : ‖q.eval 0‖ = 1 := by rw [hq_eval, zero_add]; exact hfr_norm_one w₀ hw₀_fr
  have hq_conn : IsConnected {u : ℂ | ‖q.eval u‖ ≤ 1} := by
    have hset : {u : ℂ | ‖q.eval u‖ ≤ 1} = (fun w : ℂ => w - w₀) '' E := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image, hq_eval, E]
      constructor
      · intro hu; exact ⟨u + w₀, hu, by ring⟩
      · rintro ⟨w, hw, rfl⟩; simpa [sub_add_cancel] using hw
    rw [hset]
    exact hconn.image _ (continuous_id.sub continuous_const).continuousOn
  have hqd0 : q.derivative.eval 0 = p.derivative.eval w₀ := by
    simp [q, Polynomial.derivative_comp]
  have hw₀_le := deriv_eval_zero_le_of_norm_eval_zero_eq_one hn hq_monic hq_deg hq0 hq_conn
  rw [hqd0] at hw₀_le
  exact le_trans hz_le_w₀ hw₀_le

/-- **Erdős Problem #115:** for every `ε > 0` and all sufficiently large `n`, every monic complex
polynomial `p` of degree `n` with connected filled unit lemniscate satisfies
`‖p.derivative.eval z‖ ≤ (1 / 2 + ε) * n ^ 2` for all `z` with `‖p.eval z‖ ≤ 1`. -/
public theorem connectedLemniscateDerivativeBound_holds :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : Polynomial ℂ, p.Monic → p.natDegree = n →
      IsConnected {z : ℂ | ‖p.eval z‖ ≤ 1} → ∀ z : ℂ, ‖p.eval z‖ ≤ 1 →
        ‖p.derivative.eval z‖ ≤ (1 / 2 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  have htend_exp : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) - 1) atTop (𝓝 (-1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using h1.sub tendsto_const_nhds
  have htend_pow : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1)) atTop
      (𝓝 ((2 : ℝ) ^ (-1 : ℝ))) :=
    (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp htend_exp
  have hlim_lt : (2 : ℝ) ^ (-1 : ℝ) < 1 / 2 + ε := by
    rw [Real.rpow_neg_one]; linarith
  have hev_pow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ) - 1) < 1 / 2 + ε :=
    htend_pow.eventually (Iio_mem_nhds hlim_lt)
  filter_upwards [hev_pow, eventually_ge_atTop 1] with n hn_pow hn1 p hp hdeg hconn z hz
  have hsharp := eremenko_lempert_derivative_bound hn1 p hp hdeg hconn z hz
  exact le_trans hsharp (mul_le_mul_of_nonneg_right hn_pow.le (sq_nonneg (n : ℝ)))

end MainTheorem

end MathlibExt.Analysis.ConnectedLemniscateDerivative
