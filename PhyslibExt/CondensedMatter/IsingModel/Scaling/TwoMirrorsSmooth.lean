/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsTaylor
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Central

/-!
# The Two-Mirror Lemma for Smooth Gram Realizations

This file supplies the derivative data of `TwoMirrorsTaylor.two_mirror_of_derivData` from smooth
real-angle vectors, as in Z. Qiu, *Universal rotational invariance of three-dimensional spin
models* (arXiv:2612.26587), Section 3, proof of Lemma `lem:wide` ("Thus `g^{(2j)}(2x) =
‖V_F^{(j)}(x)‖² ≥ 0`. Adding the Taylor expansions at `2x ± d` through order `2j+1` with
nonnegative remainders gives `‖V_F^{(j)}(x)‖ ≤ C √((2j)!) d^{-j}`"), and so proves Qiu's Lemma
`lem:two-mirrors` in the following form:

* `two_mirror_of_smooth`: let `v_P, v_Q : ℝ → E` be smooth, with Gram kernels on `(-r, r)²` of the
  form `g_P(x + y)`, `g_Q(x + y)`, and let `S` be bounded. If
  `⟪v_P(-u), S v_Q(u)⟫ = c₄ e^{4iu} + c₋₄ e^{-4iu}` for `|u| < r`, then `c₄ = c₋₄ = 0`.

No holomorphy is assumed: the continuation to the imaginary axis is done by Taylor steps in
`TwoMirrorsTaylor`.

Ingredients:
* `inner_iteratedDeriv_of_gram`: `⟪v^{(p)} x, v^{(q)} y⟫ = g^{(p+q)}(x + y)` (Hankel structure);
* `even_taylor_bound`: a smooth real function with nonnegative even derivatives on `[-d, d]`
  obeys `2 f^{(2j)}(0) d^{2j}/(2j)! ≤ f(d) + f(-d)`;
* `taylorBound_of_gram`: hence `‖v^{(j)}(0)‖ ≤ C j!/(r/2)^j`;
* `iteratedDeriv_inner`: Leibniz rule for the inner product (via `diagL`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TwoMirrors

open Complex Finset ComplexConjugate Set Filter Topology
open scoped Nat ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

/-- Iterated derivatives commute with a continuous linear map on the left. -/
theorem iteratedDeriv_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t => L (f t)) x = L (iteratedDeriv i f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    show (fun t => L (f t)) = L ∘ f from rfl,
    L.iteratedFDeriv_comp_left hf.contDiffAt (natCast_le_infty i)]
  rfl

/-- The first-slot functional `u ↦ ⟪u, w⟫` as a real continuous linear map. -/
noncomputable def innerLeftCLM (w : E) : E →L[ℝ] ℂ :=
  conjCLE.toContinuousLinearMap.comp ((innerSL ℂ w).restrictScalars ℝ)

theorem innerLeftCLM_apply (w u : E) : innerLeftCLM w u = ⟪u, w⟫ := by
  simp [innerLeftCLM]

/-! ## Hankel structure from the `x + y` Gram form -/

theorem inner_iteratedDeriv_of_gram {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) (p q : ℕ) {x y : ℝ}
    (hx : |x| < r) (hy : |y| < r) :
    ⟪iteratedDeriv p v x, iteratedDeriv q v y⟫ = iteratedDeriv (p + q) g (x + y) := by
  have hO : IsOpen {t : ℝ | |t| < r} := isOpen_lt continuous_abs continuous_const
  -- first slot
  have stepA : ∀ y, |y| < r → ∀ x, |x| < r →
      ⟪iteratedDeriv p v x, v y⟫ = iteratedDeriv p g (x + y) := by
    intro y hy x hx
    have e1 : iteratedDeriv p (fun t => ⟪v t, v y⟫) x = ⟪iteratedDeriv p v x, v y⟫ := by
      have := iteratedDeriv_clm_apply (innerLeftCLM (v y)) hv p x
      simpa [innerLeftCLM_apply] using this
    have e2 : iteratedDeriv p (fun t => ⟪v t, v y⟫) x = iteratedDeriv p (fun t => g (t + y)) x := by
      refine Filter.EventuallyEq.iteratedDeriv_eq p ?_
      filter_upwards [hO.mem_nhds hx] with t ht
      exact hG t y ht hy
    rw [← e1, e2, iteratedDeriv_comp_add_const]
  -- second slot
  have e1 : iteratedDeriv q (fun u => ⟪iteratedDeriv p v x, v u⟫) y =
      ⟪iteratedDeriv p v x, iteratedDeriv q v y⟫ := by
    have := iteratedDeriv_clm_apply ((innerSL ℂ (iteratedDeriv p v x)).restrictScalars ℝ) hv q y
    simpa using this
  have e2 : iteratedDeriv q (fun u => ⟪iteratedDeriv p v x, v u⟫) y =
      iteratedDeriv q (fun u => iteratedDeriv p g (x + u)) y := by
    refine Filter.EventuallyEq.iteratedDeriv_eq q ?_
    filter_upwards [hO.mem_nhds hy] with u hu
    exact stepA u hu x hx
  rw [← e1, e2, iteratedDeriv_comp_const_add, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm q p]

/-! ## The even Taylor bound -/

theorem iteratedDeriv_eq_within_uIcc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : x ≠ 0)
    (k : ℕ) : iteratedDerivWithin k f (uIcc 0 x) 0 = iteratedDeriv k f 0 := by
  have hu := uniqueDiffOn_uIcc (Ne.symm hx)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.contDiffAt.of_le (natCast_le_infty k))
      left_mem_uIcc, ← iteratedDeriv_eq_iteratedFDeriv]

/-- **Even Taylor bound.** A smooth real function whose even derivatives are nonnegative on
`[-d, d]` satisfies `2 f^{(2j)}(0) d^{2j}/(2j)! ≤ f(d) + f(-d)`. (Qiu, proof of `lem:wide`.) -/
theorem even_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {d : ℝ} (hd : 0 < d)
    (hpos : ∀ i : ℕ, ∀ t, |t| ≤ d → 0 ≤ iteratedDeriv (2 * i) f t) (j : ℕ) :
    2 * (iteratedDeriv (2 * j) f 0 * d ^ (2 * j) / ((2 * j)! : ℝ)) ≤ f d + f (-d) := by
  set T : ℝ → ℝ := fun x => ∑ k ∈ range (2 * j + 2), x ^ k / (k ! : ℝ) * iteratedDeriv k f 0
  have key : ∀ x : ℝ, x ≠ 0 → |x| ≤ d → T x ≤ f x := by
    intro x hx hxd
    obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2 * j + 1)
      (Ne.symm hx) (hf.contDiffOn.of_le (natCast_le_infty _))
    have hξd : |ξ| ≤ d := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [uIoo_of_le h0] at hξ
        rw [abs_of_pos hξ.1]; linarith [hξ.2, le_abs_self x]
      · rw [uIoo_of_ge h0.le] at hξ
        rw [abs_of_neg hξ.2]; linarith [hξ.1, neg_abs_le x]
    have hT : taylorWithinEval f (2 * j + 1) (uIcc 0 x) 0 x = T x := by
      rw [taylor_within_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_eq_within_uIcc hf hx, smul_eq_mul, sub_zero]
      ring
    have hR : 0 ≤ iteratedDeriv (2 * j + 1 + 1) f ξ * (x - 0) ^ (2 * j + 1 + 1) /
        ((2 * j + 1 + 1)! : ℝ) := by
      have h1 := hpos (j + 1) ξ hξd
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at h1
      have h2 : 0 ≤ (x - 0) ^ (2 * j + 1 + 1) :=
        Even.pow_nonneg ⟨j + 1, by ring⟩ _
      positivity
    rw [hT] at h
    linarith
  have h1 := key d hd.ne' (by rw [abs_of_pos hd])
  have h2 := key (-d) (neg_ne_zero.2 hd.ne') (by rw [abs_neg, abs_of_pos hd])
  have hsum : T d + T (-d) = ∑ k ∈ range (2 * j + 2),
      (d ^ k + (-d) ^ k) / (k ! : ℝ) * iteratedDeriv k f 0 := by
    simp only [T, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ range (2 * j + 2),
      0 ≤ (d ^ k + (-d) ^ k) / (k ! : ℝ) * iteratedDeriv k f 0 := by
    intro k _
    rcases Nat.even_or_odd k with ⟨i, hi⟩ | hk
    · have he : Even k := ⟨i, hi⟩
      rw [he.neg_pow]
      have := hpos i 0 (by simp [hd.le])
      rw [show 2 * i = k by omega] at this
      positivity
    · rw [hk.neg_pow, add_neg_cancel, zero_div, zero_mul]
  have hsingle := Finset.single_le_sum hterm (show 2 * j ∈ range (2 * j + 2) by simp)
  have hev : (d ^ (2 * j) + (-d) ^ (2 * j)) = 2 * d ^ (2 * j) := by
    rw [(show Even (2 * j) from ⟨j, by ring⟩).neg_pow]; ring
  rw [hev] at hsingle
  have : 2 * (iteratedDeriv (2 * j) f 0 * d ^ (2 * j) / ((2 * j)! : ℝ)) =
      2 * d ^ (2 * j) / ((2 * j)! : ℝ) * iteratedDeriv (2 * j) f 0 := by ring
  linarith

theorem factorial_two_mul_le (j : ℕ) : ((2 * j)! : ℝ) ≤ 4 ^ j * (j ! : ℝ) ^ 2 := by
  have h1 : (2 * j).choose j * j ! * (2 * j - j)! = (2 * j)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show 2 * j - j = j by omega] at h1
  have h2 : (2 * j).choose j ≤ 4 ^ j := by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.centralBinom_le_four_pow j
  have h3 : ((2 * j)! : ℝ) = ((2 * j).choose j : ℝ) * j ! * j ! := by exact_mod_cast h1.symm
  rw [h3]
  have h4 : ((2 * j).choose j : ℝ) ≤ 4 ^ j := by exact_mod_cast h2
  have h5 : (0 : ℝ) ≤ (j ! : ℝ) := by positivity
  nlinarith [mul_nonneg h5 h5]

/-- **Taylor bound from the Gram form** (Qiu, `lem:wide`): `‖v^{(j)}(0)‖ ≤ C j!/(r/2)^j`. -/
theorem taylorBound_of_gram {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} (hr : 0 < r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    ∃ C, TaylorBound C (r / 2) (fun k => iteratedDeriv k v 0) := by
  -- the smooth Gram function and its real part
  set gc : ℝ → ℂ := fun t => ⟪v (t / 2), v (t / 2)⟫ with hgc
  have hgc_smooth : ContDiff ℝ ∞ gc := by
    have : ContDiff ℝ ∞ fun t : ℝ => v (t / 2) := hv.comp (contDiff_id.div_const 2)
    exact this.inner ℂ this
  have hG' : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = gc (x + y) := by
    intro x y hx hy
    have hm : |(x + y) / 2| < r := by
      rw [abs_div, abs_two]; linarith [abs_add_le x y]
    rw [hG x y hx hy, hgc]
    simp only
    rw [hG _ _ hm hm, add_halves]
  set Gr : ℝ → ℝ := fun t => (gc t).re with hGr
  have hGr_smooth : ContDiff ℝ ∞ Gr := reCLM.contDiff.comp hgc_smooth
  have hGr_deriv : ∀ k t, iteratedDeriv k Gr t = (iteratedDeriv k gc t).re := fun k t => by
    have := iteratedDeriv_clm_apply reCLM hgc_smooth k t
    simpa using this
  have heven : ∀ i : ℕ, ∀ t, |t| ≤ r →
      iteratedDeriv (2 * i) Gr t = ‖iteratedDeriv i v (t / 2)‖ ^ 2 := by
    intro i t ht
    have ht2 : |t / 2| < r := by rw [abs_div, abs_two]; linarith
    have h := inner_iteratedDeriv_of_gram hv hG' i i ht2 ht2
    rw [add_halves, show i + i = 2 * i by ring] at h
    rw [hGr_deriv, ← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpos : ∀ i : ℕ, ∀ t, |t| ≤ r → 0 ≤ iteratedDeriv (2 * i) Gr t := fun i t ht => by
    rw [heven i t ht]; positivity
  set K : ℝ := (Gr r + Gr (-r)) / 2 with hK
  have hK0 : 0 ≤ K := by
    have h1 := heven 0 r (by rw [abs_of_pos hr])
    have h2 := heven 0 (-r) (by rw [abs_neg, abs_of_pos hr])
    simp only [mul_zero, iteratedDeriv_zero] at h1 h2
    rw [hK, h1, h2]; positivity
  refine ⟨Real.sqrt K, fun j => ?_⟩
  have hT := even_taylor_bound hGr_smooth hr hpos j
  rw [heven j 0 (by simp [hr.le]), zero_div] at hT
  have hr2 : (0 : ℝ) < r ^ (2 * j) := by positivity
  have hf2 : (0 : ℝ) < ((2 * j)! : ℝ) := by exact_mod_cast (2 * j).factorial_pos
  have hsq : ‖iteratedDeriv j v 0‖ ^ 2 ≤ K * ((2 * j)! : ℝ) / r ^ (2 * j) := by
    rw [le_div_iff₀ hr2, hK]
    have := hT
    rw [div_eq_mul_inv] at this
    have h' : ‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j) ≤ (Gr r + Gr (-r)) / 2 * ((2 * j)! : ℝ) := by
      have e : 2 * (‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j) * ((2 * j)! : ℝ)⁻¹) =
          2 * (‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j)) / ((2 * j)! : ℝ) := by ring
      rw [e, div_le_iff₀ hf2] at this
      linarith
    linarith
  have hRHS : 0 ≤ Real.sqrt K * (j ! : ℝ) / (r / 2) ^ j := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS two_ne_zero).1 ?_
  calc ‖iteratedDeriv j v 0‖ ^ 2 ≤ K * ((2 * j)! : ℝ) / r ^ (2 * j) := hsq
    _ ≤ K * (4 ^ j * (j ! : ℝ) ^ 2) / r ^ (2 * j) := by
        gcongr; exact factorial_two_mul_le j
    _ = (Real.sqrt K * (j ! : ℝ) / (r / 2) ^ j) ^ 2 := by
        rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          show r ^ (2 * j) = (r ^ j) ^ 2 by rw [← pow_mul, mul_comm], div_pow, mul_pow,
          Real.sq_sqrt hK0, div_pow]
        field_simp

/-! ## Leibniz rule for the inner product -/

theorem iteratedDeriv_inner {A B : ℝ → E} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (n : ℕ)
    (x : ℝ) : iteratedDeriv n (fun t => ⟪A t, B t⟫) x =
      diagL n (fun k l => ⟪iteratedDeriv k A x, iteratedDeriv l B x⟫) := by
  induction n generalizing A B with
  | zero => simp [diagL]
  | succ n ih =>
    have hA' : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.mp hA).2
    have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.mp hB).2
    have hd : deriv (fun t => ⟪A t, B t⟫) = fun t => ⟪deriv A t, B t⟫ + ⟪A t, deriv B t⟫ := by
      funext t
      have := (hA.differentiable (by simp) t).hasDerivAt.inner ℂ
        (hB.differentiable (by simp) t).hasDerivAt
      rw [this.deriv, add_comm]
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_add
      ((hA'.inner ℂ hB).contDiffAt.of_le (natCast_le_infty n))
      ((hA.inner ℂ hB').contDiffAt.of_le (natCast_le_infty n)), ih hA' hB, ih hA hB', diagL_succ,
      add_comm]
    congr 2 <;> funext k l <;> simp [shiftM, iteratedDeriv_succ']

/-! ## The fourth harmonic on the real line -/

theorem iteratedDeriv_harmonic (c₄ cm₄ : ℂ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => c₄ * exp (4 * I * u) + cm₄ * exp (-4 * I * u)) =
      fun u : ℝ => hd c₄ cm₄ n u := by
  induction n with
  | zero => funext u; simp [hd]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have hc : ∀ c : ℂ, HasDerivAt (fun u : ℝ => exp (c * u)) (c * exp (c * u)) u := fun c => by
      have := ((hasDerivAt_id u).ofReal_comp.const_mul c).cexp
      simpa [mul_comm] using this
    have := ((hc (4 * I)).const_mul (c₄ * (4 * I) ^ n)).add
      ((hc (-4 * I)).const_mul (cm₄ * (-4 * I) ^ n))
    simp only [hd]
    have hdv : deriv (fun u : ℝ => c₄ * (4 * I) ^ n * exp (4 * I * u) +
        cm₄ * (-4 * I) ^ n * exp (-4 * I * u)) u = _ := this.deriv
    rw [hdv]
    ring

/-! ## Assembly -/

/-- **Two-mirror lemma for smooth Gram realizations** (Z. Qiu, arXiv:2612.26587,
`lem:two-mirrors`; the continuation follows `lem:wide`). Smooth `v_P, v_Q : ℝ → E` with Gram
kernels `g_P(x + y)`, `g_Q(x + y)` on `(-r, r)²` and mixed term
`⟪v_P(-u), S v_Q(u)⟫ = c₄ e^{4iu} + c₋₄ e^{-4iu}` on `(-r, r)` force `c₄ = c₋₄ = 0`. -/
theorem two_mirror_of_smooth [CompleteSpace E] {vP vQ : ℝ → E} (hP : ContDiff ℝ ∞ vP)
    (hQ : ContDiff ℝ ∞ vQ) {r : ℝ} (hr : 0 < r) {gP gQ : ℝ → ℂ}
    (hGP : ∀ x y : ℝ, |x| < r → |y| < r → ⟪vP x, vP y⟫ = gP (x + y))
    (hGQ : ∀ x y : ℝ, |x| < r → |y| < r → ⟪vQ x, vQ y⟫ = gQ (x + y))
    (S : E →L[ℂ] E) {c₄ cm₄ : ℂ}
    (hmix : ∀ u : ℝ, |u| < r →
      ⟪vP (-u), S (vQ u)⟫ = c₄ * exp (4 * I * u) + cm₄ * exp (-4 * I * u)) :
    c₄ = 0 ∧ cm₄ = 0 := by
  set wP : ℝ → E := fun u => vP (-u) with hwP
  have hwP_smooth : ContDiff ℝ ∞ wP := hP.comp contDiff_neg
  have hGW : ∀ x y : ℝ, |x| < r → |y| < r → ⟪wP x, wP y⟫ = (fun t => gP (-t)) (x + y) := by
    intro x y hx hy
    simp only [hwP]
    rw [hGP (-x) (-y) (by rwa [abs_neg]) (by rwa [abs_neg]), neg_add]
  set a : ℕ → E := fun k => iteratedDeriv k wP 0
  set b : ℕ → E := fun l => iteratedDeriv l vQ 0
  have h0 : |(0 : ℝ)| < r := by simp [hr]
  have hHa : IsHankel a := fun p q p' q' h => by
    simp only [a]
    rw [inner_iteratedDeriv_of_gram (g := fun t => gP (-t)) hwP_smooth hGW p q h0 h0,
      inner_iteratedDeriv_of_gram (g := fun t => gP (-t)) hwP_smooth hGW p' q' h0 h0, h]
  have hHb : IsHankel b := fun p q p' q' h => by
    simp only [b]
    rw [inner_iteratedDeriv_of_gram hQ hGQ p q h0 h0,
      inner_iteratedDeriv_of_gram hQ hGQ p' q' h0 h0,
      h]
  obtain ⟨Ca, ha⟩ := taylorBound_of_gram (g := fun t => gP (-t)) hwP_smooth hr hGW
  obtain ⟨Cb, hb⟩ := taylorBound_of_gram hQ hr hGQ
  have hSQ : ContDiff ℝ ∞ fun u => S (vQ u) := (S.restrictScalars ℝ).contDiff.comp hQ
  have hmixD : ∀ n, diagL n (mixM a b S) = hd c₄ cm₄ n 0 := by
    intro n
    have e1 := iteratedDeriv_inner hwP_smooth hSQ n 0
    have e2 : ∀ l, iteratedDeriv l (fun u => S (vQ u)) 0 = S (b l) := fun l => by
      have := iteratedDeriv_clm_apply (S.restrictScalars ℝ) hQ l 0
      simpa using this
    simp_rw [e2] at e1
    have e3 : iteratedDeriv n (fun t => ⟪wP t, S (vQ t)⟫) 0 =
        iteratedDeriv n (fun u : ℝ => c₄ * exp (4 * I * u) + cm₄ * exp (-4 * I * u)) 0 := by
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      have hO : IsOpen {t : ℝ | |t| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hO.mem_nhds h0] with u hu
      exact hmix u hu
    rw [iteratedDeriv_harmonic] at e3
    simp only [ofReal_zero] at e3
    rw [← e3, e1]
    rfl
  exact two_mirror_of_derivData (half_pos hr) ha hb hHa hHb S hmixD

end StatMech.Ising.Scaling.TwoMirrors
