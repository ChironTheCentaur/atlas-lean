/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrors
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The Two-Mirror Lemma from Derivative Data (Taylor Stepping)

This file removes the holomorphy hypothesis of `TwoMirrors.two_mirror_core`. It works with the
derivative data at one real point instead of holomorphic Hilbert-space vectors, and continues up
the imaginary axis by finitely many Taylor steps, as in the proof of Z. Qiu's Lemma `lem:wide`
(*Universal rotational invariance of three-dimensional spin models*, arXiv:2612.26587, Section 3:
"Re-expanding in steps smaller than one quarter of the original uniform radius continues the
vectors up and down the strip with the asserted norm"), applied in Qiu's Lemma `lem:two-mirrors`.

## Data

* `a, b : ℕ → E` are the derivative families at `0` (for `V_P(-·)` and `V_Q`); they are *Hankel*:
  `⟪a p, a q⟫` depends only on `p + q` (this is the Gram kernel `g(x + y)` differentiated `p`
  times in `x` and `q` in `y`), and obey `‖a k‖ ≤ C k! / ρ^k` (Qiu's Taylor bound).
* The diagonal Leibniz combinations `diagL n M = ∑_{k+l=n} (n choose k) M k l` of the mixed matrix
  `M k l = ⟪a k, S (b l)⟫` are the derivatives at `0` of `c₄ e^{4iu} + c₋₄ e^{-4iu}`.

## Step

For imaginary `s` (`conj s = -s`) with `‖s‖ < ρ`, the Taylor shift
`tshift s a j = ∑ₖ s^k/k! • a (j + k)` converges, and:

* `inner_tshift_tshift`: `⟪tshift s a p, tshift s a q⟫ = ⟪a p, a q⟫` (the Hankel Gram matrix,
  hence also the norms and the bound, are unchanged);
* `hasSum_diagL_tshift`: the diagonal combinations of the shifted mixed matrix are the Taylor
  re-expansion `∑_N s^N/N! · diagL (n + N) M` (a Vandermonde identity, `diagL_shift_sum`).

Iterating `m` steps of size `Y/m` reaches `Y I` for every real `Y`
(`two_mirror_of_derivData`), where the mixed term is bounded by `‖a 0‖ ‖S‖ ‖b 0‖`, and
`TwoMirrors.eq_zero_of_bounded_on_imAxis` gives `c₄ = c₋₄ = 0`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TwoMirrors

open Complex Finset ComplexConjugate
open scoped Nat

/-! ## Finite combinatorics -/

/-- Diagonal Leibniz combination `∑_{k+l=n} (n choose k) M k l`: the `n`-th derivative of
`u ↦ F(u, u)` at `0` when `M k l = ∂ₓᵏ ∂ᵧˡ F (0, 0)`. -/
def diagL (n : ℕ) (M : ℕ → ℕ → ℂ) : ℂ :=
  ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℂ) * M ij.1 ij.2

/-- Index shift of a matrix. -/
def shiftM (α β : ℕ) (M : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun k l => M (k + α) (l + β)

theorem diagL_succ (n : ℕ) (M : ℕ → ℕ → ℂ) :
    diagL (n + 1) M = diagL n (shiftM 0 1 M) + diagL n (shiftM 1 0 M) := by
  unfold diagL shiftM
  rw [Finset.sum_antidiagonal_choose_succ_mul]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Nat.choose_symm_of_eq_add (by rw [add_comm]; exact (mem_antidiagonal.1 hij).symm)]
  simp

theorem shiftM_shiftM (α β γ δ : ℕ) (M : ℕ → ℕ → ℂ) :
    shiftM γ δ (shiftM α β M) = shiftM (α + γ) (β + δ) M := by
  funext k l; simp [shiftM, add_assoc, add_comm γ α, add_comm δ β]

/-- **Vandermonde for diagonal combinations.**
`∑_{α+β=N} (N choose α) diagL n (shift α β M) = diagL (n + N) M`. -/
theorem diagL_shift_sum (N n : ℕ) (M : ℕ → ℕ → ℂ) :
    ∑ ab ∈ antidiagonal N, (N.choose ab.1 : ℂ) * diagL n (shiftM ab.1 ab.2 M) =
      diagL (n + N) M := by
  induction N generalizing n M with
  | zero =>
    have : shiftM 0 0 M = M := by funext k l; simp [shiftM]
    simp [this]
  | succ N ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun a b => diagL n (shiftM a b M)) N]
    have h2 : ∑ ij ∈ antidiagonal N, (N.choose ij.2 : ℂ) * diagL n (shiftM (ij.1 + 1) ij.2 M) =
        ∑ ij ∈ antidiagonal N, (N.choose ij.1 : ℂ) * diagL n (shiftM (ij.1 + 1) ij.2 M) := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Nat.choose_symm_of_eq_add (by rw [add_comm]; exact (mem_antidiagonal.1 hij).symm)]
    rw [h2, ← Finset.sum_add_distrib]
    have h3 : ∀ ij ∈ antidiagonal N,
        (N.choose ij.1 : ℂ) * diagL n (shiftM ij.1 (ij.2 + 1) M) +
          (N.choose ij.1 : ℂ) * diagL n (shiftM (ij.1 + 1) ij.2 M) =
        (N.choose ij.1 : ℂ) * diagL (n + 1) (shiftM ij.1 ij.2 M) := by
      intro ij _
      rw [diagL_succ, shiftM_shiftM, shiftM_shiftM, mul_add]
      simp
    rw [Finset.sum_congr rfl h3, ih (n + 1) M]
    ring_nf

theorem sum_antidiagonal_pow_div (x y : ℂ) (N : ℕ) :
    ∑ m ∈ antidiagonal N, x ^ m.1 / (m.1 ! : ℂ) * (y ^ m.2 / (m.2 ! : ℂ)) =
      (x + y) ^ N / (N ! : ℂ) := by
  rw [(Commute.all x y).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := mem_antidiagonal.1 hm
  subst h
  rw [nsmul_eq_mul, Nat.cast_add_choose]
  have h1 : (m.1 ! : ℂ) ≠ 0 := by exact_mod_cast m.1.factorial_ne_zero
  have h2 : (m.2 ! : ℂ) ≠ 0 := by exact_mod_cast m.2.factorial_ne_zero
  have h3 : ((m.1 + m.2)! : ℂ) ≠ 0 := by exact_mod_cast (m.1 + m.2).factorial_ne_zero
  field_simp

theorem pow_div_mul_pow_div (s : ℂ) (p : ℕ × ℕ) :
    s ^ p.1 / (p.1 ! : ℂ) * (s ^ p.2 / (p.2 ! : ℂ)) =
      s ^ (p.1 + p.2) / ((p.1 + p.2)! : ℂ) * ((p.1 + p.2).choose p.1 : ℂ) := by
  rw [Nat.cast_add_choose]
  have h1 : (p.1 ! : ℂ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h2 : (p.2 ! : ℂ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have h3 : ((p.1 + p.2)! : ℂ) ≠ 0 := by exact_mod_cast (p.1 + p.2).factorial_ne_zero
  field_simp
  ring

/-! ## Series -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Grouping an absolutely summable double series by antidiagonals. -/
theorem hasSum_antidiagonal {f : ℕ × ℕ → ℂ} {a : ℂ} (hf : HasSum f a) :
    HasSum (fun N => ∑ p ∈ antidiagonal N, f p) a := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff (f := f)).2 hf
  refine h.sigma fun N => ?_
  have := hasSum_fintype (fun c : antidiagonal N => f c.1)
  simpa [Finset.sum_attach] using this

/-- Inner product of two absolutely convergent series as a double series. -/
theorem hasSum_inner_tsum {x y : ℕ → E} (hx : Summable fun k => ‖x k‖)
    (hy : Summable fun l => ‖y l‖) :
    HasSum (fun p : ℕ × ℕ => ⟪x p.1, y p.2⟫) ⟪∑' k, x k, ∑' l, y l⟫ := by
  have hP : Summable fun p : ℕ × ℕ => ‖x p.1‖ * ‖y p.2‖ :=
    hx.mul_of_nonneg hy (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hS : Summable fun p : ℕ × ℕ => ⟪x p.1, y p.2⟫ :=
    Summable.of_norm_bounded hP fun p => norm_inner_le_norm _ _
  have hfib : ∀ k, Summable fun l => ⟪x k, y l⟫ := fun k =>
    Summable.of_norm_bounded (hy.mul_left ‖x k‖) fun l => norm_inner_le_norm _ _
  have h1 : ∀ k, ∑' l, ⟪x k, y l⟫ = ⟪x k, ∑' l, y l⟫ := fun k =>
    ((innerSL ℂ (x k)).map_tsum hy.of_norm).symm
  have h2 : ∑' k, ⟪x k, ∑' l, y l⟫ = ⟪∑' k, x k, ∑' l, y l⟫ := by
    have : ∀ k, ⟪x k, ∑' l, y l⟫ = conj ⟪∑' l, y l, x k⟫ := fun k => (inner_conj_symm _ _).symm
    have h3 : ∑' k, ⟪∑' l, y l, x k⟫ = ⟪∑' l, y l, ∑' k, x k⟫ := by
      simpa using ((innerSL ℂ (∑' l, y l)).map_tsum hx.of_norm).symm
    simp_rw [this]
    rw [← Complex.conj_tsum, h3]
    exact inner_conj_symm _ _
  convert hS.hasSum using 1
  rw [hS.tsum_prod' hfib]
  simp_rw [h1]
  exact h2.symm

/-- Taylor bound with radius `ρ`. -/
def TaylorBound (C ρ : ℝ) (a : ℕ → E) : Prop := ∀ k, ‖a k‖ ≤ C * k ! / ρ ^ k

/-- Hankel Gram matrix: `⟪a p, a q⟫` depends only on `p + q`. -/
def IsHankel (a : ℕ → E) : Prop := ∀ p q p' q', p + q = p' + q' → ⟪a p, a q⟫ = ⟪a p', a q'⟫

/-- Taylor shift `j ↦ ∑ₖ s^k/k! • a (j + k)`. -/
noncomputable def tshift (s : ℂ) (a : ℕ → E) (j : ℕ) : E :=
  ∑' k, (s ^ k / (k ! : ℂ)) • a (j + k)

omit [CompleteSpace E] in
theorem summable_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a) {s : ℂ}
    (hs : ‖s‖ < ρ) (j : ℕ) : Summable fun k => ‖(s ^ k / (k ! : ℂ)) • a (j + k)‖ := by
  have hr : ‖‖s‖ / ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact (div_lt_one hρ).2 hs
  have hg := (summable_choose_mul_geometric_of_norm_lt_one j hr).mul_left (C * j ! / ρ ^ j)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hg
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have hj : (0 : ℝ) < j ! := by exact_mod_cast j.factorial_pos
  calc ‖s‖ ^ k / (k ! : ℝ) * ‖a (j + k)‖ ≤ ‖s‖ ^ k / (k ! : ℝ) * (C * (j + k)! / ρ ^ (j + k)) :=
        mul_le_mul_of_nonneg_left (ha _) (by positivity)
    _ = C * j ! / ρ ^ j * ((k + j).choose j * (‖s‖ / ρ) ^ k) := by
        have hf : ((j + k)! : ℝ) = (k + j).choose j * k ! * j ! := by
          rw [add_comm j k]; exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k j).symm
        rw [hf, div_pow, pow_add]
        field_simp

/-- **Hankel step.** For imaginary `s` with `‖s‖ < ρ`, the Taylor shift preserves the Hankel
Gram matrix entrywise. -/
theorem inner_tshift_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a)
    (hH : IsHankel a) {s : ℂ} (hs : conj s = -s) (hsρ : ‖s‖ < ρ) (p q : ℕ) :
    ⟪tshift s a p, tshift s a q⟫ = ⟪a p, a q⟫ := by
  have h := hasSum_antidiagonal (hasSum_inner_tsum (summable_tshift hρ ha hsρ p)
    (summable_tshift hρ ha hsρ q))
  have hterm : ∀ N, ∑ m ∈ antidiagonal N,
      ⟪(s ^ m.1 / (m.1 ! : ℂ)) • a (p + m.1), (s ^ m.2 / (m.2 ! : ℂ)) • a (q + m.2)⟫ =
      ⟪a 0, a (p + q + N)⟫ * ((conj s + s) ^ N / (N ! : ℂ)) := by
    intro N
    rw [← sum_antidiagonal_pow_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := mem_antidiagonal.1 hm
    rw [inner_smul_left, inner_smul_right, hH (p + m.1) (q + m.2) 0 (p + q + N) (by omega)]
    simp only [map_div₀, map_pow, map_natCast]
    ring
  simp_rw [hterm, hs, neg_add_cancel] at h
  have h0 : HasSum (fun N : ℕ => ⟪a 0, a (p + q + N)⟫ * ((0 : ℂ) ^ N / (N ! : ℂ)))
      ⟪a 0, a (p + q)⟫ := by
    convert hasSum_single (f := fun N : ℕ => ⟪a 0, a (p + q + N)⟫ * ((0 : ℂ) ^ N / (N ! : ℂ))) 0
      (fun N hN => by simp [zero_pow hN]) using 1
    simp
  unfold tshift
  rw [h.unique h0]
  exact hH 0 (p + q) p q (by omega)

theorem norm_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a)
    (hH : IsHankel a) {s : ℂ} (hs : conj s = -s) (hsρ : ‖s‖ < ρ) (k : ℕ) :
    ‖tshift s a k‖ = ‖a k‖ := by
  have h := inner_tshift_tshift hρ ha hH hs hsρ k k
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h3 : ‖tshift s a k‖ ^ 2 = ‖a k‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

theorem isHankel_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a)
    (hH : IsHankel a) {s : ℂ} (hs : conj s = -s) (hsρ : ‖s‖ < ρ) : IsHankel (tshift s a) := by
  intro p q p' q' h
  rw [inner_tshift_tshift hρ ha hH hs hsρ, inner_tshift_tshift hρ ha hH hs hsρ, hH p q p' q' h]

theorem taylorBound_tshift {C ρ : ℝ} {a : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound C ρ a)
    (hH : IsHankel a) {s : ℂ} (hs : conj s = -s) (hsρ : ‖s‖ < ρ) :
    TaylorBound C ρ (tshift s a) := fun k => by rw [norm_tshift hρ ha hH hs hsρ]; exact ha k

/-- Mixed matrix `M k l = ⟪a k, S (b l)⟫`. -/
def mixM (a b : ℕ → E) (S : E →L[ℂ] E) : ℕ → ℕ → ℂ := fun k l => ⟪a k, S (b l)⟫

/-- **Mixed step.** Shifting `a` by `-s` and `b` by `s` (`s` imaginary) re-expands the diagonal
combinations of the mixed matrix as a Taylor series. -/
theorem hasSum_diagL_tshift {Ca Cb ρ : ℝ} {a b : ℕ → E} (hρ : 0 < ρ) (ha : TaylorBound Ca ρ a)
    (hb : TaylorBound Cb ρ b) (S : E →L[ℂ] E) {s : ℂ} (hs : conj s = -s) (hsρ : ‖s‖ < ρ)
    (n : ℕ) :
    HasSum (fun N => s ^ N / (N ! : ℂ) * diagL (n + N) (mixM a b S))
      (diagL n (mixM (tshift (-s) a) (tshift s b) S)) := by
  set M := mixM a b S
  have hsρ' : ‖-s‖ < ρ := by rwa [norm_neg]
  -- each entry of the shifted matrix is a double series
  have hent : ∀ k l, HasSum (fun p : ℕ × ℕ =>
      s ^ p.1 / (p.1 ! : ℂ) * (s ^ p.2 / (p.2 ! : ℂ)) * M (k + p.1) (l + p.2))
      (mixM (tshift (-s) a) (tshift s b) S k l) := by
    intro k l
    have hy : Summable fun β => ‖S ((s ^ β / (β ! : ℂ)) • b (l + β))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun β => S.le_opNorm _)
        ((summable_tshift hρ hb hsρ l).mul_left ‖S‖)
    have h := hasSum_inner_tsum (summable_tshift hρ ha hsρ' k) hy
    have hSt : S (tshift s b l) = ∑' β, S ((s ^ β / (β ! : ℂ)) • b (l + β)) :=
      S.map_tsum (summable_tshift hρ hb hsρ l).of_norm
    unfold mixM
    rw [hSt]
    unfold tshift
    convert h using 2 with p
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [M, mixM, map_div₀, map_pow, map_natCast, map_neg, hs, neg_neg]
    ring
  -- the diagonal combination, as a double series
  have hdiag : HasSum (fun p : ℕ × ℕ => s ^ p.1 / (p.1 ! : ℂ) * (s ^ p.2 / (p.2 ! : ℂ)) *
      diagL n (shiftM p.1 p.2 M)) (diagL n (mixM (tshift (-s) a) (tshift s b) S)) := by
    unfold diagL
    have := hasSum_sum (s := antidiagonal n) fun ij _ =>
      (hent ij.1 ij.2).mul_left (n.choose ij.1 : ℂ)
    convert this using 1
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [shiftM]
    ring
  have h := hasSum_antidiagonal hdiag
  convert h using 1
  funext N
  rw [← diagL_shift_sum N n M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  rw [pow_div_mul_pow_div, hp']
  ring

/-! ## The fourth harmonic -/

/-- `n`-th derivative of `c₄ e^{4iz} + c₋₄ e^{-4iz}`. -/
noncomputable def hd (c₄ cm₄ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  c₄ * (4 * I) ^ n * exp (4 * I * z) + cm₄ * (-4 * I) ^ n * exp (-4 * I * z)

theorem hasSum_exp_series (w : ℂ) : HasSum (fun N => w ^ N / (N ! : ℂ)) (exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

theorem hasSum_hd (c₄ cm₄ : ℂ) (n : ℕ) (z s : ℂ) :
    HasSum (fun N => s ^ N / (N ! : ℂ) * hd c₄ cm₄ (n + N) z) (hd c₄ cm₄ n (z + s)) := by
  have h1 := (hasSum_exp_series (4 * I * s)).mul_left (c₄ * (4 * I) ^ n * exp (4 * I * z))
  have h2 := (hasSum_exp_series (-4 * I * s)).mul_left (cm₄ * (-4 * I) ^ n * exp (-4 * I * z))
  convert h1.add h2 using 1
  · funext N; simp only [hd]; ring
  · simp only [hd, mul_add, exp_add]; ring

/-- **Two-mirror lemma from derivative data** (Qiu, arXiv:2612.26587, `lem:two-mirrors`, with the
holomorphic continuation of `lem:wide` done by Taylor steps). Hankel families `a, b` with a Taylor
bound, whose mixed diagonal combinations are the derivatives at `0` of
`c₄ e^{4iu} + c₋₄ e^{-4iu}`, force `c₄ = c₋₄ = 0`. -/
theorem two_mirror_of_derivData {Ca Cb ρ : ℝ} {a b : ℕ → E} (hρ : 0 < ρ)
    (ha : TaylorBound Ca ρ a) (hb : TaylorBound Cb ρ b) (hHa : IsHankel a) (hHb : IsHankel b)
    (S : E →L[ℂ] E) {c₄ cm₄ : ℂ} (hmix : ∀ n, diagL n (mixM a b S) = hd c₄ cm₄ n 0) :
    c₄ = 0 ∧ cm₄ = 0 := by
  -- `m` steps of an imaginary size `s` keep the invariants
  have step : ∀ (s : ℂ), conj s = -s → ‖s‖ < ρ → ∀ m : ℕ, ∃ a' b' : ℕ → E,
      TaylorBound Ca ρ a' ∧ TaylorBound Cb ρ b' ∧ IsHankel a' ∧ IsHankel b' ∧
      ‖a' 0‖ = ‖a 0‖ ∧ ‖b' 0‖ = ‖b 0‖ ∧
      ∀ n, diagL n (mixM a' b' S) = hd c₄ cm₄ n (m * s) := by
    intro s hs hsρ m
    have hs' : conj (-s) = -(-s) := by rw [map_neg, hs]
    have hsρ' : ‖-s‖ < ρ := by rwa [norm_neg]
    induction m with
    | zero => exact ⟨a, b, ha, hb, hHa, hHb, rfl, rfl, by simpa using hmix⟩
    | succ m ih =>
      obtain ⟨a', b', ha', hb', hHa', hHb', hna, hnb, hd'⟩ := ih
      refine ⟨tshift (-s) a', tshift s b', taylorBound_tshift hρ ha' hHa' hs' hsρ',
        taylorBound_tshift hρ hb' hHb' hs hsρ, isHankel_tshift hρ ha' hHa' hs' hsρ',
        isHankel_tshift hρ hb' hHb' hs hsρ, by rw [norm_tshift hρ ha' hHa' hs' hsρ', hna],
        by rw [norm_tshift hρ hb' hHb' hs hsρ, hnb], fun n => ?_⟩
      have h1 := hasSum_diagL_tshift hρ ha' hb' S hs hsρ n
      simp_rw [hd'] at h1
      have h2 := hasSum_hd c₄ cm₄ n (m * s) s
      rw [h1.unique h2]
      push_cast
      ring_nf
  refine eq_zero_of_bounded_on_imAxis (M := ‖a 0‖ * ‖S‖ * ‖b 0‖) fun Y => ?_
  set m : ℕ := ⌈|Y| / ρ⌉₊ + 1 with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  set s : ℂ := ((Y / m : ℝ) : ℂ) * I with hsdef
  have hs : conj s = -s := by simp [hsdef]
  have hsρ : ‖s‖ < ρ := by
    rw [hsdef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hm0, div_lt_iff₀ hm0]
    have := Nat.le_ceil (|Y| / ρ)
    have h' : |Y| / ρ < m := by rw [hm]; push_cast; linarith
    rwa [div_lt_iff₀ hρ, mul_comm] at h'
  obtain ⟨a', b', -, -, -, -, hna, hnb, hd'⟩ := step s hs hsρ m
  have hms : (m : ℂ) * s = Y * I := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [hsdef]; push_cast; field_simp
  have h0 := hd' 0
  rw [hms] at h0
  have hL : diagL 0 (mixM a' b' S) = ⟪a' 0, S (b' 0)⟫ := by simp [diagL, mixM]
  have hhd : hd c₄ cm₄ 0 (Y * I) = c₄ * exp (4 * I * (Y * I)) + cm₄ * exp (-4 * I * (Y * I)) := by
    simp [hd]
  rw [← hhd, ← h0, hL]
  calc ‖⟪a' 0, S (b' 0)⟫‖ ≤ ‖a' 0‖ * ‖S (b' 0)‖ := norm_inner_le_norm _ _
    _ ≤ ‖a' 0‖ * (‖S‖ * ‖b' 0‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
    _ = ‖a 0‖ * ‖S‖ * ‖b 0‖ := by rw [hna, hnb]; ring

end StatMech.Ising.Scaling.TwoMirrors
