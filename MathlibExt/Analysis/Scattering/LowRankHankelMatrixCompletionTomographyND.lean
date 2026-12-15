/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Basic

/-!
# Low-Rank Hankel Matrix Completion for Sparse Exponential-Sum Tomography (`ℕ^d`)

Track X rung X3. The data of a `K`-sparse (spectral-line / point-scatterer) object sampled on a
uniform grid is a `K`-term exponential sum `x(n) = ∑_{j<K} a_j z_jⁿ`; on `ℕ^d` it is
`x(n) = ∑_j a_j ∏_i z_{j,i}^{n_i}`. This file proves the exact algebra behind low-rank Hankel
completion of such data.

## Main results

* `hankel_expSum_eq`, `rank_hankel_expSum_le`, `rank_hankel_expSum_eq`: the Hankel matrix
  `H_{p,q} = x(p + q)` factors as `Vᵀ diag(a) V` (Vandermonde `V_{j,q} = z_j^q`), so it has rank
  `≤ K`, and rank exactly `K` when the nodes are distinct, the amplitudes nonzero, and both
  dimensions are `≥ K`.
* `pronyPoly`, `sum_coeff_pronyPoly_mul_expSum`, `expSum_add_K_eq`: the annihilating filter
  `∏_j (X - z_j)` kills the data, giving the order-`K` linear recurrence.
* `expSum_eq_zero_of_forall_lt`, `expSum_eq_of_forall_lt_two_mul`, `expSum_eq_of_consecutive`,
  `hankel_completion_unique`: deterministic completion uniqueness. Two `K`-sparse sums agreeing on
  `2K` consecutive samples agree everywhere after them; a partially observed Hankel matrix whose
  observed entries meet the anti-diagonals `0, …, 2K-1` has at most one `K`-sparse completion
  (nodes may coincide, amplitudes may vanish).
* `exists_expSum_agree_two_mul_sub_one`: sharpness: `2K - 1` samples do not suffice (`K ≥ 1`).
* `hankelND_expSumND_eq`, `rank_hankelND_le`, `expSumND_line`, `expSumND_eq_of_box`:
  multilevel Hankel matrices `x(α p + β q)` of `K`-sparse sums on `ℕ^d` have rank `≤ K`; sums
  restricted to a lattice line are 1D `K`-sparse sums; two `K`-sparse sums on `ℕ^d` agreeing on
  the box `[0, 2K)^d` are equal.
* `hankel_add`, `sum_normSq_hankel_le`, `norm_filter_residual_le`: perturbation: the Hankel map is
  linear, `∑_{p<L,q<M} ‖e(p+q)‖² ≤ L ∑_{n<L+M} ‖e n‖²`, and the annihilating-filter residual of
  noisy data is at most `(∑_k ‖c_k‖) δ`.
* `softThreshold`, `softThreshold_prox`, `softThreshold_prox_strong`, `svt_prox`,
  `abs_softThreshold_sub_le`, `card_svt_ne_zero`: singular-value thresholding in singular-value
  coordinates: soft thresholding is the unique minimiser of `½‖x - σ‖² + τ‖x‖₁` (with quadratic
  growth), is `1`-Lipschitz, and keeps exactly the singular values `> τ`.
* `low_rank_hankel_completion_tomography_ND`: capstone.

## Scope

Kronecker's converse (every finite-rank Hankel is an exponential sum, with confluent terms),
nuclear-norm / SVT recovery guarantees under incoherence and random sampling, and the reduction of
the matrix proximal map of the nuclear norm to singular values (von Neumann's trace inequality) are
not attacked here. Cf. Track K5 (#609, Prony) and Track V5 (#678, Hankel = MSR), whose statements
are not imported (Mathlib-only file).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Polynomial Finset

namespace MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND

/-! ## 1. Exponential sums and their Hankel matrices -/

/-- The `K`-term exponential sum `x(n) = ∑_j a_j z_jⁿ`. -/
def expSum {K : ℕ} (a z : Fin K → ℂ) (n : ℕ) : ℂ := ∑ j, a j * z j ^ n

/-- The `L × M` Hankel matrix `H_{p,q} = x(p + q)` of a sequence. -/
def hankel (x : ℕ → ℂ) (L M : ℕ) : Matrix (Fin L) (Fin M) ℂ := Matrix.of fun p q => x (p + q)

/-- The `K × N` node (Vandermonde) matrix `V_{j,q} = z_j^q`. -/
def nodeMatrix {K : ℕ} (z : Fin K → ℂ) (N : ℕ) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun j q => z j ^ (q : ℕ)

theorem hankel_expSum_eq {K : ℕ} (a z : Fin K → ℂ) (L M : ℕ) :
    hankel (expSum a z) L M = (nodeMatrix z L)ᵀ * Matrix.diagonal a * nodeMatrix z M := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [hankel, expSum, nodeMatrix, Matrix.of_apply, Matrix.mul_diagonal,
    Matrix.transpose_apply, pow_add]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_hankel_expSum_le {K : ℕ} (a z : Fin K → ℂ) (L M : ℕ) :
    (hankel (expSum a z) L M).rank ≤ K := by
  rw [hankel_expSum_eq, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem nodeMatrix_self {K : ℕ} (z : Fin K → ℂ) : nodeMatrix z K = Matrix.vandermonde z := by
  ext j q
  rfl

theorem det_hankel_expSum_ne_zero {K : ℕ} {a z : Fin K → ℂ} (hz : Function.Injective z)
    (ha : ∀ j, a j ≠ 0) : (hankel (expSum a z) K K).det ≠ 0 := by
  have hV : (Matrix.vandermonde z).det ≠ 0 := by
    rw [Ne, Matrix.det_vandermonde_eq_zero_iff]
    rintro ⟨i, j, hij, hne⟩
    exact hne (hz hij)
  rw [hankel_expSum_eq, nodeMatrix_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.2 fun j _ => ha j)) hV

theorem rank_hankel_expSum_eq {K L M : ℕ} {a z : Fin K → ℂ} (hz : Function.Injective z)
    (ha : ∀ j, a j ≠ 0) (hL : K ≤ L) (hM : K ≤ M) : (hankel (expSum a z) L M).rank = K := by
  refine le_antisymm (rank_hankel_expSum_le a z L M) ?_
  have hsub : (hankel (expSum a z) L M).submatrix (Fin.castLE hL) (Fin.castLE hM) =
      hankel (expSum a z) K K := by
    ext p q
    rfl
  have hfull : (hankel (expSum a z) K K).rank = K := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (det_hankel_expSum_ne_zero hz ha))), Fintype.card_fin]
  calc K = (hankel (expSum a z) K K).rank := hfull.symm
    _ ≤ _ := by rw [← hsub]; exact Matrix.rank_submatrix_le _ _ _

/-! ## 2. The annihilating (Prony) filter -/

/-- The annihilating filter `∏_j (X - z_j)`. -/
def pronyPoly {K : ℕ} (z : Fin K → ℂ) : ℂ[X] := ∏ j, (X - C (z j))

theorem pronyPoly_monic {K : ℕ} (z : Fin K → ℂ) : (pronyPoly z).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (z j)

theorem natDegree_pronyPoly {K : ℕ} (z : Fin K → ℂ) : (pronyPoly z).natDegree = K := by
  simp [pronyPoly]

theorem eval_pronyPoly_node {K : ℕ} (z : Fin K → ℂ) (j : Fin K) : (pronyPoly z).eval (z j) = 0 := by
  rw [pronyPoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem sum_coeff_pronyPoly_mul_expSum {K : ℕ} (a z : Fin K → ℂ) (n : ℕ) :
    ∑ k ∈ range (K + 1), (pronyPoly z).coeff k * expSum a z (n + k) = 0 := by
  have h : ∀ j, ∑ k ∈ range (K + 1), (pronyPoly z).coeff k * z j ^ k = 0 := fun j => by
    rw [← eval_pronyPoly_node z j, eval_eq_sum_range, natDegree_pronyPoly]
  calc ∑ k ∈ range (K + 1), (pronyPoly z).coeff k * expSum a z (n + k)
      = ∑ j, a j * z j ^ n * ∑ k ∈ range (K + 1), (pronyPoly z).coeff k * z j ^ k := by
        simp only [expSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by simp [h]

/-- Order-`K` linear recurrence: the next sample is determined by the previous `K`. -/
theorem expSum_add_K_eq {K : ℕ} (a z : Fin K → ℂ) (n : ℕ) :
    expSum a z (n + K) = -∑ k ∈ range K, (pronyPoly z).coeff k * expSum a z (n + k) := by
  have h := sum_coeff_pronyPoly_mul_expSum a z n
  rw [Finset.sum_range_succ] at h
  have hc : (pronyPoly z).coeff K = 1 := by
    have := (pronyPoly_monic z).leadingCoeff
    rwa [leadingCoeff, natDegree_pronyPoly] at this
  rw [hc, one_mul] at h
  linear_combination h

/-! ## 3. Deterministic completion uniqueness -/

/-- An `R`-term exponential sum vanishing at `0, …, R-1` vanishes identically. -/
theorem expSum_eq_zero_of_forall_lt {R : ℕ} (c u : Fin R → ℂ)
    (h : ∀ n < R, expSum c u n = 0) (n : ℕ) : expSum c u n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n R with hn | hn
    · exact h n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [expSum_add_K_eq]
      refine neg_eq_zero.2 (Finset.sum_eq_zero fun k hk => ?_)
      rw [ih (m + k) (by simp at hk; omega), mul_zero]

theorem expSum_append {K : ℕ} (a z b w : Fin K → ℂ) (n : ℕ) :
    expSum (Fin.append a (-b)) (Fin.append z w) n = expSum a z n - expSum b w n := by
  simp only [expSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Two `K`-sparse sums agreeing on `0, …, 2K-1` agree everywhere. -/
theorem expSum_eq_of_forall_lt_two_mul {K : ℕ} (a z b w : Fin K → ℂ)
    (h : ∀ n < 2 * K, expSum a z n = expSum b w n) (n : ℕ) : expSum a z n = expSum b w n := by
  have := expSum_eq_zero_of_forall_lt (Fin.append a (-b)) (Fin.append z w)
    (fun m hm => by rw [expSum_append, h m (by omega), sub_self]) n
  rwa [expSum_append, sub_eq_zero] at this

theorem expSum_shift {K : ℕ} (a z : Fin K → ℂ) (n₀ n : ℕ) :
    expSum a z (n₀ + n) = expSum (fun j => a j * z j ^ n₀) z n := by
  simp only [expSum, pow_add, mul_assoc]

/-- Any `2K` consecutive samples determine a `K`-sparse sum from that point on. -/
theorem expSum_eq_of_consecutive {K : ℕ} (a z b w : Fin K → ℂ) (n₀ : ℕ)
    (h : ∀ n < 2 * K, expSum a z (n₀ + n) = expSum b w (n₀ + n)) (n : ℕ) (hn : n₀ ≤ n) :
    expSum a z n = expSum b w n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [expSum_shift, expSum_shift]
  refine expSum_eq_of_forall_lt_two_mul _ _ _ _ (fun k hk => ?_) m
  rw [← expSum_shift, ← expSum_shift]
  exact h k hk

/-- Hankel completion: if the observed entries `Ω` of an `L × M` Hankel matrix meet every
anti-diagonal `s < 2K`, two `K`-sparse completions agreeing on `Ω` coincide (as sequences, hence as
matrices of every size). -/
theorem hankel_completion_unique {K L M : ℕ} (a z b w : Fin K → ℂ)
    (Ω : Set (Fin L × Fin M)) (hΩ : ∀ s < 2 * K, ∃ pq ∈ Ω, (pq.1 : ℕ) + pq.2 = s)
    (hagree : ∀ pq ∈ Ω, hankel (expSum a z) L M pq.1 pq.2 = hankel (expSum b w) L M pq.1 pq.2)
    (n : ℕ) : expSum a z n = expSum b w n := by
  refine expSum_eq_of_forall_lt_two_mul a z b w (fun s hs => ?_) n
  obtain ⟨pq, hpq, rfl⟩ := hΩ s hs
  exact hagree pq hpq

theorem hankel_completion_unique_matrix {K L M : ℕ} (a z b w : Fin K → ℂ)
    (Ω : Set (Fin L × Fin M)) (hΩ : ∀ s < 2 * K, ∃ pq ∈ Ω, (pq.1 : ℕ) + pq.2 = s)
    (hagree : ∀ pq ∈ Ω, hankel (expSum a z) L M pq.1 pq.2 = hankel (expSum b w) L M pq.1 pq.2)
    (L' M' : ℕ) : hankel (expSum a z) L' M' = hankel (expSum b w) L' M' := by
  ext p q
  exact hankel_completion_unique a z b w Ω hΩ hagree _

/-- Sharpness: `2K - 1` consecutive samples do not determine a `K`-sparse sum (`K ≥ 1`), even with
distinct nodes inside each sum. -/
theorem exists_expSum_agree_two_mul_sub_one {K : ℕ} (hK : 1 ≤ K) :
    ∃ a z b w : Fin K → ℂ, Function.Injective z ∧ Function.Injective w ∧
      (∀ n < 2 * K - 1, expSum a z n = expSum b w n) ∧
      expSum a z (2 * K - 1) ≠ expSum b w (2 * K - 1) := by
  classical
  let u : Fin (K + K) → ℂ := fun i => ((i : ℕ) : ℂ)
  have hinj : Function.Injective u := fun i j hij => Fin.ext (by simpa [u] using hij)
  -- square system: rows `n < 2K - 1` are `u^n`, the last row is zero
  let A : Matrix (Fin (K + K)) (Fin (K + K)) ℂ :=
    Matrix.of fun n j => if (n : ℕ) < 2 * K - 1 then u j ^ (n : ℕ) else 0
  have hlast : (⟨2 * K - 1, by omega⟩ : Fin (K + K)) ∈ Finset.univ := Finset.mem_univ _
  have hA : A.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨2 * K - 1, by omega⟩ fun j => by simp [A]
  obtain ⟨c, hc0, hc⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 hA
  have hd : ∀ n < 2 * K - 1, expSum c u n = 0 := fun n hn => by
    have := congrFun hc ⟨n, by omega⟩
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, ite_mul,
      zero_mul] at this
    simp only [hn, ↓reduceIte] at this
    simpa only [expSum, mul_comm] using this
  have hlastne : expSum c u (2 * K - 1) ≠ 0 := by
    intro hl
    apply hc0
    have hall : ∀ n < K + K, expSum c u n = 0 := fun n hn => by
      rcases lt_or_ge n (2 * K - 1) with h | h
      · exact hd n h
      · rw [show n = 2 * K - 1 by omega]; exact hl
    have hV : (Matrix.vandermonde u)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Ne, Matrix.det_vandermonde_eq_zero_iff]
      rintro ⟨i, j, hij, hne⟩
      exact hne (hinj hij)
    refine Matrix.eq_zero_of_mulVec_eq_zero hV ?_
    funext n
    have := hall n n.2
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, expSum, mul_comm] using this
  refine ⟨fun j => c (Fin.castAdd K j), fun j => u (Fin.castAdd K j),
    fun j => -c (Fin.natAdd K j), fun j => u (Fin.natAdd K j),
    hinj.comp (Fin.castAdd_injective K K), hinj.comp (Fin.natAdd_injective K K), ?_, ?_⟩
  · intro n hn
    have := hd n hn
    simp only [expSum, Fin.sum_univ_add] at this
    simp only [expSum, neg_mul, Finset.sum_neg_distrib]
    linear_combination this
  · intro h
    apply hlastne
    simp only [expSum, Fin.sum_univ_add, neg_mul, Finset.sum_neg_distrib] at h ⊢
    linear_combination h

/-! ## 4. Multilevel (`ℕ^d`) exponential sums -/

/-- The `K`-term exponential sum on `ℕ^d`: `x(n) = ∑_j a_j ∏_i z_{j,i}^{n_i}`. -/
def expSumND {d K : ℕ} (a : Fin K → ℂ) (z : Fin K → Fin d → ℂ) (n : Fin d → ℕ) : ℂ :=
  ∑ j, a j * ∏ i, z j i ^ n i

/-- The multilevel Hankel matrix `H_{p,q} = x(α p + β q)` for index maps `α`, `β` into `ℕ^d`. -/
def hankelND {d : ℕ} {P Q : Type*} (x : (Fin d → ℕ) → ℂ) (α : P → Fin d → ℕ)
    (β : Q → Fin d → ℕ) : Matrix P Q ℂ :=
  Matrix.of fun p q => x (α p + β q)

theorem hankelND_expSumND_eq {d K : ℕ} {P Q : Type*} (a : Fin K → ℂ) (z : Fin K → Fin d → ℂ)
    (α : P → Fin d → ℕ) (β : Q → Fin d → ℕ) :
    hankelND (expSumND a z) α β =
      (Matrix.of fun p j => a j * ∏ i, z j i ^ α p i) *
        Matrix.of fun j q => ∏ i, z j i ^ β q i := by
  ext p q
  simp only [hankelND, expSumND, Matrix.of_apply, Matrix.mul_apply, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib, mul_assoc]

theorem rank_hankelND_le {d K : ℕ} {P Q : Type*} [Fintype Q] (a : Fin K → ℂ)
    (z : Fin K → Fin d → ℂ) (α : P → Fin d → ℕ) (β : Q → Fin d → ℕ) :
    (hankelND (expSumND a z) α β).rank ≤ K := by
  rw [hankelND_expSumND_eq]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin K).le)

/-- Restricted to the lattice line `m + t v`, a `K`-sparse sum on `ℕ^d` is a 1D `K`-sparse sum
with nodes `∏_i z_{j,i}^{v_i}`. -/
theorem expSumND_line {d K : ℕ} (a : Fin K → ℂ) (z : Fin K → Fin d → ℂ) (m v : Fin d → ℕ)
    (t : ℕ) :
    expSumND a z (m + t • v) =
      expSum (fun j => a j * ∏ i, z j i ^ m i) (fun j => ∏ i, z j i ^ v i) t := by
  simp only [expSumND, expSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add, pow_mul',
    Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc]

theorem prod_pow_update {d : ℕ} (u : Fin d → ℂ) (n : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    ∏ k, u k ^ Function.update n i t k = (∏ k, u k ^ Function.update n i 0 k) * u i ^ t := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => u k ^ Function.update n i 0 k) (Finset.mem_univ i)]
  simp only [Function.update_self, pow_zero, one_mul]
  rw [mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
    Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- An `R`-term sum on `ℕ^d` vanishing on the box `[0, R)^d` vanishes identically. -/
theorem expSumND_eq_zero_of_box {d R : ℕ} (c : Fin R → ℂ) (u : Fin R → Fin d → ℂ)
    (h : ∀ n : Fin d → ℕ, (∀ i, n i < R) → expSumND c u n = 0) (n : Fin d → ℕ) :
    expSumND c u n = 0 := by
  classical
  suffices H : ∀ s : Finset (Fin d), ∀ n : Fin d → ℕ, (∀ i ∉ s, n i < R) → expSumND c u n = 0 from
    H Finset.univ n (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun n hn => h n fun i => hn i (Finset.notMem_empty i)
  | insert i s _ ih =>
    intro n hn
    have hrep : ∀ t, expSumND c u (Function.update n i t) =
        expSum (fun j => c j * ∏ k, u j k ^ Function.update n i 0 k) (fun j => u j i) t :=
      fun t => by
        simp only [expSumND, expSum, prod_pow_update _ n i t, mul_assoc]
    have h0 : ∀ t < R, expSum (fun j => c j * ∏ k, u j k ^ Function.update n i 0 k)
        (fun j => u j i) t = 0 := fun t ht => by
      rw [← hrep]
      refine ih _ fun k hk => ?_
      by_cases hki : k = i
      · subst hki; simpa using ht
      · rw [Function.update_of_ne hki]
        exact hn k (by simp [hki, hk])
    have := expSum_eq_zero_of_forall_lt _ _ h0 (n i)
    rwa [← hrep, Function.update_eq_self] at this

theorem expSumND_append {d K : ℕ} (a b : Fin K → ℂ) (z w : Fin K → Fin d → ℂ) (n : Fin d → ℕ) :
    expSumND (Fin.append a (-b)) (Fin.append z w) n = expSumND a z n - expSumND b w n := by
  simp only [expSumND, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Two `K`-sparse sums on `ℕ^d` agreeing on the box `[0, 2K)^d` are equal. -/
theorem expSumND_eq_of_box {d K : ℕ} (a b : Fin K → ℂ) (z w : Fin K → Fin d → ℂ)
    (h : ∀ n : Fin d → ℕ, (∀ i, n i < 2 * K) → expSumND a z n = expSumND b w n) :
    expSumND a z = expSumND b w := by
  funext n
  have := expSumND_eq_zero_of_box (Fin.append a (-b)) (Fin.append z w)
    (fun m hm => by rw [expSumND_append, h m fun i => by have := hm i; omega, sub_self]) n
  rwa [expSumND_append, sub_eq_zero] at this

/-! ## 5. Perturbation -/

theorem hankel_add (x e : ℕ → ℂ) (L M : ℕ) : hankel (x + e) L M = hankel x L M + hankel e L M := by
  ext p q
  rfl

/-- Energy of a Hankel perturbation: each row sees a window of the noise sequence. -/
theorem sum_normSq_hankel_le (e : ℕ → ℂ) (L M : ℕ) :
    ∑ p : Fin L, ∑ q : Fin M, ‖hankel e L M p q‖ ^ 2 ≤
      L * ∑ n ∈ range (L + M), ‖e n‖ ^ 2 := by
  have hrow : ∀ p : Fin L, ∑ q : Fin M, ‖hankel e L M p q‖ ^ 2 ≤
      ∑ n ∈ range (L + M), ‖e n‖ ^ 2 := fun p => by
    simp only [hankel, Matrix.of_apply]
    have hI : ∑ q ∈ range M, ‖e (p + q)‖ ^ 2 = ∑ n ∈ Ico (p : ℕ) (p + M), ‖e n‖ ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [Fin.sum_univ_eq_sum_range (fun q => ‖e (p + q)‖ ^ 2) M, hI]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn => by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
      (fun _ _ _ => by positivity)
  calc ∑ p : Fin L, ∑ q : Fin M, ‖hankel e L M p q‖ ^ 2
      ≤ ∑ _p : Fin L, ∑ n ∈ range (L + M), ‖e n‖ ^ 2 := Finset.sum_le_sum fun p _ => hrow p
    _ = L * ∑ n ∈ range (L + M), ‖e n‖ ^ 2 := by simp

/-- Annihilating-filter residual on noisy data is at most `(∑_k ‖c_k‖) δ`. -/
theorem norm_filter_residual_le {K : ℕ} (a z : Fin K → ℂ) (e : ℕ → ℂ) {δ : ℝ}
    (he : ∀ n, ‖e n‖ ≤ δ) (n : ℕ) :
    ‖∑ k ∈ range (K + 1), (pronyPoly z).coeff k * (expSum a z (n + k) + e (n + k))‖ ≤
      (∑ k ∈ range (K + 1), ‖(pronyPoly z).coeff k‖) * δ := by
  simp only [mul_add, Finset.sum_add_distrib, sum_coeff_pronyPoly_mul_expSum, zero_add]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)

/-! ## 6. Singular-value (soft) thresholding -/

/-- Soft thresholding `S_τ(y) = sign(y) max(|y| - τ, 0)`. -/
def softThreshold (τ y : ℝ) : ℝ := if τ < y then y - τ else if y < -τ then y + τ else 0

/-- Quadratic growth around the soft threshold: `S_τ(y)` minimises `½(x - y)² + τ|x|` with
margin `½(x - S_τ y)²`. -/
theorem softThreshold_prox_strong {τ : ℝ} (hτ : 0 ≤ τ) (y x : ℝ) :
    (x - softThreshold τ y) ^ 2 / 2 + ((softThreshold τ y - y) ^ 2 / 2 +
      τ * |softThreshold τ y|) ≤ (x - y) ^ 2 / 2 + τ * |x| := by
  unfold softThreshold
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith : 0 < y - τ)]
    nlinarith [le_abs_self x]
  · rw [abs_of_neg (by linarith : y + τ < 0)]
    nlinarith [neg_abs_le x]
  · have hy : |y| ≤ τ := abs_le.2 ⟨by linarith, by linarith⟩
    have hxy : -(x * y) ≥ -(|x| * |y|) := by rw [← abs_mul]; linarith [le_abs_self (x * y)]
    simp only [abs_zero, mul_zero, add_zero, sub_zero]
    nlinarith [abs_nonneg x, mul_le_mul_of_nonneg_left hy (abs_nonneg x)]

theorem softThreshold_prox {τ : ℝ} (hτ : 0 ≤ τ) (y x : ℝ) :
    (softThreshold τ y - y) ^ 2 / 2 + τ * |softThreshold τ y| ≤ (x - y) ^ 2 / 2 + τ * |x| := by
  have := softThreshold_prox_strong hτ y x
  nlinarith [sq_nonneg (x - softThreshold τ y)]

theorem softThreshold_prox_unique {τ : ℝ} (hτ : 0 ≤ τ) (y x : ℝ)
    (hx : (x - y) ^ 2 / 2 + τ * |x| ≤ (softThreshold τ y - y) ^ 2 / 2 + τ * |softThreshold τ y|) :
    x = softThreshold τ y := by
  have := softThreshold_prox_strong hτ y x
  nlinarith [sq_nonneg (x - softThreshold τ y), sq_eq_zero_iff.1 (le_antisymm
    (by nlinarith) (sq_nonneg (x - softThreshold τ y)) : (x - softThreshold τ y) ^ 2 = 0)]

/-- Singular-value thresholding acting on a singular-value vector. -/
def svt {r : ℕ} (τ : ℝ) (σ : Fin r → ℝ) : Fin r → ℝ := fun i => softThreshold τ (σ i)

/-- SVT (in singular-value coordinates) is the proximal map of `τ ‖·‖₁`, with quadratic growth. -/
theorem svt_prox {r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (σ x : Fin r → ℝ) :
    ∑ i, (x i - svt τ σ i) ^ 2 / 2 + (∑ i, (svt τ σ i - σ i) ^ 2 / 2 + τ * ∑ i, |svt τ σ i|) ≤
      ∑ i, (x i - σ i) ^ 2 / 2 + τ * ∑ i, |x i| := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => softThreshold_prox_strong hτ (σ i) (x i)

theorem svt_prox_unique {r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (σ x : Fin r → ℝ)
    (hx : ∑ i, (x i - σ i) ^ 2 / 2 + τ * ∑ i, |x i| ≤
      ∑ i, (svt τ σ i - σ i) ^ 2 / 2 + τ * ∑ i, |svt τ σ i|) : x = svt τ σ := by
  have h := svt_prox hτ σ x
  have hsum : ∑ i, (x i - svt τ σ i) ^ 2 / 2 = 0 := le_antisymm (by linarith)
    (Finset.sum_nonneg fun i _ => by positivity)
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hsum i
    (Finset.mem_univ i)
  nlinarith [sq_nonneg (x i - svt τ σ i)]

theorem abs_softThreshold_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (y y' : ℝ) :
    |softThreshold τ y - softThreshold τ y'| ≤ |y - y'| := by
  unfold softThreshold
  rw [abs_le]
  constructor <;> split_ifs <;> cases abs_cases (y - y') <;> linarith

theorem softThreshold_nonneg {τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y) : 0 ≤ softThreshold τ y := by
  unfold softThreshold
  split_ifs <;> linarith

theorem softThreshold_ne_zero_iff {τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y) :
    softThreshold τ y ≠ 0 ↔ τ < y := by
  unfold softThreshold
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => sub_ne_zero.2 (ne_of_gt h1)⟩
  · exfalso
    linarith
  · simp only [ne_eq, not_true_eq_false, false_iff, not_lt]
    linarith

/-- SVT keeps exactly the singular values above the threshold (the rank after thresholding). -/
theorem card_svt_ne_zero {r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (σ : Fin r → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    (Finset.univ.filter fun i => svt τ σ i ≠ 0).card =
      (Finset.univ.filter fun i => τ < σ i).card := by
  congr 1
  exact Finset.filter_congr fun i _ => softThreshold_ne_zero_iff hτ (hσ i)

/-! ## 7. Capstone -/

/-- Low-rank Hankel completion tomography for `K`-sparse exponential-sum data. For a `K`-sparse
sum with distinct nodes and nonzero amplitudes: (1) every `L × M` Hankel matrix with `L, M ≥ K` has
rank exactly `K`; (2) the Prony filter annihilates the data; (3) any observation set meeting the
anti-diagonals `0, …, 2K-1` determines it among all `K`-sparse sums; (4) `2K - 1` samples are not
enough; (5) on `ℕ^d`, multilevel Hankel matrices have rank `≤ K` and the box `[0, 2K)^d`
determines the sum; (6) SVT is the proximal map of `τ‖·‖₁` on singular values. -/
theorem low_rank_hankel_completion_tomography_ND {K L M : ℕ} {a z : Fin K → ℂ}
    (hz : Function.Injective z) (ha : ∀ j, a j ≠ 0) (hL : K ≤ L) (hM : K ≤ M) (hK : 1 ≤ K) :
    (hankel (expSum a z) L M).rank = K ∧
    (∀ n, ∑ k ∈ range (K + 1), (pronyPoly z).coeff k * expSum a z (n + k) = 0) ∧
    (∀ (Ω : Set (Fin L × Fin M)), (∀ s < 2 * K, ∃ pq ∈ Ω, (pq.1 : ℕ) + pq.2 = s) →
      ∀ b w : Fin K → ℂ,
      (∀ pq ∈ Ω, hankel (expSum a z) L M pq.1 pq.2 = hankel (expSum b w) L M pq.1 pq.2) →
      expSum a z = expSum b w) ∧
    (∃ a' z' b' w' : Fin K → ℂ, (∀ n < 2 * K - 1, expSum a' z' n = expSum b' w' n) ∧
      expSum a' z' (2 * K - 1) ≠ expSum b' w' (2 * K - 1)) ∧
    (∀ (d : ℕ) (A B : Fin K → ℂ) (Z W : Fin K → Fin d → ℂ),
      (∀ {P Q : Type} [Fintype Q] (α : P → Fin d → ℕ) (β : Q → Fin d → ℕ),
        (hankelND (expSumND A Z) α β).rank ≤ K) ∧
      ((∀ n : Fin d → ℕ, (∀ i, n i < 2 * K) → expSumND A Z n = expSumND B W n) →
        expSumND A Z = expSumND B W)) ∧
    (∀ {r : ℕ} {τ : ℝ}, 0 ≤ τ → ∀ σ x : Fin r → ℝ,
      ∑ i, (svt τ σ i - σ i) ^ 2 / 2 + τ * ∑ i, |svt τ σ i| ≤
        ∑ i, (x i - σ i) ^ 2 / 2 + τ * ∑ i, |x i|) := by
  refine ⟨rank_hankel_expSum_eq hz ha hL hM, sum_coeff_pronyPoly_mul_expSum a z,
    fun Ω hΩ b w hag => funext (hankel_completion_unique a z b w Ω hΩ hag), ?_,
    fun d A B Z W => ⟨fun α β => rank_hankelND_le A Z α β, expSumND_eq_of_box A B Z W⟩,
    fun {r τ} hτ σ x => ?_⟩
  · obtain ⟨a', z', b', w', -, -, h1, h2⟩ := exists_expSum_agree_two_mul_sub_one hK
    exact ⟨a', z', b', w', h1, h2⟩
  · have := svt_prox hτ σ x
    have : 0 ≤ ∑ i, (x i - svt τ σ i) ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
    linarith

end MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND
