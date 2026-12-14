/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Weak ergodicity of nonnegative matrix products via Birkhoff's contraction theorem

This file proves the uniform geometric Hilbert-metric contraction theorem for Hajnal–Cohen ergodic
sets of nonnegative matrices (Golubitsky, Keeler and Rothschild 1975; Cohen 1982, §3, p. 482) and
the weak ergodic theorem of demography (López 1961; Cohen 1977, 1982).

## Main results

* `hilbertMetric_forwardProduct_le`: for an ergodic set `X` with parameters `(q, R)`, there exist
  constants `D > 0` and `K ∈ (0, 1)` such that all `t ≥ q` forward products map nonzero nonnegative
  vectors into the positive orthant with Hilbert projective distance at most `D * K ^ t`.
* `tendsto_normalize_sub`: the `ℓ¹`-normalized forward projections of any two nonzero nonnegative
  vectors converge to each other.
-/

@[expose] public section

namespace Domains.Biology.Ecology.WeakErgodicity

open Matrix Filter Topology Finset Real

variable {n : ℕ}

/-- The forward product `A_{t-1} ⋯ A_1 A_0` of a sequence of projection matrices
(the identity for `t = 0`). -/
def forwardProduct (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => A t * forwardProduct A t

/-- The `ℓ¹` normalization `y / ∑_i |y_i|` of a population vector (the age structure). -/
noncomputable def normalize (y : Fin n → ℝ) : Fin n → ℝ :=
  (∑ i, |y i|)⁻¹ • y

/-- The **Hilbert projective metric** `d(u, v) = ln (max_i u_i/v_i · max_i v_i/u_i)` between
positive vectors. -/
noncomputable def hilbertMetric (u v : Fin n → ℝ) : ℝ :=
  Real.log (⨆ i, u i / v i) + Real.log (⨆ i, v i / u i)

/-- **Ergodic set** with parameters `q > 0` and `R > 0` (Hajnal 1976; Cohen 1982, p. 481). -/
structure IsErgodicSet (X : Set (Matrix (Fin n) (Fin n) ℝ)) (q : ℕ) (R : ℝ) : Prop where
  pos_q : 0 < q
  pos_R : 0 < R
  nonneg : ∀ M ∈ X, ∀ i j, 0 ≤ M i j
  primitive : ∀ Ms : Fin q → Matrix (Fin n) (Fin n) ℝ, (∀ k, Ms k ∈ X) →
    ∀ i j, 0 < (List.ofFn Ms).prod i j
  ratio : ∀ M ∈ X, ∀ i j k l, 0 < M i j → R * M k l ≤ M i j

/-! ### Hilbert projective metric lemmas -/

private lemma le_ciSup_fin (f : Fin n → ℝ) (i : Fin n) : f i ≤ ⨆ j, f j :=
  le_ciSup (Set.finite_range f).bddAbove i

private lemma ciSup_div_pos [Nonempty (Fin n)] {u v : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 < ⨆ i, u i / v i := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  exact lt_of_lt_of_le (div_pos (hu i₀) (hv i₀)) (le_ciSup_fin (fun i => u i / v i) i₀)

private lemma hilbertMetric_nonneg [Nonempty (Fin n)] {u v : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 ≤ hilbertMetric u v := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  have h1 : 0 < ⨆ i, u i / v i := ciSup_div_pos hu hv
  have h2 : 0 < ⨆ i, v i / u i := ciSup_div_pos hv hu
  have hle1 : u i₀ / v i₀ ≤ ⨆ i, u i / v i := le_ciSup_fin (fun i => u i / v i) i₀
  have hle2 : v i₀ / u i₀ ≤ ⨆ i, v i / u i := le_ciSup_fin (fun i => v i / u i) i₀
  have hprod : 1 ≤ (⨆ i, u i / v i) * (⨆ i, v i / u i) := by
    have hmul : (u i₀ / v i₀) * (v i₀ / u i₀) = 1 := by
      field_simp [(hu i₀).ne', (hv i₀).ne']
    rw [← hmul]
    exact mul_le_mul hle1 hle2 (div_pos (hv i₀) (hu i₀)).le h1.le
  unfold hilbertMetric
  rw [← Real.log_mul h1.ne' h2.ne']
  exact Real.log_nonneg hprod

private lemma hilbertMetric_le_of_mul_le [Nonempty (Fin n)] {u v : Fin n → ℝ} {C : ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hC : ∀ i k, (u i / v i) * (v k / u k) ≤ C) :
    hilbertMetric u v ≤ Real.log C := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => u i / v i)
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v k / u k)
  have h1 : 0 < u i₀ / v i₀ := div_pos (hu i₀) (hv i₀)
  have h2 : 0 < v k₀ / u k₀ := div_pos (hv k₀) (hu k₀)
  unfold hilbertMetric
  rw [← hi₀, ← hk₀, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (hC i₀ k₀)

private lemma hilbertMetric_eq_zero_of_smul [Nonempty (Fin n)] {u v : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : ∀ i, 0 < v i) (h : ∀ i, u i = c * v i) :
    hilbertMetric u v = 0 := by
  have h1 : (⨆ i, u i / v i) = c := by
    have hfun : (fun i => u i / v i) = fun _ => c := by
      funext i; rw [h i, mul_div_cancel_right₀ _ (hv i).ne']
    rw [hfun, ciSup_const]
  have h2 : (⨆ i, v i / u i) = c⁻¹ := by
    have hfun : (fun i => v i / u i) = fun _ => c⁻¹ := by
      funext i; rw [h i]; field_simp [hc.ne', (hv i).ne']
    rw [hfun, ciSup_const]
  unfold hilbertMetric
  rw [h1, h2, Real.log_inv, add_neg_cancel]

private lemma list_prod_nonneg (l : List (Matrix (Fin n) (Fin n) ℝ))
    (hl : ∀ M ∈ l, ∀ i j, 0 ≤ M i j) : ∀ i j, 0 ≤ l.prod i j := by
  induction l with
  | nil =>
    intro i j
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons M t ih =>
    intro i j
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (hl M List.mem_cons_self i k)
        (ih (fun N hN => hl N (List.mem_cons_of_mem M hN)) k j)

private lemma exists_pos_in_row [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X)
    (i : Fin n) : ∃ j, 0 < M i j := by
  obtain ⟨j₀⟩ := ‹Nonempty (Fin n)›
  let Ms : Fin q → Matrix (Fin n) (Fin n) ℝ := fun _ => M
  have hpos := hX.primitive Ms (fun _ => hM) i j₀
  cases hl : List.ofFn Ms with
  | nil =>
    have hlen := congrArg List.length hl
    simp only [List.length_ofFn, List.length_nil] at hlen
    have := hX.pos_q; omega
  | cons N t =>
    have hN : N = M := by
      have h0 : (List.ofFn Ms)[0]'(by rw [List.length_ofFn]; exact hX.pos_q) = M := by
        simp [Ms]
      simpa [hl] using h0
    rcases hN with rfl
    rw [hl, List.prod_cons, Matrix.mul_apply] at hpos
    by_contra hno
    push Not at hno
    have hsum0 : ∑ k : Fin n, N i k * t.prod k j₀ = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hle : N i k ≤ 0 := hno k
        have hge : 0 ≤ N i k := hX.nonneg N hM i k
        rw [le_antisymm hle hge, zero_mul]
    linarith

private lemma ratio_le_one_of_nonempty [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (hXne : X.Nonempty) : R ≤ 1 := by
  obtain ⟨M, hM⟩ := hXne
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  obtain ⟨j, hj⟩ := exists_pos_in_row hX hM i₀
  have hrat := hX.ratio M hM i₀ j i₀ j hj
  nlinarith

private lemma mulVec_pos_of_mem [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : ∀ i, 0 < (M *ᵥ x) i := by
  intro i
  obtain ⟨j, hj⟩ := exists_pos_in_row hX hM i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hX.nonneg M hM i k) (hx k).le)
    ⟨j, mem_univ j, mul_pos hj (hx j)⟩

private lemma hilbertMetric_mulVec_nonexpansive [Nonempty (Fin n)]
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertMetric (M *ᵥ x) (M *ᵥ y) ≤ hilbertMetric x y := by
  have hMx := mulVec_pos_of_mem hX hM hx
  have hMy := mulVec_pos_of_mem hX hM hy
  let A := ⨆ j, x j / y j
  let B := ⨆ j, y j / x j
  have hA : 0 < A := ciSup_div_pos hx hy
  have hB : 0 < B := ciSup_div_pos hy hx
  have hle1 : ∀ i, (M *ᵥ x) i / (M *ᵥ y) i ≤ A := by
    intro i
    rw [div_le_iff₀ (hMy i)]
    calc (M *ᵥ x) i = ∑ j, M i j * x j := rfl
      _ ≤ ∑ j, M i j * (A * y j) := Finset.sum_le_sum fun j _ => by
          apply mul_le_mul_of_nonneg_left _ (hX.nonneg M hM i j)
          exact (div_le_iff₀ (hy j)).mp (le_ciSup_fin (fun k => x k / y k) j)
      _ = A * (M *ᵥ y) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hle2 : ∀ k, (M *ᵥ y) k / (M *ᵥ x) k ≤ B := by
    intro k
    rw [div_le_iff₀ (hMx k)]
    calc (M *ᵥ y) k = ∑ j, M k j * y j := rfl
      _ ≤ ∑ j, M k j * (B * x j) := Finset.sum_le_sum fun j _ => by
          apply mul_le_mul_of_nonneg_left _ (hX.nonneg M hM k j)
          exact (div_le_iff₀ (hx j)).mp (le_ciSup_fin (fun j => y j / x j) j)
      _ = B * (M *ᵥ x) k := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  calc hilbertMetric (M *ᵥ x) (M *ᵥ y) ≤ Real.log (A * B) :=
        hilbertMetric_le_of_mul_le hMx hMy fun i k =>
          mul_le_mul (hle1 i) (hle2 k) (div_pos (hMy k) (hMx k)).le hA.le
    _ = hilbertMetric x y := Real.log_mul hA.ne' hB.ne'

/-! ### Uniform entry-ratio bound for `q`-fold products -/

private noncomputable def maxEntry (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ i, ⨆ j, M i j

private lemma le_maxEntry (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M i j ≤ maxEntry M :=
  (le_ciSup ((Set.finite_range _).bddAbove) j).trans
    (le_ciSup (f := fun i => ⨆ j, M i j) ((Set.finite_range _).bddAbove) i)

private lemma maxEntry_pos [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X) :
    0 < maxEntry M := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  obtain ⟨j, hj⟩ := exists_pos_in_row hX hM i₀
  exact lt_of_lt_of_le hj (le_maxEntry M i₀ j)

private lemma mul_maxEntry_le_of_pos [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ X)
    {i j : Fin n} (hij : 0 < M i j) :
    R * maxEntry M ≤ M i j := by
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun a => ⨆ b, M a b)
  obtain ⟨l, hl⟩ := exists_eq_ciSup_of_finite (f := fun b => M k b)
  have hmax : maxEntry M = M k l := by
    unfold maxEntry
    rw [← hk, ← hl]
  rw [hmax]
  exact hX.ratio M hM i j k l hij

private noncomputable def prodMax (l : List (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  (l.map maxEntry).prod

private lemma list_prod_bounds [Nonempty (Fin n)] {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) :
    ∀ l : List (Matrix (Fin n) (Fin n) ℝ), l ≠ [] → (∀ M ∈ l, M ∈ X) →
      0 < prodMax l ∧
      (∀ i j, l.prod i j ≤ (n : ℝ) ^ (l.length - 1) * prodMax l) ∧
      (∀ i j, 0 < l.prod i j → R ^ l.length * prodMax l ≤ l.prod i j) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons M t ih =>
    intro _ hmem
    have hM : M ∈ X := hmem M List.mem_cons_self
    have hMmax : 0 < maxEntry M := maxEntry_pos hX hM
    cases t with
    | nil =>
      refine ⟨by simpa [prodMax] using hMmax, fun i j => ?_, fun i j hij => ?_⟩
      · simpa [prodMax] using le_maxEntry M i j
      · simpa [prodMax] using mul_maxEntry_le_of_pos hX hM (by simpa using hij)
    | cons N u =>
      have ht_ne : N :: u ≠ [] := List.cons_ne_nil N u
      have ht_mem : ∀ A ∈ N :: u, A ∈ X := fun A hA => hmem A (List.mem_cons_of_mem M hA)
      obtain ⟨hpm_pos, hupper, hlower⟩ := ih ht_ne ht_mem
      have ht_nonneg : ∀ i j, 0 ≤ (N :: u).prod i j :=
        list_prod_nonneg (N :: u) (fun A hA => hX.nonneg A (ht_mem A hA))
      have hprodMax_cons : prodMax (M :: N :: u) = maxEntry M * prodMax (N :: u) := by
        simp [prodMax]
      refine ⟨by rw [hprodMax_cons]; exact mul_pos hMmax hpm_pos, fun i j => ?_, fun i j hij => ?_⟩
      · rw [List.prod_cons, Matrix.mul_apply, hprodMax_cons]
        have hlen : (M :: N :: u).length - 1 = (N :: u).length - 1 + 1 := by simp
        rw [hlen, pow_succ']
        calc ∑ k : Fin n, M i k * (N :: u).prod k j
            ≤ ∑ _k : Fin n, maxEntry M * ((n : ℝ) ^ ((N :: u).length - 1) * prodMax (N :: u)) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul (le_maxEntry M i k) (hupper k j) (ht_nonneg k j) hMmax.le
          _ = (n : ℝ) * (maxEntry M * ((n : ℝ) ^ ((N :: u).length - 1) * prodMax (N :: u))) := by
              simp
          _ = (n : ℝ) * (n : ℝ) ^ ((N :: u).length - 1) * (maxEntry M * prodMax (N :: u)) := by
              ring
      · rw [List.prod_cons, Matrix.mul_apply] at hij ⊢
        have hex : ∃ k : Fin n, 0 < M i k * (N :: u).prod k j := by
          by_contra hno
          push Not at hno
          have hsum0 : ∑ k : Fin n, M i k * (N :: u).prod k j = 0 :=
            Finset.sum_eq_zero fun k _ =>
              le_antisymm (hno k) (mul_nonneg (hX.nonneg M hM i k) (ht_nonneg k j))
          linarith
        obtain ⟨k, hk⟩ := hex
        have hMik : 0 < M i k := pos_of_mul_pos_left hk (ht_nonneg k j)
        have htkj : 0 < (N :: u).prod k j := pos_of_mul_pos_right hk (hX.nonneg M hM i k)
        have h1 : R * maxEntry M ≤ M i k := mul_maxEntry_le_of_pos hX hM hMik
        have h2 : R ^ (N :: u).length * prodMax (N :: u) ≤ (N :: u).prod k j := hlower k j htkj
        have hterm : R ^ (M :: N :: u).length * prodMax (M :: N :: u) ≤
            M i k * (N :: u).prod k j := by
          rw [hprodMax_cons, List.length_cons, pow_succ']
          calc R * R ^ (N :: u).length * (maxEntry M * prodMax (N :: u))
              = (R * maxEntry M) * (R ^ (N :: u).length * prodMax (N :: u)) := by ring
            _ ≤ M i k * (N :: u).prod k j :=
                mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hX.pos_R.le _) hpm_pos.le)
                  (hX.nonneg M hM i k)
        exact hterm.trans (Finset.single_le_sum
          (fun a _ => mul_nonneg (hX.nonneg M hM i a) (ht_nonneg a j)) (mem_univ k))

private lemma block_entry_ratio (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R)
    (Ms : Fin q → Matrix (Fin n) (Fin n) ℝ) (hMs : ∀ k, Ms k ∈ X) :
    ∀ i j k l, (R ^ q / (n : ℝ) ^ (q - 1)) * (List.ofFn Ms).prod k l ≤ (List.ofFn Ms).prod i j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : List.ofFn Ms ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_ofFn, List.length_nil] at this
    have := hX.pos_q; omega
  have hmem : ∀ M ∈ List.ofFn Ms, M ∈ X := by
    intro M hM
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM
    exact hMs r
  obtain ⟨_, hupper, hlower⟩ := list_prod_bounds hX (List.ofFn Ms) hne hmem
  intro i j k l
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ (q - 1) := pow_pos hn_pos _
  have hlow := hlower i j (hX.primitive Ms hMs i j)
  have hup := hupper k l
  simp only [List.length_ofFn] at hlow hup
  calc (R ^ q / (n : ℝ) ^ (q - 1)) * (List.ofFn Ms).prod k l
      ≤ (R ^ q / (n : ℝ) ^ (q - 1)) * ((n : ℝ) ^ (q - 1) * prodMax (List.ofFn Ms)) :=
        mul_le_mul_of_nonneg_left hup (div_nonneg (pow_nonneg hX.pos_R.le _) hden_pos.le)
    _ = R ^ q * prodMax (List.ofFn Ms) := by field_simp [hden_pos.ne']
    _ ≤ (List.ofFn Ms).prod i j := hlow

/-! ### Diameter bound and Birkhoff contraction -/

private lemma mulVec_pos_of_pos_matrix [Nonempty (Fin n)] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 < B i j) {u : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) :
    ∀ i, 0 < (B *ᵥ u) i := by
  have hex : ∃ j, 0 < u j := by
    by_contra hno
    push Not at hno
    apply hu0
    ext j
    exact le_antisymm (hno j) (hu j)
  obtain ⟨j, hj⟩ := hex
  intro i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hB i k).le (hu k))
    ⟨j, mem_univ j, mul_pos (hB i j) hj⟩

private lemma hilbertMetric_diameter [Nonempty (Fin n)] {B : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ∀ i j, 0 < B i j) (hrat : ∀ i j k l, ρ * B k l ≤ B i j)
    {u v : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) (hv : 0 ≤ v) (hv0 : v ≠ 0) :
    hilbertMetric (B *ᵥ u) (B *ᵥ v) ≤ 2 * Real.log (1 / ρ) := by
  have hBu := mulVec_pos_of_pos_matrix hB hu hu0
  have hBv := mulVec_pos_of_pos_matrix hB hv hv0
  have hvec_rat : ∀ (w : Fin n → ℝ), 0 ≤ w → ∀ i k, ρ * (B *ᵥ w) k ≤ (B *ᵥ w) i := by
    intro w hw i k
    calc ρ * (B *ᵥ w) k = ∑ j, (ρ * B k j) * w j := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ j, B i j * w j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrat i j k j) (hw j)
  have hbound : ∀ i k, ((B *ᵥ u) i / (B *ᵥ v) i) * ((B *ᵥ v) k / (B *ᵥ u) k) ≤ (1 / ρ) ^ 2 := by
    intro i k
    have h1 : (B *ᵥ u) i / (B *ᵥ u) k ≤ 1 / ρ := by
      rw [div_le_div_iff₀ (hBu k) hρ, one_mul]
      simpa [mul_comm] using hvec_rat u hu k i
    have h2 : (B *ᵥ v) k / (B *ᵥ v) i ≤ 1 / ρ := by
      rw [div_le_div_iff₀ (hBv i) hρ, one_mul]
      simpa [mul_comm] using hvec_rat v hv i k
    have hrew : ((B *ᵥ u) i / (B *ᵥ v) i) * ((B *ᵥ v) k / (B *ᵥ u) k) =
        ((B *ᵥ u) i / (B *ᵥ u) k) * ((B *ᵥ v) k / (B *ᵥ v) i) := by ring
    rw [hrew, sq]
    exact mul_le_mul h1 h2 (div_pos (hBv k) (hBv i)).le (div_pos one_pos hρ).le
  calc hilbertMetric (B *ᵥ u) (B *ᵥ v) ≤ Real.log ((1 / ρ) ^ 2) :=
        hilbertMetric_le_of_mul_le hBu hBv hbound
    _ = 2 * Real.log (1 / ρ) := by rw [Real.log_pow]; norm_num

/-- Scalar inequality underlying Birkhoff's contraction factor:
`log ((e^z + ρ) / (ρ e^z + 1)) ≤ ((1 - ρ) / (1 + ρ)) * z` for `0 < ρ ≤ 1` and `z ≥ 0`. -/
private lemma log_birkhoff_le {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hz : 0 ≤ z) :
    Real.log ((Real.exp z + ρ) / (ρ * Real.exp z + 1)) ≤ ((1 - ρ) / (1 + ρ)) * z := by
  let h : ℝ → ℝ := fun t =>
    ((1 - ρ) / (1 + ρ)) * t - Real.log (Real.exp t + ρ) + Real.log (ρ * Real.exp t + 1)
  have hderiv : ∀ t : ℝ, HasDerivAt h
      ((1 - ρ) * ρ * (Real.exp t - 1) ^ 2 /
        ((1 + ρ) * (Real.exp t + ρ) * (ρ * Real.exp t + 1))) t := by
    intro t
    have he : 0 < Real.exp t := Real.exp_pos t
    have hden1 : Real.exp t + ρ ≠ 0 := (add_pos he hρ0).ne'
    have hden2 : ρ * Real.exp t + 1 ≠ 0 := (add_pos (mul_pos hρ0 he) one_pos).ne'
    have hden0 : 1 + ρ ≠ 0 := (add_pos one_pos hρ0).ne'
    have hd1 : HasDerivAt (fun s : ℝ => ((1 - ρ) / (1 + ρ)) * s) ((1 - ρ) / (1 + ρ)) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 - ρ) / (1 + ρ))
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (Real.exp s + ρ))
        (Real.exp t / (Real.exp t + ρ)) t :=
      ((Real.hasDerivAt_exp t).add_const ρ).log hden1
    have hd3 : HasDerivAt (fun s : ℝ => Real.log (ρ * Real.exp s + 1))
        (ρ * Real.exp t / (ρ * Real.exp t + 1)) t :=
      (((Real.hasDerivAt_exp t).const_mul ρ).add_const 1).log hden2
    convert (hd1.sub hd2).add hd3 using 1
    field_simp [hden0, hden1, hden2]
    ring
  have hmono : Monotone h := monotone_of_deriv_nonneg
    (fun t => (hderiv t).differentiableAt)
    (fun t => by
      rw [(hderiv t).deriv]
      have h1m : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
      have he : 0 < Real.exp t := Real.exp_pos t
      positivity)
  have h0 : h 0 = 0 := by
    simp [h, add_comm]
  have hle : 0 ≤ h z := h0 ▸ hmono hz
  have hd1 : 0 < Real.exp z + ρ := add_pos (Real.exp_pos z) hρ0
  have hd2 : 0 < ρ * Real.exp z + 1 := add_pos (mul_pos hρ0 (Real.exp_pos z)) one_pos
  rw [Real.log_div hd1.ne' hd2.ne']
  dsimp only [h] at hle
  linarith

/-- **Birkhoff's projective contraction theorem** for a positive matrix `B` with uniform entry
ratio `ρ ∈ (0, 1]`. -/
private lemma hilbertMetric_mulVec_contract [Nonempty (Fin n)] {B : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB : ∀ i j, 0 < B i j) (hrat : ∀ i j k l, ρ * B k l ≤ B i j)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertMetric (B *ᵥ x) (B *ᵥ y) ≤ ((1 - ρ) / (1 + ρ)) * hilbertMetric x y := by
  have hBx : ∀ i, 0 < (B *ᵥ x) i := mulVec_pos_of_pos_matrix hB (fun i => (hx i).le)
    (fun h0 => by obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›; exact (hx i₀).ne' (congrFun h0 i₀))
  have hBy : ∀ i, 0 < (B *ᵥ y) i := mulVec_pos_of_pos_matrix hB (fun i => (hy i).le)
    (fun h0 => by obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›; exact (hy i₀).ne' (congrFun h0 i₀))
  let M : ℝ := ⨆ j, x j / y j
  let m : ℝ := (⨆ j, y j / x j)⁻¹
  have hM_pos : 0 < M := ciSup_div_pos hx hy
  have hm_inv_pos : 0 < ⨆ j, y j / x j := ciSup_div_pos hy hx
  have hm_pos : 0 < m := inv_pos.mpr hm_inv_pos
  have hxy_le : ∀ j, x j ≤ M * y j := fun j =>
    (div_le_iff₀ (hy j)).mp (le_ciSup_fin (fun k => x k / y k) j)
  have hmy_le : ∀ j, m * y j ≤ x j := fun j => by
    have h1 : y j / x j ≤ m⁻¹ := by
      simpa only [m, inv_inv] using le_ciSup_fin (fun k => y k / x k) j
    have h2 : y j ≤ m⁻¹ * x j := (div_le_iff₀ (hx j)).mp h1
    calc m * y j ≤ m * (m⁻¹ * x j) := mul_le_mul_of_nonneg_left h2 hm_pos.le
      _ = x j := by rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hm_le_M : m ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    have h1 := hmy_le i₀
    have h2 := hxy_le i₀
    nlinarith [hy i₀]
  have hd_eq : hilbertMetric x y = Real.log (M / m) := by
    unfold hilbertMetric
    rw [Real.log_div hM_pos.ne' hm_pos.ne']
    have : Real.log m = -Real.log (⨆ j, y j / x j) := Real.log_inv _
    linarith
  rcases hm_le_M.eq_or_lt with hEq | hlt
  · have hsmul : ∀ i, (B *ᵥ x) i = m * (B *ᵥ y) i := by
      intro i
      have hxy_eq : ∀ j, x j = m * y j := fun j =>
        le_antisymm (hEq ▸ hxy_le j) (hmy_le j)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hxy_eq j]; ring
    rw [hilbertMetric_eq_zero_of_smul hm_pos hBy hsmul]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hρ1) (add_pos one_pos hρ0).le)
      (hilbertMetric_nonneg hx hy)
  · obtain ⟨j₁, hj₁⟩ := exists_eq_ciSup_of_finite (f := fun j => x j / y j)
    obtain ⟨j₂, hj₂⟩ := exists_eq_ciSup_of_finite (f := fun j => y j / x j)
    let p : Fin n → ℝ := fun j => x j - m * y j
    let qv : Fin n → ℝ := fun j => M * y j - x j
    have hp_nn : 0 ≤ p := fun j => sub_nonneg.mpr (hmy_le j)
    have hq_nn : 0 ≤ qv := fun j => sub_nonneg.mpr (hxy_le j)
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 : x j₁ = m * y j₁ := sub_eq_zero.mp (congrFun h0 j₁)
      have h2 : x j₁ / y j₁ = M := hj₁
      have h3 : x j₁ = M * y j₁ := (div_eq_iff (hy j₁).ne').mp h2
      nlinarith [hy j₁]
    have hq_ne : qv ≠ 0 := by
      intro h0
      have h1 : M * y j₂ = x j₂ := sub_eq_zero.mp (congrFun h0 j₂)
      have h2 : y j₂ / x j₂ = m⁻¹ := by rw [hj₂]; simp [m]
      have h3 : x j₂ = m * y j₂ := by
        have := (div_eq_iff (hx j₂).ne').mp h2
        field_simp [hm_pos.ne'] at this
        linarith
      nlinarith [hy j₂]
    let P : Fin n → ℝ := B *ᵥ p
    let Q : Fin n → ℝ := B *ᵥ qv
    have hP_pos : ∀ i, 0 < P i := mulVec_pos_of_pos_matrix hB hp_nn hp_ne
    have hQ_pos : ∀ i, 0 < Q i := mulVec_pos_of_pos_matrix hB hq_nn hq_ne
    have hPQ_y : ∀ i, P i + Q i = (M - m) * (B *ᵥ y) i := by
      intro i
      simp only [P, Q, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [p, qv]; ring
    have hPQ_x : ∀ i, M * P i + m * Q i = (M - m) * (B *ᵥ x) i := by
      intro i
      simp only [P, Q, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [p, qv]; ring
    let r : Fin n → ℝ := fun i => P i / Q i
    have hr_pos : ∀ i, 0 < r i := fun i => div_pos (hP_pos i) (hQ_pos i)
    have hratio_B : ∀ i, (B *ᵥ x) i / (B *ᵥ y) i = (M * r i + m) / (r i + 1) := by
      intro i
      have hMm : M - m ≠ 0 := (sub_pos.mpr hlt).ne'
      have hx_eq : (B *ᵥ x) i = (M * P i + m * Q i) / (M - m) := by
        rw [hPQ_x i]; field_simp [hMm]
      have hy_eq : (B *ᵥ y) i = (P i + Q i) / (M - m) := by
        rw [hPQ_y i]; field_simp [hMm]
      rw [hx_eq, hy_eq]
      dsimp only [r]
      have hPQi : P i + Q i ≠ 0 := (add_pos (hP_pos i) (hQ_pos i)).ne'
      have hQi : Q i ≠ 0 := (hQ_pos i).ne'
      field_simp [hMm, hPQi, hQi]
    have hP_rat : ∀ i k, ρ * P i ≤ P k := fun i k => by
      calc ρ * P i = ∑ j, (ρ * B i j) * p j := by
            simp only [P, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ j, B k j * p j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrat k j i j) (hp_nn j)
    have hQ_rat : ∀ i k, ρ * Q k ≤ Q i := fun i k => by
      calc ρ * Q k = ∑ j, (ρ * B k j) * qv j := by
            simp only [Q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ j, B i j * qv j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrat i j k j) (hq_nn j)
    have hr_rat : ∀ i k, ρ ^ 2 * r i ≤ r k := by
      intro i k
      dsimp only [r]
      have hmul : (ρ * P i) * (ρ * Q k) ≤ P k * Q i :=
        mul_le_mul (hP_rat i k) (hQ_rat i k) (mul_nonneg hρ0.le (hQ_pos k).le) (hP_pos k).le
      rw [mul_div_assoc', div_le_div_iff₀ (hQ_pos i) (hQ_pos k)]
      nlinarith
    let d : ℝ := hilbertMetric x y
    have hd_nn : 0 ≤ d := hilbertMetric_nonneg hx hy
    let t : ℝ := M / m
    have ht_gt1 : 1 < t := (one_lt_div hm_pos).mpr hlt
    let s : ℝ := Real.exp (d / 2)
    have hs_pos : 0 < s := Real.exp_pos _
    have hs_sq : s ^ 2 = t := by
      dsimp only [s, d, t]
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (Real.log (M / m) / 2) = Real.log (M / m) := by
        push_cast; ring
      rw [hd_eq, this, Real.exp_log (div_pos hM_pos hm_pos)]
    have hpair : ∀ i k,
        ((B *ᵥ x) i / (B *ᵥ y) i) * ((B *ᵥ y) k / (B *ᵥ x) k) ≤
          ((s + ρ) / (ρ * s + 1)) ^ 2 := by
      intro i k
      have hrew : ((B *ᵥ x) i / (B *ᵥ y) i) * ((B *ᵥ y) k / (B *ᵥ x) k) =
          ((t * r i + 1) / (r i + 1)) * ((r k + 1) / (t * r k + 1)) := by
        have hxi := hratio_B i
        have hxk := hratio_B k
        have hinvk : (B *ᵥ y) k / (B *ᵥ x) k = (r k + 1) / (M * r k + m) := by
          rw [← inv_div, hxk, inv_div]
        rw [hxi, hinvk]
        dsimp only [t]
        have hri1 : r i + 1 ≠ 0 := (add_pos (hr_pos i) one_pos).ne'
        have hM1 : M * r k + m ≠ 0 := (add_pos (mul_pos hM_pos (hr_pos k)) hm_pos).ne'
        have ht1 : M / m * r k + 1 ≠ 0 :=
          (add_pos (mul_pos (div_pos hM_pos hm_pos) (hr_pos k)) one_pos).ne'
        field_simp [hm_pos.ne', hri1, hM1, ht1]
      rw [hrew]
      let u := r k
      have hu_pos : 0 < u := hr_pos k
      have hstep1 : (t * r i + 1) / (r i + 1) ≤ (t * u + ρ ^ 2) / (u + ρ ^ 2) := by
        rw [div_le_div_iff₀ (add_pos (hr_pos i) one_pos) (add_pos hu_pos (pow_pos hρ0 2))]
        have hdiff : (t * u + ρ ^ 2) * (r i + 1) - (t * r i + 1) * (u + ρ ^ 2) =
            (t - 1) * (u - ρ ^ 2 * r i) := by ring
        have hnn : 0 ≤ (t - 1) * (u - ρ ^ 2 * r i) :=
          mul_nonneg (sub_nonneg.mpr ht_gt1.le) (sub_nonneg.mpr (hr_rat i k))
        linarith
      have hstep2 : ((t * u + ρ ^ 2) / (u + ρ ^ 2)) * ((u + 1) / (t * u + 1)) ≤
          ((s + ρ) / (ρ * s + 1)) ^ 2 := by
        have hden_pos :
            0 < (u + ρ ^ 2) * (t * u + 1) :=
          mul_pos (add_pos hu_pos (pow_pos hρ0 2)) (add_pos (mul_pos (by linarith) hu_pos) one_pos)
        rw [div_mul_div_comm, div_pow,
          div_le_div_iff₀ hden_pos (pow_pos (add_pos (mul_pos hρ0 hs_pos) one_pos) 2)]
        have hid : (s + ρ) ^ 2 * ((u + ρ ^ 2) * (t * u + 1)) -
            (t * u + ρ ^ 2) * (u + 1) * (ρ * s + 1) ^ 2 =
            (t - 1) * (1 - ρ ^ 2) * (s * u - ρ) ^ 2 := by
          rw [← hs_sq]; ring
        have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
        have hnn : 0 ≤ (t - 1) * (1 - ρ ^ 2) * (s * u - ρ) ^ 2 := by
          have : 0 ≤ t - 1 := by linarith
          positivity
        linarith
      have hpos_rhs : 0 ≤ (u + 1) / (t * u + 1) :=
        div_nonneg (add_pos hu_pos one_pos).le (add_pos (mul_pos (by linarith) hu_pos) one_pos).le
      exact (mul_le_mul_of_nonneg_right hstep1 hpos_rhs).trans hstep2
    have hlog := hilbertMetric_le_of_mul_le hBx hBy hpair
    have hlog2 : Real.log (((s + ρ) / (ρ * s + 1)) ^ 2) =
        2 * Real.log ((Real.exp (d / 2) + ρ) / (ρ * Real.exp (d / 2) + 1)) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [hlog2] at hlog
    have hbir := log_birkhoff_le hρ0 hρ1 (by linarith : 0 ≤ d / 2)
    linarith

/-! ### Block decomposition of `forwardProduct` -/

private def block (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (s k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn (fun r : Fin k => A (s + (k - 1 - r.val)))).prod

private lemma forwardProduct_add (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (s k : ℕ) :
    forwardProduct A (s + k) = block A s k * forwardProduct A s := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have hblk : block A s (k + 1) = A (s + k) * block A s k := by
      unfold block
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
      congr 2
      congr 1
      funext r
      congr 2
      omega
    rw [← Nat.add_assoc, forwardProduct, ih, hblk, Matrix.mul_assoc]

/-! ### Main theorems -/

/-- **Uniform geometric contraction** (Cohen 1982, p. 482, after Golubitsky, Keeler and
Rothschild 1975). -/
public theorem hilbertMetric_forwardProduct_le (hn : 0 < n)
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ K < 1 ∧
      ∀ A : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ t, A t ∈ X) →
        ∀ u v : Fin n → ℝ, 0 ≤ u → u ≠ 0 → 0 ≤ v → v ≠ 0 → ∀ t, q ≤ t →
          (∀ i, 0 < (forwardProduct A t *ᵥ u) i) ∧ (∀ i, 0 < (forwardProduct A t *ᵥ v) i) ∧
          hilbertMetric (forwardProduct A t *ᵥ u) (forwardProduct A t *ᵥ v) ≤ D * K ^ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hXne : X.Nonempty
  · have hR1 : R ≤ 1 := ratio_le_one_of_nonempty hX hXne
    let ρ : ℝ := R ^ q / (n : ℝ) ^ (q - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hρ0 : 0 < ρ := div_pos (pow_pos hX.pos_R q) (pow_pos hn_pos (q - 1))
    have hρ1 : ρ ≤ 1 := by
      rw [div_le_one (pow_pos hn_pos (q - 1))]
      have h1 : R ^ q ≤ 1 := pow_le_one₀ hX.pos_R.le hR1
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (q - 1) := one_le_pow₀ (by exact_mod_cast hn)
      linarith
    let τ : ℝ := max ((1 - ρ) / (1 + ρ)) (1 / 2)
    have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hτ_lt1 : τ < 1 := max_lt (by
      rw [div_lt_one (add_pos one_pos hρ0)]; linarith) (by norm_num)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hX.pos_q
    let K : ℝ := τ ^ ((q : ℝ)⁻¹)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos hτ_pos _
    have hK_lt1 : K < 1 := Real.rpow_lt_one hτ_pos.le hτ_lt1 (inv_pos.mpr hq_pos)
    have hKq : K ^ q = τ := by
      dsimp only [K]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le, inv_mul_cancel₀ hq_pos.ne',
        Real.rpow_one]
    let diam : ℝ := 2 * Real.log (1 / ρ) + 1
    have hdiam_pos : 0 < diam := by
      have hlog_nn : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
      linarith
    let D : ℝ := diam / K ^ (2 * q)
    have hD_pos : 0 < D := div_pos hdiam_pos (pow_pos hK_pos _)
    refine ⟨D, K, hD_pos, hK_pos, hK_lt1, fun A hA u v hu hu0 hv hv0 t ht => ?_⟩
    have hpos_ge : ∀ s, q ≤ s →
        (∀ i, 0 < (forwardProduct A s *ᵥ u) i) ∧ (∀ i, 0 < (forwardProduct A s *ᵥ v) i) := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      clear hs
      induction k with
      | zero =>
        have hq_eq : forwardProduct A (q + 0) = block A 0 q := by
          simpa [forwardProduct] using forwardProduct_add A 0 q
        have hB : ∀ i j, 0 < block A 0 q i j :=
          hX.primitive _ (fun _ => hA _)
        rw [hq_eq]
        exact ⟨mulVec_pos_of_pos_matrix hB hu hu0, mulVec_pos_of_pos_matrix hB hv hv0⟩
      | succ k ih =>
        rw [← Nat.add_assoc, forwardProduct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact ⟨mulVec_pos_of_mem hX (hA _) ih.1, mulVec_pos_of_mem hX (hA _) ih.2⟩
    refine ⟨(hpos_ge t ht).1, (hpos_ge t ht).2, ?_⟩
    have hstep_nonexp : ∀ s r, q ≤ s →
        hilbertMetric (forwardProduct A (s + r) *ᵥ u) (forwardProduct A (s + r) *ᵥ v) ≤
          hilbertMetric (forwardProduct A s *ᵥ u) (forwardProduct A s *ᵥ v) := by
      intro s r hs
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, forwardProduct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (hilbertMetric_mulVec_nonexpansive hX (hA _)
          (hpos_ge (s + r) (Nat.le_add_right_of_le hs)).1
          (hpos_ge (s + r) (Nat.le_add_right_of_le hs)).2).trans ih
    have hstep_blocks : ∀ m, 1 ≤ m →
        hilbertMetric (forwardProduct A (m * q) *ᵥ u) (forwardProduct A (m * q) *ᵥ v) ≤
          τ ^ (m - 1) * diam := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [zero_add, one_mul, Nat.sub_self, pow_zero]
          have hq_eq : forwardProduct A q = block A 0 q := by
            simpa [forwardProduct] using forwardProduct_add A 0 q
          rw [hq_eq]
          have hB := hX.primitive (fun r : Fin q => A (0 + (q - 1 - r.val))) (fun _ => hA _)
          have hrat := block_entry_ratio hn hX
            (fun r : Fin q => A (0 + (q - 1 - r.val))) (fun _ => hA _)
          have hd := hilbertMetric_diameter hρ0 hB hrat hu hu0 hv hv0
          dsimp only [diam, block]; linarith
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hadd : (m + 1) * q = m * q + q := by ring
          rw [hadd, forwardProduct_add A (m * q) q, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hB := hX.primitive (fun r : Fin q => A (m * q + (q - 1 - r.val))) (fun _ => hA _)
          have hrat := block_entry_ratio hn hX
            (fun r : Fin q => A (m * q + (q - 1 - r.val))) (fun _ => hA _)
          have hmq : q ≤ m * q := Nat.le_mul_of_pos_left q hm1
          have hcon := hilbertMetric_mulVec_contract hρ0 hρ1 hB hrat
            (hpos_ge (m * q) hmq).1 (hpos_ge (m * q) hmq).2
          have hτ_ge : (1 - ρ) / (1 + ρ) ≤ τ := le_max_left _ _
          have hd_nn := hilbertMetric_nonneg (hpos_ge (m * q) hmq).1 (hpos_ge (m * q) hmq).2
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ', mul_assoc]
          calc hilbertMetric (block A (m * q) q *ᵥ (forwardProduct A (m * q) *ᵥ u))
                  (block A (m * q) q *ᵥ (forwardProduct A (m * q) *ᵥ v))
              ≤ ((1 - ρ) / (1 + ρ)) *
                  hilbertMetric (forwardProduct A (m * q) *ᵥ u) (forwardProduct A (m * q) *ᵥ v) :=
                hcon
            _ ≤ τ * hilbertMetric (forwardProduct A (m * q) *ᵥ u)
                  (forwardProduct A (m * q) *ᵥ v) :=
                mul_le_mul_of_nonneg_right hτ_ge hd_nn
            _ ≤ τ * (τ ^ (m - 1) * diam) := mul_le_mul_of_nonneg_left (ih hm1) hτ_pos.le
    let m := t / q
    let r := t % q
    have hm1 : 1 ≤ m := Nat.div_pos ht hX.pos_q
    have htr : t = m * q + r := by
      have hdm := Nat.div_add_mod t q
      rw [mul_comm] at hdm
      exact hdm.symm
    have hr_lt : r < q := Nat.mod_lt t hX.pos_q
    have hmq : q ≤ m * q := Nat.le_mul_of_pos_left q hm1
    have hdist_le : hilbertMetric (forwardProduct A t *ᵥ u) (forwardProduct A t *ᵥ v) ≤
        τ ^ (m - 1) * diam := by
      rw [htr]
      exact (hstep_nonexp (m * q) r hmq).trans (hstep_blocks m hm1)
    have hexp_le : t ≤ (m - 1) * q + 2 * q := by
      have : (m - 1) * q + q = m * q := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
      omega
    have hpow_le : τ ^ (m - 1) ≤ K ^ t / K ^ (2 * q) := by
      rw [le_div_iff₀ (pow_pos hK_pos _), ← hKq, ← pow_mul, ← pow_add]
      rw [show q * (m - 1) + 2 * q = (m - 1) * q + 2 * q by ring]
      exact pow_le_pow_of_le_one hK_pos.le hK_lt1.le hexp_le
    calc hilbertMetric (forwardProduct A t *ᵥ u) (forwardProduct A t *ᵥ v)
        ≤ τ ^ (m - 1) * diam := hdist_le
      _ ≤ (K ^ t / K ^ (2 * q)) * diam := mul_le_mul_of_nonneg_right hpow_le hdiam_pos.le
      _ = D * K ^ t := by dsimp only [D]; ring
  · refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, fun A hA => ?_⟩
    exact absurd ⟨A 0, hA 0⟩ hXne

private lemma norm_normalize_sub_le [Nonempty (Fin n)] {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ‖normalize x - normalize y‖ ≤ Real.exp (hilbertMetric x y) - 1 := by
  have hSx : 0 < ∑ i, |x i| := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    exact Finset.sum_pos (fun i _ => abs_pos.mpr (hx i).ne') ⟨i₀, mem_univ i₀⟩
  have hSy : 0 < ∑ i, |y i| := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    exact Finset.sum_pos (fun i _ => abs_pos.mpr (hy i).ne') ⟨i₀, mem_univ i₀⟩
  let u := normalize x
  let v := normalize y
  have hu_pos : ∀ i, 0 < u i := fun i => mul_pos (inv_pos.mpr hSx) (hx i)
  have hv_pos : ∀ i, 0 < v i := fun i => mul_pos (inv_pos.mpr hSy) (hy i)
  have hu_sum : ∑ i, u i = 1 := by
    have hrew : ∀ i, u i = (∑ j, |x j|)⁻¹ * |x i| := fun i => by
      simp [u, normalize, abs_of_pos (hx i)]
    simp_rw [hrew, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hSx.ne'
  have hv_sum : ∑ i, v i = 1 := by
    have hrew : ∀ i, v i = (∑ j, |y j|)⁻¹ * |y i| := fun i => by
      simp [v, normalize, abs_of_pos (hy i)]
    simp_rw [hrew, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hSy.ne'
  have hu_le1 : ∀ i, u i ≤ 1 := fun i =>
    hu_sum ▸ Finset.single_le_sum (fun j _ => (hu_pos j).le) (mem_univ i)
  have hv_le1 : ∀ i, v i ≤ 1 := fun i =>
    hv_sum ▸ Finset.single_le_sum (fun j _ => (hv_pos j).le) (mem_univ i)
  let E := Real.exp (hilbertMetric x y)
  have hE_eq : E = (⨆ a, x a / y a) * (⨆ b, y b / x b) := by
    dsimp only [E, hilbertMetric]
    rw [Real.exp_add, Real.exp_log (ciSup_div_pos hx hy), Real.exp_log (ciSup_div_pos hy hx)]
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (hilbertMetric_nonneg hx hy)
  have hcross : ∀ i k, u i * v k ≤ E * v i * u k := by
    intro i k
    have h1 : x i / y i ≤ ⨆ a, x a / y a := le_ciSup_fin (fun a => x a / y a) i
    have h2 : y k / x k ≤ ⨆ b, y b / x b := le_ciSup_fin (fun b => y b / x b) k
    have hmul : (x i / y i) * (y k / x k) ≤ E := by
      rw [hE_eq]
      exact mul_le_mul h1 h2 (div_pos (hy k) (hx k)).le (ciSup_div_pos hx hy).le
    have hxy : x i * y k ≤ E * y i * x k := by
      have hpos : 0 < y i * x k := mul_pos (hy i) (hx k)
      rw [div_mul_div_comm, div_le_iff₀ hpos] at hmul
      linarith
    have hscale := mul_le_mul_of_nonneg_left hxy
      (mul_nonneg (inv_nonneg.mpr hSx.le) (inv_nonneg.mpr hSy.le))
    dsimp only [u, v, normalize, Pi.smul_apply, smul_eq_mul]
    linarith
  have hu_le_Ev : ∀ i, u i ≤ E * v i := by
    intro i
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) => hcross i k
    simp_rw [← Finset.mul_sum, hv_sum, hu_sum, mul_one] at hsum
    exact hsum
  have hv_le_Eu : ∀ i, v i ≤ E * u i := by
    intro i
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) => hcross k i
    have hlhs : ∑ k : Fin n, u k * v i = v i := by
      rw [← Finset.sum_mul, hu_sum, one_mul]
    have hrhs : ∑ k : Fin n, E * v k * u i = E * u i := by
      calc ∑ k : Fin n, E * v k * u i = E * u i * ∑ k : Fin n, v k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = E * u i := by rw [hv_sum, mul_one]
    linarith
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hE_ge1)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := hu_le_Ev i
  have h2 := hv_le_Eu i
  have h3 := hu_le1 i
  have h4 := hv_le1 i
  constructor <;> nlinarith

/-- **Weak ergodicity** (López 1961; Cohen 1977, p. 19; Cohen 1982, §3). -/
public theorem tendsto_normalize_sub (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) {u v : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) (hv : 0 ≤ v)
    (hv0 : v ≠ 0) :
    Tendsto (fun t => ‖normalize (forwardProduct A t *ᵥ u) - normalize (forwardProduct A t *ᵥ v)‖)
      atTop (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨D, K, hD, hK0, hK1, hbound⟩ := hilbertMetric_forwardProduct_le hn hX
  have hlim_pow : Tendsto (fun t : ℕ => D * K ^ t) atTop (𝓝 (D * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hK0.le hK1).const_mul D
  have hlim_exp : Tendsto (fun t : ℕ => Real.exp (D * K ^ t) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => Real.exp (D * K ^ t) - 1) atTop (𝓝 (Real.exp (D * 0) - 1)) :=
      (Real.continuous_exp.tendsto _ |>.comp hlim_pow).sub tendsto_const_nhds
    simpa [mul_zero, Real.exp_zero, sub_self] using h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_exp
  filter_upwards [eventually_ge_atTop q] with t ht
  obtain ⟨hpu, hpv, hdist⟩ := hbound A hA u v hu hu0 hv hv0 t ht
  exact (norm_normalize_sub_le hpu hpv).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hdist) 1)

end Domains.Biology.Ecology.WeakErgodicity
