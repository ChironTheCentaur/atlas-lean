/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.MultipleZeta.OddSquareStrictSums
public import MathlibExt.NumberTheory.MultipleZeta.Series

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Sort
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Weakly nested sums of reciprocal odd squares and multiple zeta-star values `ζ⋆({2}^k)`

This module proves Theorems 1 and 2 of Serge Iovleff, *About Some Nested Sums of Reciprocal
Squared Numbers*, INTEGERS 26 (2026), Article A114:

1. For every `k : ℕ`,
   `∑_{i₁ ≥ ⋯ ≥ i_k ≥ 1} ∏_{j=1}^k 1 / (2 i_j - 1)^2 = (π / 2)^{2k} sec^{(2k)}(0) / (2k)!`.
2. For every `k : ℕ`,
   `ζ⋆({2}^k) = 2 π^{2k} |(2^{2k - 1} - 1) B_{2k}| / (2k)! = 2 (1 - 2^{1 - 2k}) ζ(2k)`.

Both identities follow uniformly from the elementary/complete homogeneous symmetric inverse
identity `∑_{j=0}^k (-1)^j e_j(w) h_{k-j}(w) = δ_{k,0}` for any nonnegative summable weight
sequence `w : ℕ → ℝ`, combined with Euler's sine/cosine products, Leibniz differentiation of
`cos(x) * sec(x) = 1`, and the formal power series identity
`(2 B'(X) - B'(2X)) (e^X - e^{-X}) = 2 X` for Bernoulli numbers.
-/

open Filter Finset FormalMultilinearSeries
open scoped ENNReal Nat Topology

namespace MetaMathlibExt.NestedReciprocalSquareSums

section SymmetricCauchyInverse

/-- Finite elementary symmetric sum `e_k(w_0, …, w_{N-1})`. -/
private noncomputable def eFin (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | N + 1, k + 1 => eFin w N (k + 1) + w N * eFin w N k

/-- Finite complete homogeneous symmetric sum `h_k(w_0, …, w_{N-1})`. -/
private noncomputable def hFin (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | N + 1, k + 1 => hFin w N (k + 1) + w N * hFin w (N + 1) k

private lemma eFin_zero_right (w : ℕ → ℝ) (N : ℕ) : eFin w N 0 = 1 := by
  cases N <;> rfl

private lemma hFin_zero_zero (w : ℕ → ℝ) : hFin w 0 0 = 1 := by simp [hFin]

private lemma hFin_zero_succ (w : ℕ → ℝ) (k : ℕ) : hFin w 0 (k + 1) = 0 := by simp [hFin]

private lemma hFin_succ_zero (w : ℕ → ℝ) (N : ℕ) : hFin w (N + 1) 0 = 1 := by simp [hFin]

private lemma hFin_succ_succ (w : ℕ → ℝ) (N k : ℕ) :
    hFin w (N + 1) (k + 1) = hFin w N (k + 1) + w N * hFin w (N + 1) k := by
  rw [hFin]

private lemma hFin_zero_right (w : ℕ → ℝ) (N : ℕ) : hFin w N 0 = 1 := by
  cases N with
  | zero => exact hFin_zero_zero w
  | succ N => exact hFin_succ_zero w N

private lemma coeff_mul_C_mul_X {R : Type*} [CommRing R] (f : PowerSeries R) (c : R) (m : ℕ) :
    PowerSeries.coeff m (f * (PowerSeries.C c * PowerSeries.X)) =
      match m with
      | 0 => 0
      | k + 1 => c * PowerSeries.coeff k f := by
  have hrew : f * (PowerSeries.C c * PowerSeries.X) = PowerSeries.C c * (f * PowerSeries.X) := by
    ring
  rw [hrew, PowerSeries.coeff_C_mul]
  cases m with
  | zero => simp [PowerSeries.coeff_zero_mul_X]
  | succ k => simp [PowerSeries.coeff_succ_mul_X]

/-- Finite inverse identity `∑_{j=0}^k (-1)^j eFin w N j * hFin w N (k - j) = δ_{k,0}`,
proved via formal power series multiplication by `(1 - w_N X)`. -/
private theorem sum_eFin_hFin_eq (w : ℕ → ℝ) (N k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * eFin w N j * hFin w N (k - j) =
      if k = 0 then 1 else 0 := by
  let E : ℕ → PowerSeries ℝ := fun n => PowerSeries.mk fun j => (-1 : ℝ) ^ j * eFin w n j
  let H : ℕ → PowerSeries ℝ := fun n => PowerSeries.mk fun j => hFin w n j
  have hEH : ∀ n : ℕ, E n * H n = 1 := by
    intro n
    induction n with
    | zero =>
      ext m
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
      cases m with
      | zero => simp [E, H, eFin, hFin_zero_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
        rcases eq_or_ne p.1 0 with h1 | h1
        · have h2 : p.2 ≠ 0 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero h2 with ⟨r, hr⟩
          simp [H, hr, hFin_zero_succ]
        · rcases Nat.exists_eq_succ_of_ne_zero h1 with ⟨r, hr⟩
          simp [E, hr, eFin]
    | succ n ih =>
      have hE_step : E (n + 1) = E n * (1 - PowerSeries.C (w n) * PowerSeries.X) := by
        ext m
        rw [mul_sub, mul_one, map_sub, coeff_mul_C_mul_X]
        cases m with
        | zero => simp [E, eFin_zero_right]
        | succ m =>
          simp only [E, PowerSeries.coeff_mk, eFin]
          rw [pow_succ]; ring
      have hH_step : H (n + 1) * (1 - PowerSeries.C (w n) * PowerSeries.X) = H n := by
        ext m
        rw [mul_sub, mul_one, map_sub, coeff_mul_C_mul_X]
        cases m with
        | zero => simp [H, hFin_zero_right]
        | succ m =>
          simp only [H, PowerSeries.coeff_mk, hFin_succ_succ]; ring
      calc E (n + 1) * H (n + 1)
          = E n * (1 - PowerSeries.C (w n) * PowerSeries.X) * H (n + 1) := by rw [hE_step]
        _ = E n * (H (n + 1) * (1 - PowerSeries.C (w n) * PowerSeries.X)) := by
            rw [mul_assoc, mul_comm (1 - PowerSeries.C (w n) * PowerSeries.X)]
        _ = E n * H n := by rw [hH_step]
        _ = 1 := ih
  have hc := congrArg (PowerSeries.coeff k) (hEH N)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (E N) * PowerSeries.coeff j (H N)) k] at hc
  simpa [E, H] using hc

/-- Bounded strictly decreasing `k`-tuples with entries in `{1, …, N}`. -/
private abbrev StrictBounded (N k : ℕ) :=
  {m : MultipleZeta.StrictDecreasingTuple k // ∀ j : Fin k, (m.1 j : ℕ) ≤ N}

/-- Bounded weakly decreasing `k`-tuples with entries in `{1, …, N}`. -/
private abbrev WeakBounded (N k : ℕ) :=
  {m : MultipleZeta.WeaklyDecreasingTuple k // ∀ j : Fin k, (m.1 j : ℕ) ≤ N}

private noncomputable instance (N k : ℕ) : Fintype (StrictBounded N k) := by
  let f : StrictBounded N k → (Fin k → Fin N) :=
    fun m j => ⟨(m.1.1 j).natPred, by
      have h1 := (m.1.1 j).natPred_add_one
      have h2 := m.2 j
      omega⟩
  refine Fintype.ofInjective f ?_
  intro a b hab
  apply Subtype.ext; apply Subtype.ext; funext j
  have hj := congrFun hab j
  have hval : (a.1.1 j).natPred = (b.1.1 j).natPred := congrArg Fin.val hj
  exact PNat.natPred_injective hval

private noncomputable instance (N k : ℕ) : Fintype (WeakBounded N k) := by
  let f : WeakBounded N k → (Fin k → Fin N) :=
    fun m j => ⟨(m.1.1 j).natPred, by
      have h1 := (m.1.1 j).natPred_add_one
      have h2 := m.2 j
      omega⟩
  refine Fintype.ofInjective f ?_
  intro a b hab
  apply Subtype.ext; apply Subtype.ext; funext j
  have hj := congrFun hab j
  have hval : (a.1.1 j).natPred = (b.1.1 j).natPred := congrArg Fin.val hj
  exact PNat.natPred_injective hval

private lemma sum_strictBounded_eq_eFin (w : ℕ → ℝ) (N k : ℕ) :
    ∑ m : StrictBounded N k, ∏ j : Fin k, w (m.1.1 j).natPred = eFin w N k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      let m₀ : StrictBounded 0 0 := ⟨MultipleZeta.StrictDecreasingTuple.empty, fun j => Fin.elim0 j⟩
      rw [Finset.sum_eq_single m₀]
      · simp [eFin]
      · intro b _ hb; exact (hb (Subtype.ext b.1.eq_empty)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k =>
      have : IsEmpty (StrictBounded 0 (k + 1)) :=
        ⟨fun m => by have := (m.1.1 0).pos; have := m.2 0; omega⟩
      simp [eFin]
  | succ N ihN =>
    cases k with
    | zero =>
      let m₀ : StrictBounded (N + 1) 0 :=
        ⟨MultipleZeta.StrictDecreasingTuple.empty, fun j => Fin.elim0 j⟩
      rw [Finset.sum_eq_single m₀]
      · simp [eFin]
      · intro b _ hb; exact (hb (Subtype.ext b.1.eq_empty)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k =>
      let eSplit : StrictBounded (N + 1) (k + 1) ≃
          StrictBounded N (k + 1) ⊕ StrictBounded N k :=
        { toFun := fun m =>
            if h : (m.1.1 0 : ℕ) ≤ N then
              Sum.inl ⟨m.1, fun j => by
                have hle : (m.1.1 j : ℕ) ≤ (m.1.1 0 : ℕ) := m.1.2.antitone (Fin.zero_le j)
                exact le_trans hle h⟩
            else
              Sum.inr ⟨⟨fun j => m.1.1 j.succ, fun _ _ hij => m.1.2 (Fin.succ_lt_succ_iff.mpr hij)⟩,
                fun j => by
                  have hlt : (m.1.1 j.succ : ℕ) < (m.1.1 0 : ℕ) := m.1.2 (Fin.succ_pos j)
                  have hbd : (m.1.1 0 : ℕ) ≤ N + 1 := m.2 0
                  change (m.1.1 j.succ : ℕ) ≤ N
                  omega⟩
          invFun := fun s =>
            match s with
            | Sum.inl m => ⟨m.1, fun j => (m.2 j).trans (Nat.le_succ N)⟩
            | Sum.inr m =>
              ⟨⟨Fin.cons (α := fun _ => PNat) N.succPNat m.1.1, by
                intro a b
                refine Fin.cases ?_ (fun a' => ?_) a
                · refine Fin.cases (fun hab => (lt_irrefl _ hab).elim) (fun b' _ => ?_) b
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  exact Nat.lt_succ_of_le (m.2 b')
                · refine Fin.cases (fun hab => (Nat.not_lt_zero _ hab).elim) (fun b' hab => ?_) b
                  simp only [Fin.cons_succ]
                  exact m.1.2 (Fin.succ_lt_succ_iff.mp hab)⟩,
                fun j => Fin.cases (by simp) (fun j' => (m.2 j').trans (Nat.le_succ N)) j⟩
          left_inv := fun m => by
            dsimp only
            split_ifs with h
            · rfl
            · apply Subtype.ext; apply Subtype.ext; funext j
              refine Fin.cases ?_ (fun j' => rfl) j
              apply PNat.eq
              have hbd := m.2 0
              simp only [Fin.cons_zero, Nat.succPNat_coe]; omega
          right_inv := fun s => by
            cases s with
            | inl m =>
              dsimp only
              split_ifs with h
              · rfl
              · exact (h (m.2 0)).elim
            | inr m =>
              dsimp only
              split_ifs with h
              · simp at h
              · rfl }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_sum_type, eFin, ← ihN (k + 1), ← ihN k,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      change ∏ j : Fin (k + 1),
          w (PNat.natPred (Fin.cons (α := fun _ => PNat) N.succPNat m.1.1 j)) =
        w N * ∏ j : Fin k, w (m.1.1 j).natPred
      rw [Fin.prod_univ_succ]
      simp

private lemma sum_weakBounded_eq_hFin (w : ℕ → ℝ) (N k : ℕ) :
    ∑ m : WeakBounded N k, ∏ j : Fin k, w (m.1.1 j).natPred = hFin w N k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      let m₀ : WeakBounded 0 0 := ⟨MultipleZeta.WeaklyDecreasingTuple.empty, fun j => Fin.elim0 j⟩
      rw [Finset.sum_eq_single m₀]
      · simp [hFin_zero_zero]
      · intro b _ hb; exact (hb (Subtype.ext b.1.eq_empty)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k =>
      have : IsEmpty (WeakBounded 0 (k + 1)) :=
        ⟨fun m => by have := (m.1.1 0).pos; have := m.2 0; omega⟩
      simp [hFin_zero_succ]
  | succ N ihN =>
    induction k with
    | zero =>
      let m₀ : WeakBounded (N + 1) 0 :=
        ⟨MultipleZeta.WeaklyDecreasingTuple.empty, fun j => Fin.elim0 j⟩
      rw [Finset.sum_eq_single m₀]
      · simp [hFin_succ_zero]
      · intro b _ hb; exact (hb (Subtype.ext b.1.eq_empty)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ihk =>
      let eSplit : WeakBounded (N + 1) (k + 1) ≃
          WeakBounded N (k + 1) ⊕ WeakBounded (N + 1) k :=
        { toFun := fun m =>
            if h : (m.1.1 0 : ℕ) ≤ N then
              Sum.inl ⟨m.1, fun j => le_trans (m.1.2 (Fin.zero_le j)) h⟩
            else
              Sum.inr ⟨⟨fun j => m.1.1 j.succ, fun _ _ hij => m.1.2 (Fin.succ_le_succ_iff.mpr hij)⟩,
                fun j => m.2 j.succ⟩
          invFun := fun s =>
            match s with
            | Sum.inl m => ⟨m.1, fun j => (m.2 j).trans (Nat.le_succ N)⟩
            | Sum.inr m =>
              ⟨⟨Fin.cons (α := fun _ => PNat) N.succPNat m.1.1, by
                intro a b
                refine Fin.cases ?_ (fun a' => ?_) a
                · refine Fin.cases (fun _ => le_rfl) (fun b' _ => ?_) b
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  exact m.2 b'
                · refine Fin.cases (fun hab =>
                      (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Fin.succ_pos a') hab)).elim)
                    (fun b' hab => ?_) b
                  simp only [Fin.cons_succ]
                  exact m.1.2 (Fin.succ_le_succ_iff.mp hab)⟩,
                fun j => Fin.cases (by simp) (fun j' => m.2 j') j⟩
          left_inv := fun m => by
            dsimp only
            split_ifs with h
            · rfl
            · apply Subtype.ext; apply Subtype.ext; funext j
              refine Fin.cases ?_ (fun j' => rfl) j
              apply PNat.eq
              have hbd := m.2 0
              simp only [Fin.cons_zero, Nat.succPNat_coe]; omega
          right_inv := fun s => by
            cases s with
            | inl m =>
              dsimp only
              split_ifs with h
              · rfl
              · exact (h (m.2 0)).elim
            | inr m =>
              dsimp only
              split_ifs with h
              · simp at h
              · rfl }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_sum_type, hFin_succ_succ, ← ihN (k + 1),
        ← ihk, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      change ∏ j : Fin (k + 1),
          w (PNat.natPred (Fin.cons (α := fun _ => PNat) N.succPNat m.1.1 j)) =
        w N * ∏ j : Fin k, w (m.1.1 j).natPred
      rw [Fin.prod_univ_succ]
      simp

private lemma hFin_le_sum_pow {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (N k : ℕ) :
    hFin w N k ≤ (∑ n ∈ Finset.range N, w n) ^ k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [hFin_zero_zero]
    | succ k => simp [hFin_zero_succ]
  | succ N ihN =>
    induction k with
    | zero => simp [hFin_succ_zero]
    | succ k ihk =>
      have hS_nn : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ => hw n
      have hS_le : ∑ n ∈ Finset.range N, w n ≤ ∑ n ∈ Finset.range (N + 1), w n := by
        rw [Finset.sum_range_succ]; linarith [hw N]
      have hpow_le : (∑ n ∈ Finset.range N, w n) ^ k ≤ (∑ n ∈ Finset.range (N + 1), w n) ^ k :=
        pow_le_pow_left₀ hS_nn hS_le k
      calc hFin w (N + 1) (k + 1)
          = hFin w N (k + 1) + w N * hFin w (N + 1) k := hFin_succ_succ w N k
        _ ≤ (∑ n ∈ Finset.range N, w n) ^ (k + 1) +
              w N * (∑ n ∈ Finset.range (N + 1), w n) ^ k :=
            add_le_add (ihN (k + 1)) (mul_le_mul_of_nonneg_left ihk (hw N))
        _ = (∑ n ∈ Finset.range N, w n) * (∑ n ∈ Finset.range N, w n) ^ k +
              w N * (∑ n ∈ Finset.range (N + 1), w n) ^ k := by rw [pow_succ']
        _ ≤ (∑ n ∈ Finset.range N, w n) * (∑ n ∈ Finset.range (N + 1), w n) ^ k +
              w N * (∑ n ∈ Finset.range (N + 1), w n) ^ k :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_le hS_nn) le_rfl
        _ = (∑ n ∈ Finset.range (N + 1), w n) * (∑ n ∈ Finset.range (N + 1), w n) ^ k := by
            rw [Finset.sum_range_succ]; ring
        _ = (∑ n ∈ Finset.range (N + 1), w n) ^ (k + 1) := by rw [pow_succ']

private lemma eFin_le_hFin {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (N k : ℕ) :
    eFin w N k ≤ hFin w N k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp [eFin, hFin_zero_zero]
    | succ k => simp [eFin, hFin_zero_succ]
  | succ N ihN =>
    cases k with
    | zero => simp [eFin, hFin_succ_zero]
    | succ k =>
      have hmono : ∀ n, hFin w n k ≤ hFin w (n + 1) k := fun n => by
        cases k with
        | zero => simp [hFin_zero_right]
        | succ k' =>
          have hnn : 0 ≤ hFin w (n + 1) k' := by
            rw [← sum_weakBounded_eq_hFin]
            exact Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun j _ => hw _
          rw [hFin_succ_succ]
          nlinarith [hw n]
      calc eFin w (N + 1) (k + 1)
          = eFin w N (k + 1) + w N * eFin w N k := rfl
        _ ≤ hFin w N (k + 1) + w N * hFin w N k :=
            add_le_add (ihN (k + 1)) (mul_le_mul_of_nonneg_left (ihN k) (hw N))
        _ ≤ hFin w N (k + 1) + w N * hFin w (N + 1) k :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono N) (hw N))
        _ = hFin w (N + 1) (k + 1) := (hFin_succ_succ w N k).symm

private lemma summable_and_tendsto_weak {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hws : Summable w)
    (k : ℕ) :
    Summable (fun m : MultipleZeta.WeaklyDecreasingTuple k => ∏ j : Fin k, w (m.1 j).natPred) ∧
      Tendsto (fun N => hFin w N k) atTop
        (𝓝 (∑' m : MultipleZeta.WeaklyDecreasingTuple k, ∏ j : Fin k, w (m.1 j).natPred)) := by
  let f : MultipleZeta.WeaklyDecreasingTuple k → ℝ := fun m => ∏ j : Fin k, w (m.1 j).natPred
  have hf_nn : ∀ m, 0 ≤ f m := fun m => Finset.prod_nonneg fun j _ => hw _
  have hS_le_tsum : ∀ N, ∑ n ∈ Finset.range N, w n ≤ ∑' n, w n :=
    fun N => hws.sum_le_tsum (Finset.range N) (fun n _ => hw n)
  let B : ℕ → Finset (MultipleZeta.WeaklyDecreasingTuple k) :=
    fun N => (Finset.univ : Finset (WeakBounded N k)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hB_sum : ∀ N, ∑ m ∈ B N, f m = hFin w N k := fun N => by
    rw [Finset.sum_map, ← sum_weakBounded_eq_hFin]; rfl
  have hB_mono : ∀ {N₁ N₂}, N₁ ≤ N₂ → B N₁ ⊆ B N₂ := by
    intro N₁ N₂ hN m hm
    rw [Finset.mem_map] at hm ⊢
    obtain ⟨⟨m', hm'⟩, _, rfl⟩ := hm
    exact ⟨⟨m', fun j => (hm' j).trans hN⟩, Finset.mem_univ _, rfl⟩
  have hB_cover : ∀ F : Finset (MultipleZeta.WeaklyDecreasingTuple k), ∃ N, F ⊆ B N := by
    intro F
    let maxEntry : MultipleZeta.WeaklyDecreasingTuple k → ℕ :=
      fun m => Finset.univ.sup fun j : Fin k => (m.1 j : ℕ)
    refine ⟨F.sup maxEntry, fun m hm => ?_⟩
    rw [Finset.mem_map]
    refine ⟨⟨m, fun j => ?_⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.le_sup (f := fun j : Fin k => (m.1 j : ℕ)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := maxEntry) hm)
  have hsumm : Summable f := by
    refine summable_of_sum_le (c := (∑' n, w n) ^ k) hf_nn fun F => ?_
    obtain ⟨N, hFN⟩ := hB_cover F
    calc ∑ m ∈ F, f m
        ≤ ∑ m ∈ B N, f m := Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ => hf_nn _
      _ = hFin w N k := hB_sum N
      _ ≤ (∑ n ∈ Finset.range N, w n) ^ k := hFin_le_sum_pow hw N k
      _ ≤ (∑' n, w n) ^ k :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hw _) (hS_le_tsum N) k
  refine ⟨hsumm, ?_⟩
  have hB_tendsto : Tendsto B atTop atTop :=
    tendsto_atTop_atTop.mpr fun F => by
      obtain ⟨N₀, hN₀⟩ := hB_cover F
      exact ⟨N₀, fun N hN => hN₀.trans (hB_mono hN)⟩
  have hhas : Tendsto (fun s : Finset (MultipleZeta.WeaklyDecreasingTuple k) => ∑ m ∈ s, f m)
      atTop (𝓝 (∑' m, f m)) := hsumm.hasSum
  exact (hhas.comp hB_tendsto).congr hB_sum

private lemma summable_and_tendsto_strict {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hws : Summable w)
    (k : ℕ) :
    Summable (fun m : MultipleZeta.StrictDecreasingTuple k => ∏ j : Fin k, w (m.1 j).natPred) ∧
      Tendsto (fun N => eFin w N k) atTop
        (𝓝 (∑' m : MultipleZeta.StrictDecreasingTuple k, ∏ j : Fin k, w (m.1 j).natPred)) := by
  let f : MultipleZeta.StrictDecreasingTuple k → ℝ := fun m => ∏ j : Fin k, w (m.1 j).natPred
  have hf_nn : ∀ m, 0 ≤ f m := fun m => Finset.prod_nonneg fun j _ => hw _
  have hS_le_tsum : ∀ N, ∑ n ∈ Finset.range N, w n ≤ ∑' n, w n :=
    fun N => hws.sum_le_tsum (Finset.range N) (fun n _ => hw n)
  let B : ℕ → Finset (MultipleZeta.StrictDecreasingTuple k) :=
    fun N => (Finset.univ : Finset (StrictBounded N k)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hB_sum : ∀ N, ∑ m ∈ B N, f m = eFin w N k := fun N => by
    rw [Finset.sum_map, ← sum_strictBounded_eq_eFin]; rfl
  have hB_mono : ∀ {N₁ N₂}, N₁ ≤ N₂ → B N₁ ⊆ B N₂ := by
    intro N₁ N₂ hN m hm
    rw [Finset.mem_map] at hm ⊢
    obtain ⟨⟨m', hm'⟩, _, rfl⟩ := hm
    exact ⟨⟨m', fun j => (hm' j).trans hN⟩, Finset.mem_univ _, rfl⟩
  have hB_cover : ∀ F : Finset (MultipleZeta.StrictDecreasingTuple k), ∃ N, F ⊆ B N := by
    intro F
    let maxEntry : MultipleZeta.StrictDecreasingTuple k → ℕ :=
      fun m => Finset.univ.sup fun j : Fin k => (m.1 j : ℕ)
    refine ⟨F.sup maxEntry, fun m hm => ?_⟩
    rw [Finset.mem_map]
    refine ⟨⟨m, fun j => ?_⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.le_sup (f := fun j : Fin k => (m.1 j : ℕ)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := maxEntry) hm)
  have hsumm : Summable f := by
    refine summable_of_sum_le (c := (∑' n, w n) ^ k) hf_nn fun F => ?_
    obtain ⟨N, hFN⟩ := hB_cover F
    calc ∑ m ∈ F, f m
        ≤ ∑ m ∈ B N, f m := Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ => hf_nn _
      _ = eFin w N k := hB_sum N
      _ ≤ hFin w N k := eFin_le_hFin hw N k
      _ ≤ (∑ n ∈ Finset.range N, w n) ^ k := hFin_le_sum_pow hw N k
      _ ≤ (∑' n, w n) ^ k :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hw _) (hS_le_tsum N) k
  refine ⟨hsumm, ?_⟩
  have hB_tendsto : Tendsto B atTop atTop :=
    tendsto_atTop_atTop.mpr fun F => by
      obtain ⟨N₀, hN₀⟩ := hB_cover F
      exact ⟨N₀, fun N hN => hN₀.trans (hB_mono hN)⟩
  have hhas : Tendsto (fun s : Finset (MultipleZeta.StrictDecreasingTuple k) => ∑ m ∈ s, f m)
      atTop (𝓝 (∑' m, f m)) := hsumm.hasSum
  exact (hhas.comp hB_tendsto).congr hB_sum

/-- Infinite Cauchy-inverse identity for any nonnegative summable weight sequence `w : ℕ → ℝ`. -/
private theorem sum_strict_weak_eq {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hws : Summable w) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j *
          (∑' m : MultipleZeta.StrictDecreasingTuple j, ∏ i : Fin j, w (m.1 i).natPred) *
          (∑' m : MultipleZeta.WeaklyDecreasingTuple (k - j),
            ∏ i : Fin (k - j), w (m.1 i).natPred) =
      if k = 0 then 1 else 0 := by
  have hlim : Tendsto (fun N =>
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * eFin w N j * hFin w N (k - j)) atTop
      (𝓝 (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j *
          (∑' m : MultipleZeta.StrictDecreasingTuple j, ∏ i : Fin j, w (m.1 i).natPred) *
          (∑' m : MultipleZeta.WeaklyDecreasingTuple (k - j),
            ∏ i : Fin (k - j), w (m.1 i).natPred))) :=
    tendsto_finsetSum _ fun j _ =>
      (tendsto_const_nhds.mul (summable_and_tendsto_strict hw hws j).2).mul
        (summable_and_tendsto_weak hw hws (k - j)).2
  have hconst : (fun N => ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * eFin w N j * hFin w N (k - j)) = fun _ => if k = 0 then 1 else 0 := by
    funext N; exact sum_eFin_hFin_eq w N k
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Unit-lower-triangular uniqueness: if `a 0 = 1` and two sequences `b, c` both satisfy
`∑_{j=0}^k a j * b (k - j) = δ_{k,0}`, then `b = c`. -/
private theorem unique_of_unit_convolution {a b c : ℕ → ℝ} (ha0 : a 0 = 1)
    (hb : ∀ k, ∑ j ∈ Finset.range (k + 1), a j * b (k - j) = if k = 0 then 1 else 0)
    (hc : ∀ k, ∑ j ∈ Finset.range (k + 1), a j * c (k - j) = if k = 0 then 1 else 0) :
    ∀ k, b k = c k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hEq := (hb k).trans (hc k).symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, ha0, one_mul, one_mul] at hEq
    have htail : ∑ j ∈ Finset.range k, a (j + 1) * b (k - (j + 1)) =
        ∑ j ∈ Finset.range k, a (j + 1) * c (k - (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih (k - (j + 1)) (by have := Finset.mem_range.mp hj; omega)]
    linarith

end SymmetricCauchyInverse

section OddSquareWeakSums

private lemma iteratedDeriv_cos_add_two (n : ℕ) :
    iteratedDeriv (n + 2) Real.cos = fun x => -iteratedDeriv n Real.cos x := by
  induction n with
  | zero =>
    funext x
    have h1 : deriv Real.cos = fun y => -Real.sin y := funext fun y => Real.deriv_cos (x := y)
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, h1]
    simp [Real.deriv_sin]
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    simp

private lemma iteratedDeriv_cos_zero_even (j : ℕ) :
    iteratedDeriv (2 * j) Real.cos 0 = (-1 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, iteratedDeriv_cos_add_two]
    dsimp only
    rw [ih, pow_succ]; ring

private lemma iteratedDeriv_cos_zero_odd (j : ℕ) :
    iteratedDeriv (2 * j + 1) Real.cos 0 = 0 := by
  induction j with
  | zero => simp [iteratedDeriv_one, Real.deriv_cos]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, iteratedDeriv_cos_add_two]
    dsimp only
    rw [ih, neg_zero]

private lemma sec_convolution_eq (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * ((Real.pi / 2) ^ (2 * j) / (2 * j).factorial) *
          ((Real.pi / 2) ^ (2 * (k - j)) *
            iteratedDeriv (2 * (k - j)) (fun x => (Real.cos x)⁻¹) 0 /
            (2 * (k - j)).factorial) =
      if k = 0 then 1 else 0 := by
  have hprod_eq : (Real.cos * fun x : ℝ => (Real.cos x)⁻¹) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
    have hcont : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    have hne : Real.cos 0 ≠ 0 := by simp
    filter_upwards [hcont.eventually_ne hne] with x hx
    exact mul_inv_cancel₀ hx
  have hderiv_prod : iteratedDeriv (2 * k) (Real.cos * fun x : ℝ => (Real.cos x)⁻¹) 0 =
      if k = 0 then 1 else 0 := by
    rw [hprod_eq.iteratedDeriv_eq]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_const]
  have hleib := iteratedDeriv_mul (n := 2 * k) (x := (0 : ℝ))
    (f := Real.cos) (g := fun x => (Real.cos x)⁻¹)
    (Real.contDiff_cos.contDiffAt.of_le le_top)
    ((Real.contDiff_cos.contDiffAt.inv (by simp)).of_le le_top)
  rw [hleib] at hderiv_prod
  have heven_sum :
      ∑ m ∈ Finset.range (2 * k + 1),
          ((2 * k).choose m : ℝ) * iteratedDeriv m Real.cos 0 *
            iteratedDeriv (2 * k - m) (fun x => (Real.cos x)⁻¹) 0 =
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℝ) * (-1 : ℝ) ^ j *
            iteratedDeriv (2 * (k - j)) (fun x => (Real.cos x)⁻¹) 0 := by
    let S := Finset.range (2 * k + 1)
    have hsplit : S = (Finset.range (k + 1)).image (fun j => 2 * j) ∪
        (Finset.range k).image (fun j => 2 * j + 1) := by
      ext m
      simp only [S, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨j, by omega, by omega⟩
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (k + 1)).image (fun j => 2 * j))
        ((Finset.range k).image (fun j => 2 * j + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm2
      omega
    rw [show Finset.range (2 * k + 1) = S from rfl, hsplit, Finset.sum_union hdisj]
    have hodd_zero : ∑ m ∈ (Finset.range k).image (fun j => 2 * j + 1),
        ((2 * k).choose m : ℝ) * iteratedDeriv m Real.cos 0 *
          iteratedDeriv (2 * k - m) (fun x => (Real.cos x)⁻¹) 0 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      rw [iteratedDeriv_cos_zero_odd j, mul_zero, zero_mul]
    rw [hodd_zero, add_zero, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_cos_zero_even j, show 2 * k - 2 * j = 2 * (k - j) by omega]
  rw [heven_sum] at hderiv_prod
  have hfact_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hscaled : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * ((Real.pi / 2) ^ (2 * j) / (2 * j).factorial) *
        ((Real.pi / 2) ^ (2 * (k - j)) *
          iteratedDeriv (2 * (k - j)) (fun x => (Real.cos x)⁻¹) 0 /
          (2 * (k - j)).factorial) =
      (Real.pi / 2) ^ (2 * k) / (2 * k).factorial *
        ∑ j ∈ Finset.range (k + 1),
          ((2 * k).choose (2 * j) : ℝ) * (-1 : ℝ) ^ j *
            iteratedDeriv (2 * (k - j)) (fun x => (Real.cos x)⁻¹) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2j_le : 2 * j ≤ 2 * k := by omega
    have hchoose : ((2 * k).choose (2 * j) : ℝ) =
        ((2 * k).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * (k - j)).factorial : ℝ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial h2j_le
      rw [show 2 * k - 2 * j = 2 * (k - j) by omega] at h1
      have h1R : ((2 * k).choose (2 * j) : ℝ) * ((2 * j).factorial : ℝ) *
          ((2 * (k - j)).factorial : ℝ) = ((2 * k).factorial : ℝ) := by exact_mod_cast h1
      have hden : ((2 * j).factorial : ℝ) * ((2 * (k - j)).factorial : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_div_iff hden]; linarith
    have hpow : (Real.pi / 2) ^ (2 * j) * (Real.pi / 2) ^ (2 * (k - j)) =
        (Real.pi / 2) ^ (2 * k) := by
      rw [← pow_add, show 2 * j + 2 * (k - j) = 2 * k by omega]
    set S := iteratedDeriv (2 * (k - j)) (fun x => (Real.cos x)⁻¹) 0
    rw [hchoose, ← hpow]
    have h2j_ne : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2kj_ne : ((2 * (k - j)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfact_ne, h2j_ne, h2kj_ne]
  rw [hscaled, hderiv_prod]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- **Nested sums of reciprocal odd squares (Iovleff 2026, Theorem 1):**
`∑_{i₁ ≥ ⋯ ≥ i_k ≥ 1} ∏_{j=1}^k 1 / (2 i_j - 1)^2 = (π / 2)^{2k} sec^{(2k)}(0) / (2k)!`. -/
public theorem tsum_weaklyDecreasing_prod_inv_odd_sq_eq (k : ℕ) :
    ∑' m : MultipleZeta.WeaklyDecreasingTuple k,
        ∏ j, ((2 * ((m.1 j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      (Real.pi / 2) ^ (2 * k) * iteratedDeriv (2 * k) (fun x => (Real.cos x)⁻¹) 0 /
        (2 * k).factorial := by
  let w : ℕ → ℝ := fun n => ((2 * (n : ℝ) + 1) ^ 2)⁻¹
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; positivity
  have hws : Summable w := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) :=
      (add_left_injective 1).comp (mul_right_injective₀ (by decide))
    change Summable (fun n : ℕ => ((2 * (n : ℝ) + 1) ^ 2)⁻¹)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using h.comp_injective hinj
  have hrew_natPred : ∀ p : PNat, w p.natPred = ((2 * ((p : ℕ) : ℝ) - 1) ^ 2)⁻¹ := fun p => by
    have hp : (p.natPred : ℝ) + 1 = ((p : ℕ) : ℝ) := by exact_mod_cast p.natPred_add_one
    dsimp only [w]
    rw [show 2 * (p.natPred : ℝ) + 1 = 2 * ((p : ℕ) : ℝ) - 1 by linarith]
  have he_val : ∀ j : ℕ,
      (∑' m : MultipleZeta.StrictDecreasingTuple j, ∏ i : Fin j, w (m.1 i).natPred) =
        (Real.pi / 2) ^ (2 * j) / (2 * j).factorial := fun j => by
    have h1 := tsum_strictDecreasing_prod_inv_odd_sq_eq j
    rw [← h1]
    exact tsum_congr fun m => Finset.prod_congr rfl fun i _ => hrew_natPred (m.1 i)
  have hmain : ∀ m : ℕ,
      (∑' t : MultipleZeta.WeaklyDecreasingTuple m, ∏ j : Fin m, w (t.1 j).natPred) =
        (Real.pi / 2) ^ (2 * m) * iteratedDeriv (2 * m) (fun x => (Real.cos x)⁻¹) 0 /
          (2 * m).factorial := by
    refine unique_of_unit_convolution
      (a := fun j => (-1 : ℝ) ^ j * ((Real.pi / 2) ^ (2 * j) / (2 * j).factorial))
      (c := fun m => (Real.pi / 2) ^ (2 * m) *
        iteratedDeriv (2 * m) (fun x => (Real.cos x)⁻¹) 0 / (2 * m).factorial)
      (by simp) ?_ sec_convolution_eq
    intro m
    have h := sum_strict_weak_eq hw_nn hws m
    simpa only [he_val, mul_assoc] using h
  rw [← hmain k]
  exact tsum_congr fun m => Finset.prod_congr rfl fun j _ => (hrew_natPred (m.1 j)).symm

end OddSquareWeakSums

section MultipleZetaStarTwo

private noncomputable def sqWeight (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹

private lemma sqWeight_nonneg (n : ℕ) : 0 ≤ sqWeight n := by dsimp only [sqWeight]; positivity

private lemma summable_sqWeight : Summable sqWeight := by
  have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hinj : Function.Injective (fun n : ℕ => n + 1) := add_left_injective 1
  change Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp_injective hinj

private lemma hasProd_sineFactors {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun n : ℕ => 1 + (-(x ^ 2)) * sqWeight n)
      (Real.sin (Real.pi * x) / (Real.pi * x)) := by
  have hrew : (fun n : ℕ => 1 + (-(x ^ 2)) * sqWeight n) =
      fun n : ℕ => 1 - x ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    funext n; dsimp only [sqWeight]; ring
  rw [hrew]
  have hs : Summable (fun n : ℕ => -(x ^ 2 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.of_norm
    simpa only [norm_neg, Nat.cast_one] using summable_pow_div_add (x ^ 2) 2 1 (by decide)
  have hp : Multipliable (fun n : ℕ => 1 - x ^ 2 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs
  apply hp.hasProd_iff_tendsto_nat.mpr
  have hxπ := mul_ne_zero Real.pi_ne_zero hx
  simpa only [← mul_assoc, inv_mul_cancel₀ hxπ, one_mul, div_eq_inv_mul] using
    (Real.tendsto_euler_sin_prod x).const_mul (Real.pi * x)⁻¹

private noncomputable def sincPi (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

private lemma hasSum_strictSq_sincPi {x : ℝ} :
    HasSum (fun k : ℕ =>
        ((-1 : ℝ) ^ k * ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.1, sqWeight n) *
          x ^ (2 * k))
      (sincPi x) := by
  let f : ℕ → ℝ := fun n => -(x ^ 2) * sqWeight n
  have hS : Summable (fun s : Finset ℕ => ∏ n ∈ s, f n) :=
    summable_finsetProd_of_summable_norm (summable_sqWeight.mul_left (-(x ^ 2))).norm
  have hP : HasProd (fun n => 1 + f n) (∑' s : Finset ℕ, ∏ n ∈ s, f n) :=
    hasProd_one_add_of_hasSum_prod hS.hasSum
  have hval : (∑' s : Finset ℕ, ∏ n ∈ s, f n) = sincPi x := by
    by_cases hx : x = 0
    · subst hx
      simp only [sincPi, ↓reduceIte]
      have h1 : HasProd (fun _ : ℕ => (1 : ℝ)) (∑' s : Finset ℕ, ∏ n ∈ s, f n) := by
        simpa [f] using hP
      exact h1.unique hasProd_one
    · simp only [sincPi, hx, ↓reduceIte]
      exact hP.unique (hasProd_sineFactors hx)
  rw [← hval]
  refine (hS.hasSum.tsum_fiberwise Finset.card).congr_fun fun k => ?_
  rw [mul_right_comm, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  have hpow : (-(x ^ 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) := by
    rw [pow_mul, ← mul_pow, neg_one_mul]
  simp only [f, Finset.prod_mul_distrib, Finset.prod_const, s.2, hpow]

private lemma hasSum_taylor_sincPi (x : ℝ) :
    HasSum (fun k : ℕ => ((-1 : ℝ) ^ k * Real.pi ^ (2 * k) / (2 * k + 1).factorial) * x ^ (2 * k))
      (sincPi x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [sincPi, ↓reduceIte]
    have hfun : (fun k : ℕ =>
        ((-1 : ℝ) ^ k * Real.pi ^ (2 * k) / (2 * k + 1).factorial) * (0 : ℝ) ^ (2 * k)) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      split_ifs with hk
      · subst hk; simp
      · rw [zero_pow (by omega), mul_zero]
    rw [hfun]
    exact hasSum_ite_eq 0 (1 : ℝ)
  · simp only [sincPi, hx, ↓reduceIte]
    have hxπ : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hsin := (Real.hasSum_sin (Real.pi * x)).div_const (Real.pi * x)
    refine hsin.congr_fun fun k => ?_
    have hpow : (Real.pi * x) ^ (2 * k + 1) =
        (Real.pi * x) * (Real.pi ^ (2 * k) * x ^ (2 * k)) := by
      rw [pow_succ', mul_pow]
    rw [hpow]
    field_simp [hxπ]

private noncomputable def evenCoeffs (c : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (fun k => 2 * k) c 0

private lemma evenCoeffs_two_mul (c : ℕ → ℝ) (k : ℕ) : evenCoeffs c (2 * k) = c k :=
  (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)).extend_apply c 0 k

private lemma hasSum_evenCoeffs {c : ℕ → ℝ} {x a : ℝ}
    (h : HasSum (fun k => c k * x ^ (2 * k)) a) :
    HasSum (fun n => evenCoeffs c n * x ^ n) a := by
  have hi : Function.Injective (fun k : ℕ => 2 * k) := mul_right_injective₀ (by decide)
  refine ((hasSum_extend_zero hi).2 h).congr_fun fun n => ?_
  by_cases hn : ∃ k, 2 * k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [evenCoeffs_two_mul, hi.extend_apply]
  · simp only [evenCoeffs, Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]

private lemma hasFPowerSeriesAt_of_hasSum_unit {c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun n => c n * x ^ n) (f x)) :
    HasFPowerSeriesAt f (ofScalars ℝ c) 0 := by
  have h₁ : Summable c := by simpa using (h 1 (by norm_num)).summable
  have hRadius : (1 : ℝ≥0∞) ≤ (ofScalars ℝ c).radius := by
    simpa only [ENNReal.coe_one] using
      (ofScalars ℝ c).le_radius_of_summable (r := 1) (by simpa using h₁.norm)
  have hp := (ofScalars ℝ c).hasFPowerSeriesOnBall (zero_lt_one.trans_le hRadius)
  apply hp.hasFPowerSeriesAt.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (zero_lt_one : (0 : ℝ) < 1)] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  change ofScalarsSum c x = f x
  simpa only [ofScalars_sum_eq, smul_eq_mul] using (h x hx.le).tsum_eq

private def strictTupleToFinset {k : ℕ} (m : MultipleZeta.StrictDecreasingTuple k) :
    {s : Finset ℕ // s.card = k} :=
  ⟨Finset.univ.image (PNat.natPred ∘ m.1), by
    rw [Finset.card_image_of_injective _ (PNat.natPred_injective.comp m.2.injective),
      Finset.card_univ, Fintype.card_fin]⟩

private noncomputable def strictTupleEquivFinset (k : ℕ) :
    MultipleZeta.StrictDecreasingTuple k ≃ {s : Finset ℕ // s.card = k} where
  toFun := strictTupleToFinset
  invFun s := ⟨fun j => (s.1.orderEmbOfFin s.2 j.rev).succPNat,
    Nat.succPNat_strictMono.comp_strictAnti
      ((s.1.orderEmbOfFin s.2).strictMono.comp_strictAnti Fin.rev_strictAnti)⟩
  left_inv m := by
    have hmono : StrictMono (fun j : Fin k => (m.1 j.rev).natPred) :=
      fun _ _ hij => PNat.natPred_strictMono (m.2 (Fin.rev_strictAnti hij))
    have he := Finset.orderEmbOfFin_unique (strictTupleToFinset m).2
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j.rev)) hmono
    apply Subtype.ext; funext j
    change ((strictTupleToFinset m).1.orderEmbOfFin (strictTupleToFinset m).2 j.rev).succPNat =
      m.1 j
    rw [← congrFun he j.rev, Fin.rev_rev, Function.comp_apply, PNat.succPNat_natPred]
  right_inv s := by
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (s.2.trans_le (strictTupleToFinset _).2.ge)
    intro n hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
    change ((s.1.orderEmbOfFin s.2 j.rev).succPNat).natPred ∈ s.1
    rw [Nat.natPred_succPNat]
    exact Finset.orderEmbOfFin_mem _ _ _

private lemma strictSqSum_eq (k : ℕ) :
    ∑' m : MultipleZeta.StrictDecreasingTuple k, ∏ j : Fin k, sqWeight (m.1 j).natPred =
      Real.pi ^ (2 * k) / (2 * k + 1).factorial := by
  have hsub : (∑' m : MultipleZeta.StrictDecreasingTuple k, ∏ j : Fin k, sqWeight (m.1 j).natPred) =
      ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.1, sqWeight n := by
    rw [← (strictTupleEquivFinset k).tsum_eq]
    refine tsum_congr fun m => ?_
    change (∏ j : Fin k, sqWeight (m.1 j).natPred) =
      ∏ n ∈ Finset.univ.image (PNat.natPred ∘ m.1), sqWeight n
    rw [Finset.prod_image (PNat.natPred_injective.comp m.2.injective).injOn]
    rfl
  rw [hsub]
  let a : ℕ → ℝ := fun j =>
    (-1 : ℝ) ^ j * ∑' s : {s : Finset ℕ // s.card = j}, ∏ n ∈ s.1, sqWeight n
  let b : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * Real.pi ^ (2 * j) / (2 * j + 1).factorial
  have ha : HasFPowerSeriesAt sincPi (ofScalars ℝ (evenCoeffs a)) 0 :=
    hasFPowerSeriesAt_of_hasSum_unit fun _ _ => hasSum_evenCoeffs hasSum_strictSq_sincPi
  have hb : HasFPowerSeriesAt sincPi (ofScalars ℝ (evenCoeffs b)) 0 :=
    hasFPowerSeriesAt_of_hasSum_unit fun x _ => hasSum_evenCoeffs (hasSum_taylor_sincPi x)
  have hab := congrFun (ofScalars_series_injective ℝ ℝ (ha.eq_formalMultilinearSeries hb)) (2 * k)
  simp only [evenCoeffs_two_mul, a, b] at hab
  apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  simpa [mul_div_assoc] using hab

/-- Formal power series identity `(2 B'(X) - B'(2X)) * (e^X - e^{-X}) = 2 X` over `ℚ`,
yielding the exact triangular recurrence for `ζ⋆({2}^k)`. -/
private lemma bernoulli_sinh_convolution (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Real.pi ^ (2 * j) / (2 * j + 1).factorial) *
          ((-1 : ℝ) ^ (k - j) * (2 - (2 : ℝ) ^ (2 * (k - j))) *
            Real.pi ^ (2 * (k - j)) * bernoulli (2 * (k - j)) / (2 * (k - j)).factorial) =
      if k = 0 then 1 else 0 := by
  let B : PowerSeries ℚ := bernoulli'PowerSeries ℚ
  let G : PowerSeries ℚ := 2 * B - PowerSeries.rescale 2 B
  have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat (PowerSeries.C (R := ℚ)) 2
  have hB1 : B * (PowerSeries.exp ℚ - 1) = PowerSeries.X * PowerSeries.exp ℚ :=
    bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have hB2 : PowerSeries.rescale 2 B * (PowerSeries.exp ℚ ^ 2 - 1) =
      2 * PowerSeries.X * PowerSeries.exp ℚ ^ 2 := by
    have hexp2 : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 := by
      simpa using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) hB1
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, hexp2, hC2] at h
    simpa [mul_assoc] using h
  have hG_prod : G * (PowerSeries.exp ℚ ^ 2 - 1) = 2 * PowerSeries.X * PowerSeries.exp ℚ := by
    have hfac : PowerSeries.exp ℚ ^ 2 - 1 = (PowerSeries.exp ℚ - 1) * (PowerSeries.exp ℚ + 1) := by
      ring
    calc G * (PowerSeries.exp ℚ ^ 2 - 1)
        = 2 * (B * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1) -
            PowerSeries.rescale 2 B * (PowerSeries.exp ℚ ^ 2 - 1) := by
          dsimp only [G]; rw [sub_mul, hfac]; ring
      _ = 2 * (PowerSeries.X * PowerSeries.exp ℚ) * (PowerSeries.exp ℚ + 1) -
            2 * PowerSeries.X * PowerSeries.exp ℚ ^ 2 := by rw [hB1, hB2]
      _ = 2 * PowerSeries.X * PowerSeries.exp ℚ := by ring
  have hG_sinh : G * (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      2 * PowerSeries.X := by
    have h1 := congrArg (· * PowerSeries.evalNegHom (PowerSeries.exp ℚ)) hG_prod
    have hexp_inv := PowerSeries.exp_mul_exp_neg_eq_one (A := ℚ)
    have hLHS : (PowerSeries.exp ℚ ^ 2 - 1) * PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
        PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
      calc (PowerSeries.exp ℚ ^ 2 - 1) * PowerSeries.evalNegHom (PowerSeries.exp ℚ)
          = PowerSeries.exp ℚ * (PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ)) -
              PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by ring
        _ = PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
            rw [hexp_inv, mul_one]
    have hRHS : 2 * PowerSeries.X * PowerSeries.exp ℚ *
          PowerSeries.evalNegHom (PowerSeries.exp ℚ) = 2 * PowerSeries.X := by
      rw [mul_assoc, hexp_inv, mul_one]
    rw [mul_assoc, hLHS, hRHS] at h1
    exact h1
  have hcoeffG : ∀ n : ℕ, PowerSeries.coeff n G =
      (2 - (2 : ℚ) ^ n) * bernoulli' n / (n.factorial : ℚ) := fun n => by
    dsimp only [G, B]
    rw [← hC2, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    simp only [bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have hcoeffG_odd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) G = 0 := fun m => by
    rw [hcoeffG]
    cases m with
    | zero => norm_num
    | succ m =>
      rw [bernoulli'_eq_zero_of_odd ⟨m + 1, by ring⟩ (by omega)]
      simp
  have hcoeffS : ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
        if Odd n then 2 / (n.factorial : ℚ) else 0 := fun n => by
    rw [map_sub, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd n with he | ho
    · simp only [Nat.not_odd_iff_even.mpr he, ↓reduceIte, he.neg_one_pow, one_mul, sub_self]
    · simp only [ho, ↓reduceIte, ho.neg_one_pow]
      ring
  have hQ := congrArg (PowerSeries.coeff (2 * k + 1)) hG_sinh
  rw [← hC2, PowerSeries.coeff_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i G *
        PowerSeries.coeff j (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)))
      (2 * k + 1)] at hQ
  have hsplit : ∑ i ∈ Finset.range (2 * k + 2),
      PowerSeries.coeff i G *
        PowerSeries.coeff (2 * k + 1 - i)
          (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      ∑ r ∈ Finset.range (k + 1),
        PowerSeries.coeff (2 * r) G * (2 / ((2 * (k - r) + 1).factorial : ℚ)) := by
    have hu : Finset.range (2 * k + 2) =
        (Finset.range (k + 1)).image (fun r => 2 * r) ∪
          (Finset.range (k + 1)).image (fun r => 2 * r + 1) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact Or.inl ⟨r, by omega, by omega⟩
        · exact Or.inr ⟨r, by omega, rfl⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (k + 1)).image (fun r => 2 * r))
        ((Finset.range (k + 1)).image (fun r => 2 * r + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm2
      omega
    rw [hu, Finset.sum_union hdisj]
    have hodd0 : ∑ m ∈ (Finset.range (k + 1)).image (fun r => 2 * r + 1),
        PowerSeries.coeff m G *
          PowerSeries.coeff (2 * k + 1 - m)
            (PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
      rw [hcoeffG_odd r, zero_mul]
    rw [hodd0, add_zero, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show 2 * k + 1 - 2 * r = 2 * (k - r) + 1 by omega, hcoeffS]
    split_ifs with h
    · rfl
    · exact (h ⟨k - r, by ring⟩).elim
  rw [hsplit] at hQ
  have hQ_rev : ∑ j ∈ Finset.range (k + 1),
      (1 / ((2 * j + 1).factorial : ℚ)) *
        ((2 - (2 : ℚ) ^ (2 * (k - j))) * bernoulli (2 * (k - j)) /
          ((2 * (k - j)).factorial : ℚ)) = if k = 0 then 1 else 0 := by
    have h2 : ∑ j ∈ Finset.range (k + 1),
        (1 / ((2 * j + 1).factorial : ℚ)) * PowerSeries.coeff (2 * (k - j)) G =
        if k = 0 then 1 else 0 := by
      have hrev := Finset.sum_range_reflect
        (fun r => PowerSeries.coeff (2 * r) G * (2 / ((2 * (k - r) + 1).factorial : ℚ))) (k + 1)
      have hQ' : 2 * ∑ j ∈ Finset.range (k + 1),
          (1 / ((2 * j + 1).factorial : ℚ)) * PowerSeries.coeff (2 * (k - j)) G =
          2 * (if k = 0 then 1 else 0) := by
        rw [Finset.mul_sum]
        have hEq_sum : ∑ j ∈ Finset.range (k + 1),
            2 * ((1 / ((2 * j + 1).factorial : ℚ)) * PowerSeries.coeff (2 * (k - j)) G) =
            ∑ r ∈ Finset.range (k + 1),
              PowerSeries.coeff (2 * r) G * (2 / ((2 * (k - r) + 1).factorial : ℚ)) := by
          rw [← hrev]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
          ring
        rw [hEq_sum, hQ]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hQ'
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeffG, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2 * (k - j) ≠ 1)]
  have hR : ∑ j ∈ Finset.range (k + 1),
      (1 / ((2 * j + 1).factorial : ℝ)) *
        ((2 - (2 : ℝ) ^ (2 * (k - j))) * (bernoulli (2 * (k - j)) : ℝ) /
          ((2 * (k - j)).factorial : ℝ)) = if k = 0 then 1 else 0 := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hQ_rev
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, apply_ite (Rat.cast (K := ℝ))] using hcast
  calc ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Real.pi ^ (2 * j) / (2 * j + 1).factorial) *
          ((-1 : ℝ) ^ (k - j) * (2 - (2 : ℝ) ^ (2 * (k - j))) *
            Real.pi ^ (2 * (k - j)) * bernoulli (2 * (k - j)) / (2 * (k - j)).factorial)
      = (-1 : ℝ) ^ k * Real.pi ^ (2 * k) *
          ∑ j ∈ Finset.range (k + 1),
            (1 / ((2 * j + 1).factorial : ℝ)) *
              ((2 - (2 : ℝ) ^ (2 * (k - j))) * (bernoulli (2 * (k - j)) : ℝ) /
                ((2 * (k - j)).factorial : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsgn : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        have hpi : Real.pi ^ (2 * j) * Real.pi ^ (2 * (k - j)) = Real.pi ^ (2 * k) := by
          rw [← pow_add, show 2 * j + 2 * (k - j) = 2 * k by omega]
        have h1 : (-1 : ℝ) ^ j * (Real.pi ^ (2 * j) / (2 * j + 1).factorial) *
            ((-1 : ℝ) ^ (k - j) * (2 - (2 : ℝ) ^ (2 * (k - j))) *
              Real.pi ^ (2 * (k - j)) * bernoulli (2 * (k - j)) / (2 * (k - j)).factorial) =
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) * (Real.pi ^ (2 * j) * Real.pi ^ (2 * (k - j))) *
              ((1 / ((2 * j + 1).factorial : ℝ)) *
                ((2 - (2 : ℝ) ^ (2 * (k - j))) * (bernoulli (2 * (k - j)) : ℝ) /
                  ((2 * (k - j)).factorial : ℝ))) := by ring
        rw [h1, hsgn, hpi]
    _ = (-1 : ℝ) ^ k * Real.pi ^ (2 * k) * (if k = 0 then 1 else 0) := by rw [hR]
    _ = if k = 0 then 1 else 0 := by split_ifs with hk <;> simp [hk]

private lemma starValue_replicate_two_signed (k : ℕ) :
    MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
        (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) =
      (-1 : ℝ) ^ k * (2 - (2 : ℝ) ^ (2 * k)) * Real.pi ^ (2 * k) * bernoulli (2 * k) /
        (2 * k).factorial := by
  have hstar_eq : MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
      (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) =
      ∑' m : MultipleZeta.WeaklyDecreasingTuple k, ∏ j : Fin k, sqWeight (m.1 j).natPred := by
    unfold MultipleZeta.starValue MultipleZeta.starSummand
    have hdepth : (MultipleZeta.Index.replicate k 2).depth = k :=
      MultipleZeta.Index.replicate_depth k 2
    let e : MultipleZeta.WeaklyDecreasingTuple (MultipleZeta.Index.replicate k 2).depth ≃
        MultipleZeta.WeaklyDecreasingTuple k :=
      { toFun := fun m => ⟨fun j => m.1 (Fin.cast hdepth.symm j),
          fun _ _ hij => m.2 hij⟩
        invFun := fun m => ⟨fun j => m.1 (Fin.cast hdepth j),
          fun _ _ hij => m.2 hij⟩
        left_inv := fun m => by apply Subtype.ext; funext j; simp
        right_inv := fun m => by apply Subtype.ext; funext j; simp }
    rw [← e.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_equiv (finCongr hdepth) (by simp) fun i _ => ?_
    have hentry : ((MultipleZeta.Index.replicate k 2).entry i : ℕ) = 2 := by
      simp [MultipleZeta.Index.replicate_entry]
    rw [hentry]
    have hcast : ((m.1 i).natPred : ℝ) + 1 = ((m.1 i : ℕ) : ℝ) := by
      exact_mod_cast (m.1 i).natPred_add_one
    dsimp only [sqWeight, e, Equiv.coe_fn_mk, finCongr_apply]
    rw [show Fin.cast hdepth.symm ((finCongr hdepth) i) = i from Fin.ext rfl, hcast]
  rw [hstar_eq]
  refine unique_of_unit_convolution
    (a := fun j => (-1 : ℝ) ^ j * (Real.pi ^ (2 * j) / (2 * j + 1).factorial))
    (b := fun m => ∑' t : MultipleZeta.WeaklyDecreasingTuple m,
      ∏ j : Fin m, sqWeight (t.1 j).natPred)
    (c := fun m => (-1 : ℝ) ^ m * (2 - (2 : ℝ) ^ (2 * m)) * Real.pi ^ (2 * m) *
      bernoulli (2 * m) / (2 * m).factorial)
    (by simp) ?_ bernoulli_sinh_convolution k
  intro m
  have h := sum_strict_weak_eq sqWeight_nonneg summable_sqWeight m
  simpa only [strictSqSum_eq, mul_assoc] using h

/-- **Nested sums of reciprocal squares (Iovleff 2026, Theorem 2):**
`ζ⋆({2}^k) = 2 π^{2k} |(2^{2k - 1} - 1) B_{2k}| / (2k)! = 2 (1 - 2^{1 - 2k}) ζ(2k)`. -/
public theorem starValue_replicate_two_eq (k : ℕ) :
    MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
        (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) =
        2 * Real.pi ^ (2 * k) * |((2 : ℝ) ^ ((2 * k : ℤ) - 1) - 1) * bernoulli (2 * k)| /
          (2 * k).factorial ∧
      ((MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
          (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) : ℝ) : ℂ) =
        2 * ((1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * k)) * riemannZeta (2 * k)) := by
  have hsgn := starValue_replicate_two_signed k
  have hnn : 0 ≤ MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
      (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) := by
    unfold MultipleZeta.starValue MultipleZeta.starSummand
    exact tsum_nonneg fun m => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => by positivity)
  constructor
  · have h2pow : 2 - (2 : ℝ) ^ (2 * k) = -(2 * ((2 : ℝ) ^ ((2 * k : ℤ) - 1) - 1)) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ ((2 * k : ℤ) - 1) = (2 : ℝ) ^ (2 * k) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (1 : ℤ) + ((2 * k : ℤ) - 1) = (2 * k : ℕ) by omega, zpow_natCast]
      linarith
    have habs : |MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
        (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl)| =
        MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
          (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) := abs_of_nonneg hnn
    have hfact_abs : |((2 * k).factorial : ℝ)| = ((2 * k).factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))
    rw [← habs, hsgn, h2pow, abs_div, hfact_abs]
    congr 1
    have hrew : (-1 : ℝ) ^ k * -(2 * ((2 : ℝ) ^ ((2 * k : ℤ) - 1) - 1)) * Real.pi ^ (2 * k) *
          bernoulli (2 * k) =
        (-(-1 : ℝ) ^ k) * (2 * Real.pi ^ (2 * k)) *
          (((2 : ℝ) ^ ((2 * k : ℤ) - 1) - 1) * bernoulli (2 * k)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
  · rw [hsgn, riemannZeta_two_mul_nat' (k := k)]
    have hpowC : (1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * k)) * (2 : ℂ) ^ ((2 * k : ℤ) - 1) =
        (2 : ℂ) ^ ((2 * k : ℤ) - 1) - 1 := by
      rw [sub_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
        show ((1 : ℤ) - 2 * k) + ((2 * k : ℤ) - 1) = 0 by omega, zpow_zero]
    have h2powC : (2 : ℂ) * ((2 : ℂ) ^ ((2 * k : ℤ) - 1) - 1) = (2 : ℂ) ^ (2 * k) - 2 := by
      have h1 : (2 : ℂ) * (2 : ℂ) ^ ((2 * k : ℤ) - 1) = (2 : ℂ) ^ (2 * k) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℂ) ≠ 0),
          show (1 : ℤ) + ((2 * k : ℤ) - 1) = (2 * k : ℕ) by omega, zpow_natCast]
      linear_combination h1
    push_cast
    rw [show ((-1 : ℂ) ^ (k + 1)) = -((-1 : ℂ) ^ k) by rw [pow_succ]; ring]
    have hnum : 2 * ((1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * k)) *
          (-(-1 : ℂ) ^ k * (2 : ℂ) ^ ((2 * k : ℤ) - 1) * (Real.pi : ℂ) ^ (2 * k) *
            (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ))) =
        (-(-1 : ℂ) ^ k) * (2 * ((1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * k)) * (2 : ℂ) ^ ((2 * k : ℤ) - 1))) *
          (Real.pi : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) := by ring
    rw [hnum, hpowC, h2powC]
    ring

end MultipleZetaStarTwo

end MetaMathlibExt.NestedReciprocalSquareSums
