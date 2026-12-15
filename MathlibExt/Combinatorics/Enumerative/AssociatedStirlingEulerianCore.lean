/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CyclicExcedanceEGF

/-!
# Core engine for associated Stirling–Eulerian generating functions

This file provides the shared power-series ODE/exponential toolkit, order-preserving cycle-peeling
bijection (`peelZeroSeparatedEquiv`), master exponential and separated-first-points derivative
theorems, and the bridge to `CyclicExcedanceEGF.cyclicExcedanceEGF_eq` used to close all 60
statements from Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling
Eulerian Numbers and Their $q$-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open scoped Polynomial

/-- **First points in distinct cycles.** For natural numbers $s$ and $n$, a permutation $\sigma$
of $\{0, 1, \dots, n-1\}$ has its first $s$ points in distinct cycles when any two points
$i, j < s$ that lie in the same cycle of $\sigma$ are equal. When $n < s$, only the points below
$n$ are constrained.

This is the side condition of the paper's $(r^-,k,s)$-, $(r^+,\star,s)$-, $((r),k,s)$-cycle and
$s$-fixed-points permutations.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 1 (definitions of `(r^-,k,s)`-cycle and
`s`-fixed-points permutations). -/
public def FirstPointsInDistinctCycles (s n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (i : ℕ) < s → (j : ℕ) < s → σ.SameCycle i j → i = j

public instance (s n : ℕ) : DecidablePred (FirstPointsInDistinctCycles s n) :=
  fun σ => by unfold FirstPointsInDistinctCycles; infer_instance

/-- **The first-points condition for $s = 0$.** For every $n \ge 0$ and every permutation
$\sigma$ of $\{0, \dots, n-1\}$, the first $0$ points of $\sigma$ lie in pairwise distinct
cycles: there are no such points, so the condition is vacuous.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 1. -/
public theorem firstPointsInDistinctCycles_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    FirstPointsInDistinctCycles 0 n σ :=
  fun _ _ hi => absurd hi (Nat.not_lt_zero _)

/-- **The identity permutation separates its first points.** For all integers $s, n \ge 0$, the
first $s$ points of the identity permutation of $\{0, \dots, n-1\}$ lie in pairwise distinct
cycles: every point forms a cycle of its own.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 1. -/
public theorem firstPointsInDistinctCycles_one (s n : ℕ) : FirstPointsInDistinctCycles s n 1 :=
  fun _ _ _ _ h => Equiv.Perm.sameCycle_one.mp h

/-- **First points of the transposition $(0\,1)$.** Let $\tau = (0\,1)$ be the transposition of
$\{0, 1, 2\}$. The points $0, \dots, s-1$ lie in pairwise distinct cycles of $\tau$ for $s = 1$
(trivially, as there is only one such point) but not for $s = 2$, since $0$ and $1$ lie in the
same cycle of $\tau$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 1. -/
public theorem firstPointsInDistinctCycles_swap :
    FirstPointsInDistinctCycles 1 3 (Equiv.swap 0 1) ∧
      ¬ FirstPointsInDistinctCycles 2 3 (Equiv.swap 0 1) := by
  decide

namespace AssociatedStirlingEulerianCore

open PowerSeries

/-! ### Part 1: PowerSeries exponential, ODE, and EGF helpers -/

public theorem constantCoeff_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : constantCoeff f = 0) :
    constantCoeff (subst f (exp R)) = 1 := by
  have h0 : MvPowerSeries.constantCoeff f = 0 := by rwa [← constantCoeff_eq]
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp, map_one]

public theorem derivative_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : constantCoeff f = 0) :
    d⁄dX (subst f (exp R)) = subst f (exp R) * d⁄dX f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

public theorem subst_exp_mul_subst_exp_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : constantCoeff f = 0) :
    subst f (exp R) * subst (-f) (exp R) = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, derivative_subst_exp hf, derivative_subst_exp hnf, map_neg,
      derivative_one, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hnf, mul_one, map_one]

public theorem eq_subst_exp_of_derivative_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {f Y : PowerSeries R} (hf : constantCoeff f = 0) (hY0 : constantCoeff Y = 1)
    (hd : d⁄dX Y = Y * d⁄dX f) : Y = subst f (exp R) := by
  have : HasUniqueDiv R := .of_module_rat R
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hprod : Y * subst (-f) (exp R) = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, hd, derivative_subst_exp hnf, map_neg, derivative_one,
        smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, hY0, constantCoeff_subst_exp hnf, mul_one, map_one]
  calc
    Y = Y * (subst (-f) (exp R) * subst f (exp R)) := by
      rw [mul_comm (subst (-f) _), subst_exp_mul_subst_exp_neg hf, mul_one]
    _ = (Y * subst (-f) (exp R)) * subst f (exp R) := by ring
    _ = subst f (exp R) := by rw [hprod, one_mul]

public theorem subst_exp_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  symm
  refine eq_subst_exp_of_derivative_eq (by simp [hf, hg]) ?_ ?_
  · rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hg, mul_one]
  · rw [Derivation.leibniz, derivative_subst_exp hf, derivative_subst_exp hg, map_add,
      smul_eq_mul, smul_eq_mul]
    ring

public theorem eq_of_subst_exp_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : subst f (exp R) = subst g (exp R)) : f = g := by
  have : HasUniqueDiv R := .of_module_rat R
  have hd : subst f (exp R) * d⁄dX f = subst f (exp R) * d⁄dX g := by
    calc
      subst f (exp R) * d⁄dX f = d⁄dX (subst f (exp R)) := (derivative_subst_exp hf).symm
      _ = d⁄dX (subst g (exp R)) := by rw [h]
      _ = subst g (exp R) * d⁄dX g := derivative_subst_exp hg
      _ = subst f (exp R) * d⁄dX g := by rw [h]
  have hd' : d⁄dX f = d⁄dX g := by
    calc
      d⁄dX f = subst (-f) (exp R) * (subst f (exp R) * d⁄dX f) := by
        rw [← mul_assoc, mul_comm (subst (-f) _), subst_exp_mul_subst_exp_neg hf, one_mul]
      _ = subst (-f) (exp R) * (subst f (exp R) * d⁄dX g) := by rw [hd]
      _ = d⁄dX g := by
        rw [← mul_assoc, mul_comm (subst (-f) _), subst_exp_mul_subst_exp_neg hf, one_mul]
  exact derivative.ext hd' (hf.trans hg.symm)

public theorem subst_exp_C_mul_X {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) :
    subst (C c * X) (exp R) = rescale c (exp R) := by
  rw [rescale_eq_subst, smul_eq_C_mul]

public theorem subst_exp_logOf {U : PowerSeries ℚ} (hU : constantCoeff U = 1) :
    subst (logOf U) (exp ℚ) = U := by
  rw [logOf_eq]
  have hsub : HasSubst (U - 1) := HasSubst.of_constantCoeff_zero' (by simp [hU])
  rw [← subst_comp_subst_apply HasSubst.log hsub, subst_exp_log ℚ, subst_add hsub, subst_X hsub]
  have h1 : subst (U - 1) (1 : PowerSeries ℚ) = 1 := by
    simpa only [map_one] using subst_C (a := U - 1) (1 : ℚ)
  rw [h1, add_sub_cancel]

public theorem permExcedanceCycleEGF_congr {R : Type*} [CommRing R] [Algebra ℚ R]
    {P Q : ∀ n, Equiv.Perm (Fin n) → Prop} [∀ n, DecidablePred (P n)] [∀ n, DecidablePred (Q n)]
    (h : ∀ n σ, P n σ ↔ Q n σ) (x q : R) :
    permExcedanceCycleEGF P x q = permExcedanceCycleEGF Q x q := by
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 2
  ext σ
  simp [h n σ]

public theorem coeff_iterate_derivative_permExcedanceCycleEGF {R : Type*} [CommRing R]
    [Algebra ℚ R] (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)]
    (x q : R) (s m : ℕ) :
    coeff m ((PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF P x q)) =
      ((m.factorial : ℚ)⁻¹) •
        ∑ σ ∈ Finset.univ.filter (P (m + s)),
          x ^ excedanceCount (m + s) σ * q ^ cycleQuotientCount σ := by
  rw [coeff_iterate_derivative, coeff_permExcedanceCycleEGF, Algebra.smul_def,
    ← mul_assoc]
  have hfac : ((m + 1).ascFactorial s : R) * algebraMap ℚ R (((m + s).factorial : ℚ)⁻¹) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    have hmul : (m.factorial : ℚ) * ((m + 1).ascFactorial s : ℚ) = ((m + s).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_mul_ascFactorial m s
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hms : ((m + s).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + s))
    rw [← hmul]
    field_simp
  rw [hfac, ← Algebra.smul_def]

public theorem coeff_egf_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (F G : PowerSeries R) (a b : ℕ → R)
    (hF : ∀ n, coeff n F = ((n.factorial : ℚ)⁻¹) • a n)
    (hG : ∀ n, coeff n G = ((n.factorial : ℚ)⁻¹) • b n) (m : ℕ) :
    coeff m (F * G) =
      ((m.factorial : ℚ)⁻¹) •
        ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * (a j * b (m - j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hF j, hG (m - j), Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hfac :
      algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * algebraMap ℚ R (((m - j).factorial : ℚ)⁻¹) =
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (m.choose j : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hch : (m.choose j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmjf : ((m - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    have hchne : (m.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
    rw [← hch]
    field_simp
  calc
    algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * a j *
        (algebraMap ℚ R (((m - j).factorial : ℚ)⁻¹) * b (m - j))
      = (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) *
          algebraMap ℚ R (((m - j).factorial : ℚ)⁻¹)) * (a j * b (m - j)) := by ring
    _ = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * ((m.choose j : R) * (a j * b (m - j))) := by
        rw [hfac]; ring

public theorem coeff_pow_egf {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (a : ℕ → R) (hf : ∀ n, coeff n f = ((n.factorial : ℚ)⁻¹) • a n)
    (s n : ℕ) :
    coeff n (f ^ s) =
      ((n.factorial : ℚ)⁻¹) •
        ∑ i ∈ Finset.Nat.antidiagonalTuple s n,
          (Nat.multinomial Finset.univ i : R) * ∏ j : Fin s, a (i j) := by
  have hprod : f ^ s = ∏ _j : Fin s, f := by simp
  rw [hprod, coeff_prod, Finset.smul_sum]
  refine Finset.sum_nbij (fun l => (l : Fin s → ℕ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact (Finset.mem_finsuppAntidiag.mp hl).1
  · intro l1 _ l2 _ h
    exact Finsupp.ext fun j => congrFun h j
  · intro i hi
    refine ⟨Finsupp.equivFunOnFinite.symm i, Finset.mem_finsuppAntidiag.mpr ?_, ?_⟩
    · refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
      simpa using Finset.Nat.mem_antidiagonalTuple.mp hi
    · rfl
  · intro l hl
    have hsum : ∑ j : Fin s, l j = n := (Finset.mem_finsuppAntidiag.mp hl).1
    have hterm : ∏ j : Fin s, coeff (l j) f =
        algebraMap ℚ R ((∏ j : Fin s, ((l j).factorial : ℚ))⁻¹) * ∏ j : Fin s, a (l j) := by
      simp_rw [hf, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]
    rw [hterm, Algebra.smul_def, ← mul_assoc]
    congr 1
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    have hspec : (∏ j : Fin s, ((l j).factorial : ℚ)) * (Nat.multinomial Finset.univ l : ℚ) =
        (n.factorial : ℚ) := by
      rw [← hsum]
      exact_mod_cast Nat.multinomial_spec Finset.univ l
    have hpf : (∏ j : Fin s, ((l j).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l j))
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmn : (Nat.multinomial Finset.univ l : ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hspec
      exact hnf hspec.symm
    rw [← hspec]
    field_simp

public theorem intPoly_eq_of_eval_rat_ne_one {p q : ℤ[X]}
    (h : ∀ x : ℚ, x ≠ 1 → Polynomial.aeval x p = Polynomial.aeval x q) : p = q := by
  let f : ℚ[X] := (p - q).map (Int.castRingHom ℚ)
  have hf_eval : ∀ x : ℚ, x ≠ 1 → f.eval x = 0 := by
    intro x hx
    have h1 := h x hx
    simp only [f, Polynomial.eval_map, Polynomial.eval₂_sub]
    change Polynomial.aeval x p - Polynomial.aeval x q = 0
    rw [h1, sub_self]
  have hf0 : f = 0 := by
    by_contra hne
    have hcard : ∀ k : ℕ, (k + 2 : ℚ) ∈ f.roots := fun k =>
      (Polynomial.mem_roots hne).mpr (by
        rw [Polynomial.IsRoot, hf_eval (k + 2 : ℚ) (by
          have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith)])
    let S : Finset ℚ := (Finset.range (f.roots.card + 1)).image (fun k : ℕ => (k + 2 : ℚ))
    have hS_sub : S.val ⊆ f.roots := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact hcard k
    have hle : S.card ≤ f.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
    have hScard : S.card = f.roots.card + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        have : (a : ℚ) = (b : ℚ) := by linarith
        exact Nat.cast_injective this), Finset.card_range]
    omega
  have hpq : p - q = 0 := by
    have hmap : (p - q).map (Int.castRingHom ℚ) = (0 : ℤ[X]).map (Int.castRingHom ℚ) := by
      simpa [f] using hf0
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap
  exact sub_eq_zero.mp hpq

/-! ### Part 2: Order-preserving cycle restriction and peeling bijection -/

private def splitEquiv {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (hC : Sᶜ.card = b) :
    Fin a ⊕ Fin b ≃ Fin n :=
  (Equiv.sumCongr (S.orderIsoOfFin hS).toEquiv (Sᶜ.orderIsoOfFin hC).toEquiv).trans
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x =>
        if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun y => by
        cases y with
        | inl x => simp [x.2]
        | inr x =>
          have hns : x.1 ∉ S := Finset.mem_compl.mp x.2
          simp [hns]
      right_inv := fun x => by
        by_cases hx : x ∈ S <;> simp [hx] }

private def gluePerm {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (hC : Sᶜ.card = b)
    (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin n) :=
  (splitEquiv S hS hC).permCongr (Equiv.Perm.sumCongr c τ)

private theorem gluePerm_apply_inl {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin a) :
    gluePerm S hS hC c τ (S.orderIsoOfFin hS i).val = (S.orderIsoOfFin hS (c i)).val := by
  change (splitEquiv S hS hC) ((Equiv.Perm.sumCongr c τ)
    ((splitEquiv S hS hC).symm (splitEquiv S hS hC (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem gluePerm_apply_inr {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin b) :
    gluePerm S hS hC c τ (Sᶜ.orderIsoOfFin hC i).val = (Sᶜ.orderIsoOfFin hC (τ i)).val := by
  change (splitEquiv S hS hC) ((Equiv.Perm.sumCongr c τ)
    ((splitEquiv S hS hC).symm (splitEquiv S hS hC (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

public theorem permCongr_zpow {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (m : ℤ) :
    (e.permCongr π) ^ m = e.permCongr (π ^ m) := by
  let f : Equiv.Perm α →* Equiv.Perm β :=
    { toFun := e.permCongr
      map_one' := by ext x; simp [Equiv.permCongr_apply]
      map_mul' := Equiv.permCongr_mul e }
  exact (map_zpow f π m).symm

private theorem permCongr_sameCycle_iff {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (x y : α) :
    (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    have hpow : ∀ m : ℤ, ((e.permCongr π) ^ m) (e x) = e ((π ^ m) x) := by
      intro m
      rw [permCongr_zpow]
      simp [Equiv.permCongr_apply]
    rwa [hpow] at hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [permCongr_zpow]
    simp [Equiv.permCongr_apply]

private theorem sumCongr_sameCycle_iff {α β : Type*} (c : Equiv.Perm α) (τ : Equiv.Perm β)
    (x y : α ⊕ β) :
    (Equiv.Perm.sumCongr c τ).SameCycle x y ↔
      match x, y with
      | Sum.inl i, Sum.inl j => c.SameCycle i j
      | Sum.inr i, Sum.inr j => τ.SameCycle i j
      | _, _ => False := by
  have hpow : ∀ (m : ℤ) (z : α ⊕ β),
      ((Equiv.Perm.sumCongr c τ) ^ m) z =
        match z with
        | Sum.inl i => Sum.inl ((c ^ m) i)
        | Sum.inr i => Sum.inr ((τ ^ m) i) := by
    intro m z
    have hhom : (Equiv.Perm.sumCongr c τ) ^ m = Equiv.Perm.sumCongr (c ^ m) (τ ^ m) := by
      change (Equiv.Perm.sumCongrHom α β (c, τ)) ^ m = Equiv.Perm.sumCongrHom α β (c ^ m, τ ^ m)
      rw [← map_zpow]
      rfl
    rw [hhom]
    cases z <;> rfl
  cases x <;> cases y <;> simp only [Equiv.Perm.SameCycle, hpow]
  · exact ⟨fun ⟨m, hm⟩ => ⟨m, Sum.inl.inj hm⟩, fun ⟨m, hm⟩ => ⟨m, congrArg Sum.inl hm⟩⟩
  · exact ⟨fun ⟨_, hm⟩ => Sum.inl_ne_inr hm, False.elim⟩
  · exact ⟨fun ⟨_, hm⟩ => Sum.inr_ne_inl hm, False.elim⟩
  · exact ⟨fun ⟨m, hm⟩ => ⟨m, Sum.inr.inj hm⟩, fun ⟨m, hm⟩ => ⟨m, congrArg Sum.inr hm⟩⟩

private theorem gluePerm_sameCycle_inl_iff {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i j : Fin a) :
    (gluePerm S hS hC c τ).SameCycle (S.orderIsoOfFin hS i).val (S.orderIsoOfFin hS j).val ↔
      c.SameCycle i j := by
  change (gluePerm S hS hC c τ).SameCycle (splitEquiv S hS hC (Sum.inl i))
      (splitEquiv S hS hC (Sum.inl j)) ↔ _
  rw [gluePerm, permCongr_sameCycle_iff, sumCongr_sameCycle_iff]

private theorem gluePerm_sameCycle_inr_iff {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i j : Fin b) :
    (gluePerm S hS hC c τ).SameCycle (Sᶜ.orderIsoOfFin hC i).val (Sᶜ.orderIsoOfFin hC j).val ↔
      τ.SameCycle i j := by
  change (gluePerm S hS hC c τ).SameCycle (splitEquiv S hS hC (Sum.inr i))
      (splitEquiv S hS hC (Sum.inr j)) ↔ _
  rw [gluePerm, permCongr_sameCycle_iff, sumCongr_sameCycle_iff]

private theorem gluePerm_not_sameCycle_inl_inr {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin a) (j : Fin b) :
    ¬ (gluePerm S hS hC c τ).SameCycle (S.orderIsoOfFin hS i).val (Sᶜ.orderIsoOfFin hC j).val := by
  change ¬ (gluePerm S hS hC c τ).SameCycle (splitEquiv S hS hC (Sum.inl i))
      (splitEquiv S hS hC (Sum.inr j))
  rw [gluePerm, permCongr_sameCycle_iff, sumCongr_sameCycle_iff]
  exact id

private theorem gluePerm_cycleCard_inl {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin a) :
    (Finset.univ.filter ((gluePerm S hS hC c τ).SameCycle (S.orderIsoOfFin hS i).val)).card =
      (Finset.univ.filter (c.SameCycle i)).card := by
  refine Finset.card_bij (fun y _ => (splitEquiv S hS hC).symm y |>.getLeft?.getD i) ?_ ?_ ?_
  · intro y hy
    have hsc := (Finset.mem_filter.mp hy).2
    rcases hx : (splitEquiv S hS hC).symm y with j | j
    · have hy' : y = (S.orderIsoOfFin hS j).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y, hx]; rfl
      rw [hy', gluePerm_sameCycle_inl_iff] at hsc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
    · have hy' : y = (Sᶜ.orderIsoOfFin hC j).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y, hx]; rfl
      rw [hy'] at hsc
      exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ i j hsc).elim
  · intro y1 hy1 y2 hy2 h
    have hsc1 := (Finset.mem_filter.mp hy1).2
    have hsc2 := (Finset.mem_filter.mp hy2).2
    rcases hx1 : (splitEquiv S hS hC).symm y1 with j1 | j1
    · rcases hx2 : (splitEquiv S hS hC).symm y2 with j2 | j2
      · simp only [hx1, hx2, Sum.getLeft?_inl, Option.getD_some] at h
        subst h
        exact (splitEquiv S hS hC).symm.injective (hx1.trans hx2.symm)
      · have hy2' : y2 = (Sᶜ.orderIsoOfFin hC j2).val := by
          rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y2, hx2]; rfl
        rw [hy2'] at hsc2
        exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ i j2 hsc2).elim
    · have hy1' : y1 = (Sᶜ.orderIsoOfFin hC j1).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y1, hx1]; rfl
      rw [hy1'] at hsc1
      exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ i j1 hsc1).elim
  · intro j hj
    refine ⟨(S.orderIsoOfFin hS j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (gluePerm_sameCycle_inl_iff S hS hC c τ i j).mpr (Finset.mem_filter.mp hj).2
    · have h1 : (splitEquiv S hS hC).symm (S.orderIsoOfFin hS j).val = Sum.inl j := by
        change (splitEquiv S hS hC).symm (splitEquiv S hS hC (Sum.inl j)) = Sum.inl j
        exact Equiv.symm_apply_apply _ _
      rw [h1]; rfl

private theorem gluePerm_cycleCard_inr {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin b) :
    (Finset.univ.filter ((gluePerm S hS hC c τ).SameCycle (Sᶜ.orderIsoOfFin hC i).val)).card =
      (Finset.univ.filter (τ.SameCycle i)).card := by
  refine Finset.card_bij (fun y _ => (splitEquiv S hS hC).symm y |>.getRight?.getD i) ?_ ?_ ?_
  · intro y hy
    have hsc := (Finset.mem_filter.mp hy).2
    rcases hx : (splitEquiv S hS hC).symm y with j | j
    · have hy' : y = (S.orderIsoOfFin hS j).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y, hx]; rfl
      rw [hy'] at hsc
      exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ j i hsc.symm).elim
    · have hy' : y = (Sᶜ.orderIsoOfFin hC j).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y, hx]; rfl
      rw [hy', gluePerm_sameCycle_inr_iff] at hsc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
  · intro y1 hy1 y2 hy2 h
    have hsc1 := (Finset.mem_filter.mp hy1).2
    have hsc2 := (Finset.mem_filter.mp hy2).2
    rcases hx1 : (splitEquiv S hS hC).symm y1 with j1 | j1
    · have hy1' : y1 = (S.orderIsoOfFin hS j1).val := by
        rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y1, hx1]; rfl
      rw [hy1'] at hsc1
      exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ j1 i hsc1.symm).elim
    · rcases hx2 : (splitEquiv S hS hC).symm y2 with j2 | j2
      · have hy2' : y2 = (S.orderIsoOfFin hS j2).val := by
          rw [← Equiv.apply_symm_apply (splitEquiv S hS hC) y2, hx2]; rfl
        rw [hy2'] at hsc2
        exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ j2 i hsc2.symm).elim
      · simp only [hx1, hx2, Sum.getRight?_inr, Option.getD_some] at h
        subst h
        exact (splitEquiv S hS hC).symm.injective (hx1.trans hx2.symm)
  · intro j hj
    refine ⟨(Sᶜ.orderIsoOfFin hC j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (gluePerm_sameCycle_inr_iff S hS hC c τ i j).mpr (Finset.mem_filter.mp hj).2
    · have h1 : (splitEquiv S hS hC).symm (Sᶜ.orderIsoOfFin hC j).val = Sum.inr j := by
        change (splitEquiv S hS hC).symm (splitEquiv S hS hC (Sum.inr j)) = Sum.inr j
        exact Equiv.symm_apply_apply _ _
      rw [h1]; rfl

private theorem gluePerm_excedanceCount {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    excedanceCount n (gluePerm S hS hC c τ) = excedanceCount a c + excedanceCount b τ := by
  rw [excedanceCount_eq_sum, excedanceCount_eq_sum, excedanceCount_eq_sum]
  rw [← (splitEquiv S hS hC).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (if (S.orderIsoOfFin hS i).val < gluePerm S hS hC c τ (S.orderIsoOfFin hS i).val
        then 1 else 0) = if i < c i then 1 else 0
    rw [gluePerm_apply_inl]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (if (Sᶜ.orderIsoOfFin hC i).val < gluePerm S hS hC c τ (Sᶜ.orderIsoOfFin hC i).val
        then 1 else 0) = if i < τ i then 1 else 0
    rw [gluePerm_apply_inr]
    simp

private theorem cycleQuotientCount_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (π : Equiv.Perm α) :
    cycleQuotientCount (e.permCongr π) = cycleQuotientCount π := by
  unfold cycleQuotientCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.map e.symm fun x y h => by
      have h' : (e.permCongr π).SameCycle x y := h
      exact (permCongr_sameCycle_iff e π (e.symm x) (e.symm y)).mp (by simpa using h')) ?_
  constructor
  · intro q1 q2 h
    refine Quotient.inductionOn₂ q1 q2 (fun x y hxy => ?_) h
    apply Quotient.sound
    have h' : π.SameCycle (e.symm x) (e.symm y) := Quotient.exact hxy
    change (e.permCongr π).SameCycle x y
    simpa using (permCongr_sameCycle_iff e π (e.symm x) (e.symm y)).mpr h'
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    exact ⟨Quotient.mk _ (e x), by change Quotient.mk _ (e.symm (e x)) = _; simp⟩

private theorem cycleQuotientCount_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (c : Equiv.Perm α) (τ : Equiv.Perm β) :
    cycleQuotientCount (Equiv.Perm.sumCongr c τ) =
      cycleQuotientCount c + cycleQuotientCount τ := by
  unfold cycleQuotientCount
  rw [← Nat.card_sum]
  refine Nat.card_congr ?_
  let f : α ⊕ β → Quotient (Equiv.Perm.SameCycle.setoid c) ⊕
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hf : ∀ x y, (Equiv.Perm.sumCongr c τ).SameCycle x y → f x = f y := by
    intro x y h
    rw [sumCongr_sameCycle_iff] at h
    cases x <;> cases y
    · exact congrArg Sum.inl (Quotient.sound h)
    · exact h.elim
    · exact h.elim
    · exact congrArg Sum.inr (Quotient.sound h)
  refine Equiv.ofBijective (Quotient.lift f hf) ?_
  constructor
  · intro q1 q2 h
    refine Quotient.inductionOn₂ q1 q2 (fun x y hxy => ?_) h
    apply Quotient.sound
    change (Equiv.Perm.sumCongr c τ).SameCycle x y
    rw [sumCongr_sameCycle_iff]
    cases x <;> cases y
    · exact Quotient.exact (Sum.inl.inj hxy)
    · exact (Sum.inl_ne_inr hxy).elim
    · exact (Sum.inr_ne_inl hxy).elim
    · exact Quotient.exact (Sum.inr.inj hxy)
  · rintro (q | q)
    · refine Quotient.inductionOn q fun x => ⟨Quotient.mk _ (Sum.inl x), rfl⟩
    · refine Quotient.inductionOn q fun x => ⟨Quotient.mk _ (Sum.inr x), rfl⟩

private theorem gluePerm_cycleQuotientCount {n a b : ℕ} (S : Finset (Fin n)) (hS : S.card = a)
    (hC : Sᶜ.card = b) (c : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    cycleQuotientCount (gluePerm S hS hC c τ) = cycleQuotientCount c + cycleQuotientCount τ := by
  rw [gluePerm, cycleQuotientCount_permCongr, cycleQuotientCount_sumCongr]

private theorem cycleQuotientCount_fullCycle {n : ℕ} (hn : 0 < n) (c : Equiv.Perm (Fin n))
    (hc : ∀ i j, c.SameCycle i j) : cycleQuotientCount c = 1 := by
  unfold cycleQuotientCount
  have hsub : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid c)) :=
    ⟨fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun x y => Quotient.sound (hc x y)⟩
  have hne : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid c)) :=
    ⟨Quotient.mk _ ⟨0, hn⟩⟩
  exact Nat.card_unique

private theorem orderIsoOfFin_compl_lt_s {m s j : ℕ} (T : Finset (Fin (m + s + 1)))
    (hT : T ⊆ Finset.univ.filter (fun i : Fin (m + s + 1) => s < i.val))
    (_hTcard : T.card = j) (_hjm : j ≤ m)
    (hC : (insert (0 : Fin (m + s + 1)) T)ᶜ.card = m - j + s)
    (i : Fin (m - j + s)) (hi : i.val < s) :
    ((insert (0 : Fin (m + s + 1)) T)ᶜ.orderIsoOfFin hC i).val =
      ⟨i.val + 1, by omega⟩ := by
  let S := insert (0 : Fin (m + s + 1)) T
  have hmem : ∀ t : ℕ, 1 ≤ t → t ≤ s → ∀ ht : t < m + s + 1, (⟨t, ht⟩ : Fin (m + s + 1)) ∈ Sᶜ := by
    intro t ht1 hts ht
    rw [Finset.mem_compl]
    intro hS
    rcases Finset.mem_insert.mp hS with h0 | hTmem
    · have : t = 0 := congrArg Fin.val h0; omega
    · have := (Finset.mem_filter.mp (hT hTmem)).2; dsimp only at this; omega
  let a : ↥Sᶜ := ⟨⟨i.val + 1, by omega⟩, hmem (i.val + 1) (by omega) (by omega) (by omega)⟩
  let e := Sᶜ.orderIsoOfFin hC
  have hlt_card : (Finset.univ.filter (fun x : Fin (m - j + s) => x < e.symm a)).card =
      (e.symm a).val := by
    rw [← Finset.card_range (e.symm a).val]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ h; exact Fin.ext h
    · intro k hk
      have hklt : k < (e.symm a).val := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hklt (e.symm a).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
  have hlt_a : (Finset.univ.filter (fun x : Fin (m - j + s) => x < e.symm a)).card = i.val := by
    have hbij : (Finset.univ.filter (fun x : Fin (m - j + s) => x < e.symm a)).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun x _ => (e x).val.val - 1) ?_ ?_ ?_
      · intro x hx
        have hlt : e x < a := by simpa [e] using e.lt_iff_lt.mpr (Finset.mem_filter.mp hx).2
        have hpos : 0 < (e x).val.val := by
          have hns : (e x).val ∉ S := Finset.mem_compl.mp (e x).2
          have hne0 : (e x).val ≠ 0 := fun h => hns (h ▸ Finset.mem_insert_self _ _)
          exact Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
        have hlt' : (e x).val.val < i.val + 1 := hlt
        exact Finset.mem_range.mpr (by omega)
      · intro x1 hx1 x2 hx2 h
        have hpos1 : 0 < (e x1).val.val := by
          have hne0 : (e x1).val ≠ 0 := fun h0 =>
            Finset.mem_compl.mp (e x1).2 (h0 ▸ Finset.mem_insert_self _ _)
          exact Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
        have hpos2 : 0 < (e x2).val.val := by
          have hne0 : (e x2).val ≠ 0 := fun h0 =>
            Finset.mem_compl.mp (e x2).2 (h0 ▸ Finset.mem_insert_self _ _)
          exact Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
        have heq : (e x1).val = (e x2).val := Fin.ext (by omega)
        exact e.injective (Subtype.ext heq)
      · intro k hk
        have hki : k < i.val := Finset.mem_range.mp hk
        let y : ↥Sᶜ := ⟨⟨k + 1, by omega⟩, hmem (k + 1) (by omega) (by omega) (by omega)⟩
        refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact e.symm.lt_iff_lt.mpr (show y.val < a.val by change k + 1 < i.val + 1; omega)
        · simp [e, y]
    rw [hbij, Finset.card_range]
  have hei : e.symm a = i := Fin.ext (hlt_card.symm.trans hlt_a)
  have heq : e i = a := by rw [← hei, OrderIso.apply_symm_apply]
  exact congrArg Subtype.val heq

private noncomputable def peelZeroSeparatedEquiv (s m : ℕ) :
    { σ : Equiv.Perm (Fin (m + s + 1)) //
        ∀ i : Fin (m + s + 1), 1 ≤ i.val → i.val ≤ s → ¬ σ.SameCycle 0 i } ≃
      Σ (j : Fin (m + 1)),
        { T : Finset (Fin (m + s + 1)) //
            T ⊆ Finset.univ.filter (fun i : Fin (m + s + 1) => s < i.val) ∧ T.card = j.val } ×
        { c : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c.SameCycle a b } ×
        Equiv.Perm (Fin (m - j.val + s)) := by
  let U : Finset (Fin (m + s + 1)) := Finset.univ.filter (fun i => s < i.val)
  have hUcard : U.card = m := by
    have hbij : U.card = (Finset.range m).card := by
      refine Finset.card_bij (fun x _ => x.val - (s + 1)) ?_ ?_ ?_
      · intro x hx; have := (Finset.mem_filter.mp hx).2; exact Finset.mem_range.mpr (by omega)
      · intro x1 hx1 x2 hx2 h
        have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkm := Finset.mem_range.mp hk
        exact ⟨⟨k + s + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  have h0notU : ∀ {T : Finset (Fin (m + s + 1))}, T ⊆ U → (0 : Fin (m + s + 1)) ∉ T := by
    intro T hT h0
    have := (Finset.mem_filter.mp (hT h0)).2
    simp at this
  have hScard : ∀ {j : Fin (m + 1)} {T : Finset (Fin (m + s + 1))},
      T ⊆ U → T.card = j.val → (insert (0 : Fin (m + s + 1)) T).card = j.val + 1 := by
    intro j T hT hTc
    rw [Finset.card_insert_of_notMem (h0notU hT), hTc]
  have hCcard : ∀ {j : Fin (m + 1)} {T : Finset (Fin (m + s + 1))},
      T ⊆ U → T.card = j.val → (insert (0 : Fin (m + s + 1)) T)ᶜ.card = m - j.val + s := by
    intro j T hT hTc
    rw [Finset.card_compl, Fintype.card_fin, hScard hT hTc]
    have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    omega
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        let S := Finset.univ.filter (σ.SameCycle 0)
        let T := S.erase 0
        have h0S : (0 : Fin (m + s + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
        have hTU : T ⊆ U := by
          intro x hx
          have ⟨hne0, hxS⟩ := Finset.mem_erase.mp hx
          have hsc : σ.SameCycle 0 x := (Finset.mem_filter.mp hxS).2
          have hpos : 1 ≤ x.val := Nat.pos_of_ne_zero (fun hv => hne0 (Fin.ext hv))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hle
          exact hσ x hpos (by omega) hsc
        have hTj : T.card < m + 1 := by
          have := Finset.card_le_card hTU
          omega
        let j : Fin (m + 1) := ⟨T.card, hTj⟩
        have hS_eq : S = insert 0 T := (Finset.insert_erase h0S).symm
        have hS' : S.card = j.val + 1 := by rw [hS_eq]; exact hScard hTU rfl
        have hC' : Sᶜ.card = m - j.val + s := by rw [hS_eq]; exact hCcard hTU rfl
        have hinvS : ∀ x, σ x ∈ S ↔ x ∈ S := fun x => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.sameCycle_apply_right]
        have hinvC : ∀ x, σ x ∈ Sᶜ ↔ x ∈ Sᶜ := fun x => by
          simp only [Finset.mem_compl, hinvS]
        let c : Equiv.Perm (Fin (j.val + 1)) :=
          (S.orderIsoOfFin hS').toEquiv.symm.permCongr (σ.subtypePerm hinvS)
        let τ : Equiv.Perm (Fin (m - j.val + s)) :=
          (Sᶜ.orderIsoOfFin hC').toEquiv.symm.permCongr (σ.subtypePerm hinvC)
        have hc : ∀ a b, c.SameCycle a b := by
          intro a b
          have hsc : σ.SameCycle (S.orderIsoOfFin hS' a).val (S.orderIsoOfFin hS' b).val :=
            ((Finset.mem_filter.mp (S.orderIsoOfFin hS' a).2).2).symm.trans
              (Finset.mem_filter.mp (S.orderIsoOfFin hS' b).2).2
          obtain ⟨k, hk⟩ := hsc
          refine ⟨k, ?_⟩
          have hpow : ∀ r : ℤ, (c ^ r) a = (S.orderIsoOfFin hS').symm
              ⟨(σ ^ r) (S.orderIsoOfFin hS' a).val, by
                have hmem := (Finset.mem_filter.mp (S.orderIsoOfFin hS' a).2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Equiv.Perm.sameCycle_zpow_right (n := r)).mpr hmem⟩⟩ := by
            intro r
            dsimp only [c]
            rw [permCongr_zpow]
            simp only [Equiv.permCongr_apply, Equiv.symm_symm, OrderIso.coe_toEquiv]
            apply congrArg (S.orderIsoOfFin hS').symm
            apply Subtype.ext
            simp only [Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply]
          rw [hpow k]
          apply (S.orderIsoOfFin hS').injective
          apply Subtype.ext
          simpa using hk
        ⟨j, ⟨T, hTU, rfl⟩, ⟨c, hc⟩, τ⟩
      invFun := fun ⟨j, ⟨T, hTU, hTc⟩, ⟨c, hc⟩, τ⟩ =>
        let S := insert (0 : Fin (m + s + 1)) T
        let hS := hScard hTU hTc
        let hC := hCcard hTU hTc
        let σ := gluePerm S hS hC c τ
        have hσ : ∀ i : Fin (m + s + 1), 1 ≤ i.val → i.val ≤ s → ¬ σ.SameCycle 0 i := by
          intro i hi1 his hsc
          have h0S : (0 : Fin (m + s + 1)) ∈ S := Finset.mem_insert_self _ _
          have hiC : i ∈ Sᶜ := by
            rw [Finset.mem_compl]
            intro hiS
            rcases Finset.mem_insert.mp hiS with h0 | hiT
            · have : i.val = 0 := congrArg Fin.val h0; omega
            · have := (Finset.mem_filter.mp (hTU hiT)).2; omega
          let a0 := (S.orderIsoOfFin hS).symm ⟨0, h0S⟩
          let b0 := (Sᶜ.orderIsoOfFin hC).symm ⟨i, hiC⟩
          have ha0 : (S.orderIsoOfFin hS a0).val = 0 := by simp [a0]
          have hb0 : (Sᶜ.orderIsoOfFin hC b0).val = i := by simp [b0]
          rw [← ha0, ← hb0] at hsc
          exact gluePerm_not_sameCycle_inl_inr S hS hC c τ a0 b0 hsc
        ⟨σ, hσ⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨σ, hσ⟩
    apply Subtype.ext
    dsimp only
    set S := Finset.univ.filter (σ.SameCycle 0)
    have h0S : (0 : Fin (m + s + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
    have hS_eq : insert (0 : Fin (m + s + 1)) (S.erase 0) = S := Finset.insert_erase h0S
    have hTU : S.erase 0 ⊆ U := by
      intro y hy
      have ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
      have hpos : 1 ≤ y.val := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hle; exact hσ y hpos (by omega) (Finset.mem_filter.mp hyS).2
    have hTj : (S.erase 0).card < m + 1 := by
      have := Finset.card_le_card hTU; omega
    let j : Fin (m + 1) := ⟨(S.erase 0).card, hTj⟩
    have hS' : S.card = j.val + 1 := by rw [← hS_eq]; exact hScard (j := j) hTU rfl
    have hC' : Sᶜ.card = m - j.val + s := by rw [← hS_eq]; exact hCcard (j := j) hTU rfl
    have hcast : ∀ (S1 S2 : Finset (Fin (m + s + 1))) (h12 : S1 = S2) {k : ℕ}
        (hk1 : S1.card = k) (hk2 : S2.card = k) (y : Fin (m + s + 1)) (hy1 : y ∈ S1),
        ((S1.orderIsoOfFin hk1).symm ⟨y, hy1⟩) =
          (S2.orderIsoOfFin hk2).symm ⟨y, h12 ▸ hy1⟩ := by
      rintro S1 _ rfl k hk1 hk2 y hy1; rfl
    have hcast2 : ∀ (S1 S2 : Finset (Fin (m + s + 1))) (h12 : S1 = S2) {k : ℕ}
        (hk1 : S1.card = k) (hk2 : S2.card = k) (i : Fin k),
        (S1.orderIsoOfFin hk1 i).val = (S2.orderIsoOfFin hk2 i).val := by
      rintro S1 _ rfl k hk1 hk2 i; rfl
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ S
    · have hx' : x ∈ insert (0 : Fin (m + s + 1)) (S.erase 0) := by rwa [hS_eq]
      let e1 := (insert (0 : Fin (m + s + 1)) (S.erase 0)).orderIsoOfFin (hScard (j := j) hTU rfl)
      have harg : x = (e1 (e1.symm ⟨x, hx'⟩)).val := by simp [e1]
      conv_lhs => rw [harg]
      rw [gluePerm_apply_inl]
      rw [hcast2 _ S hS_eq _ hS', hcast _ S hS_eq _ hS']
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, OrderIso.coe_toEquiv,
        Equiv.Perm.subtypePerm_apply]
      dsimp only [S]
      simp
    · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
      have hxC' : x ∈ (insert (0 : Fin (m + s + 1)) (S.erase 0))ᶜ := by rwa [hS_eq]
      let e2 := (insert (0 : Fin (m + s + 1)) (S.erase 0))ᶜ.orderIsoOfFin
        (hCcard (j := j) hTU rfl)
      have harg : x = (e2 (e2.symm ⟨x, hxC'⟩)).val := by simp [e2]
      conv_lhs => rw [harg]
      rw [gluePerm_apply_inr]
      have hC_eq : (insert (0 : Fin (m + s + 1)) (S.erase 0))ᶜ = Sᶜ := congrArg Compl.compl hS_eq
      rw [hcast2 _ Sᶜ hC_eq _ hC', hcast _ Sᶜ hC_eq _ hC']
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, OrderIso.coe_toEquiv,
        Equiv.Perm.subtypePerm_apply]
      dsimp only [S]
      simp
  · rintro ⟨j, ⟨T, hTU, hTc⟩, ⟨c, hc⟩, τ⟩
    dsimp only
    let S := insert (0 : Fin (m + s + 1)) T
    let hS := hScard hTU hTc
    let hC := hCcard hTU hTc
    let σ := gluePerm S hS hC c τ
    have hS_rec : Finset.univ.filter (σ.SameCycle 0) = S := by
      have h0S : (0 : Fin (m + s + 1)) ∈ S := Finset.mem_insert_self _ _
      let a0 := (S.orderIsoOfFin hS).symm ⟨0, h0S⟩
      have ha0 : (S.orderIsoOfFin hS a0).val = 0 := by simp [a0]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsc
        by_contra hxS
        let b0 := (Sᶜ.orderIsoOfFin hC).symm ⟨x, Finset.mem_compl.mpr hxS⟩
        have hb0 : (Sᶜ.orderIsoOfFin hC b0).val = x := by simp [b0]
        rw [← ha0, ← hb0] at hsc
        exact gluePerm_not_sameCycle_inl_inr S hS hC c τ a0 b0 hsc
      · intro hxS
        let a1 := (S.orderIsoOfFin hS).symm ⟨x, hxS⟩
        have ha1 : (S.orderIsoOfFin hS a1).val = x := by simp [a1]
        rw [← ha0, ← ha1]
        exact (gluePerm_sameCycle_inl_iff S hS hC c τ a0 a1).mpr (hc a0 a1)
    have hT_rec : (Finset.univ.filter (σ.SameCycle 0)).erase 0 = T := by
      rw [hS_rec, Finset.erase_insert (h0notU hTU)]
    have hj_rec : (⟨((Finset.univ.filter (σ.SameCycle 0)).erase 0).card, by
        have := Finset.card_le_card (hT_rec ▸ hTU); rw [hUcard] at this; omega⟩ :
        Fin (m + 1)) = j :=
      Fin.ext (by
        change ((Finset.univ.filter (σ.SameCycle 0)).erase 0).card = j.val
        rw [hT_rec, hTc])
    refine Sigma.ext hj_rec ?_
    have h_all : ∀ (j' : Fin (m + 1)) (hj' : j' = j)
        (S' : Finset (Fin (m + s + 1))) (hS'eq : S' = S)
        (hS1 : S'.card = j'.val + 1) (hC1 : S'ᶜ.card = m - j'.val + s)
        (hinv1 : ∀ x, σ x ∈ S' ↔ x ∈ S') (hinv2 : ∀ x, σ x ∈ S'ᶜ ↔ x ∈ S'ᶜ)
        (hc' : ∀ a b, ((S'.orderIsoOfFin hS1).toEquiv.symm.permCongr
          (σ.subtypePerm hinv1)).SameCycle a b)
        (T' : Finset (Fin (m + s + 1))) (hT'eq : T' = T) (hT'U : T' ⊆ U) (hT'c : T'.card = j'.val),
        ((⟨T', hT'U, hT'c⟩,
          ⟨(S'.orderIsoOfFin hS1).toEquiv.symm.permCongr (σ.subtypePerm hinv1), hc'⟩,
          (S'ᶜ.orderIsoOfFin hC1).toEquiv.symm.permCongr (σ.subtypePerm hinv2)) :
          { T'' : Finset (Fin (m + s + 1)) // T'' ⊆ U ∧ T''.card = j'.val } ×
          { c'' : Equiv.Perm (Fin (j'.val + 1)) // ∀ a b, c''.SameCycle a b } ×
          Equiv.Perm (Fin (m - j'.val + s))) ≍
        ((⟨T, hTU, hTc⟩, ⟨c, hc⟩, τ) :
          { T'' : Finset (Fin (m + s + 1)) // T'' ⊆ U ∧ T''.card = j.val } ×
          { c'' : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c''.SameCycle a b } ×
          Equiv.Perm (Fin (m - j.val + s))) := by
      rintro _ rfl _ rfl hS1 hC1 hinv1 hinv2 hc' _ rfl hT'U hT'c
      refine heq_of_eq (Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext ?_) ?_))
      · refine Equiv.ext fun a => ?_
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
        apply (S.orderIsoOfFin hS).injective
        apply Subtype.ext
        simpa [σ] using gluePerm_apply_inl S hS hC c τ a
      · refine Equiv.ext fun b => ?_
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
        apply (Sᶜ.orderIsoOfFin hC).injective
        apply Subtype.ext
        simpa [σ] using gluePerm_apply_inr S hS hC c τ b
    exact h_all _ hj_rec _ hS_rec _ _ _ _ _ _ hT_rec (by rw [hT_rec]; exact hTU) rfl

/-! ### Part 3: The four master theorems -/

/-- Every cycle of `σ` (counting fixed points as cycles of length `1`) has length in `S`. -/
public def AllCycleLengthsIn (S : Set ℕ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ S

/-- Circular-permutation EGF restricted to cycle lengths in `S`. -/
public noncomputable def cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set ℕ) [DecidablePred (· ∈ S)] (x : R) : PowerSeries R :=
  permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∈ S) x 1

public theorem constantCoeff_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set ℕ) [DecidablePred (· ∈ S)] (x : R) :
    constantCoeff (cycleEGF S x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, cycleEGF, coeff_permExcedanceCycleEGF]
  simp

/-- Permutations whose first `s` points lie in distinct cycles, with the cycle of `i < s` having
length in `R_head i`, and every cycle disjoint from `{0, ..., s - 1}` having length in `S_tail`. -/
public def SepFam (s : ℕ) (R_head : ℕ → Set ℕ) (S_tail : Set ℕ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  FirstPointsInDistinctCycles s n σ ∧
    (∀ i : Fin n, (i : ℕ) < s → (Finset.univ.filter (σ.SameCycle i)).card ∈ R_head i.val) ∧
    (∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
      (Finset.univ.filter (σ.SameCycle i)).card ∈ S_tail)

private theorem sepFam_zero_iff (R_head : ℕ → Set ℕ) (S_tail : Set ℕ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    SepFam 0 R_head S_tail n σ ↔ AllCycleLengthsIn S_tail n σ := by
  simp [SepFam, AllCycleLengthsIn, firstPointsInDistinctCycles_zero]

/-- Generic one-step peeling identity for `SepFam` with arbitrary cycle-count weight `w`. -/
public theorem sepFam_peel_step_weight {R : Type*} [CommRing R]
    (s : ℕ) (R_head : ℕ → Set ℕ) (S_tail : Set ℕ)
    [DecidablePred (· ∈ R_head 0)]
    [∀ n, DecidablePred (SepFam (s + 1) R_head S_tail n)]
    [∀ n, DecidablePred (SepFam s (fun i => R_head (i + 1)) S_tail n)]
    (x : R) (w : ℕ → R) (m : ℕ) :
    ∑ σ ∈ Finset.univ.filter (SepFam (s + 1) R_head S_tail (m + s + 1)),
        x ^ excedanceCount (m + s + 1) σ * w (cycleQuotientCount σ) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : R) *
        ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ R_head 0),
          x ^ excedanceCount (j + 1) c) *
        ∑ τ ∈ Finset.univ.filter (SepFam s (fun i => R_head (i + 1)) S_tail (m - j + s)),
          x ^ excedanceCount (m - j + s) τ * w (1 + cycleQuotientCount τ)) := by
  classical
  let U : Finset (Fin (m + s + 1)) := Finset.univ.filter (fun i => s < i.val)
  have hUcard : U.card = m := by
    have hbij : U.card = (Finset.range m).card := by
      refine Finset.card_bij (fun x _ => x.val - (s + 1)) ?_ ?_ ?_
      · intro x hx; have := (Finset.mem_filter.mp hx).2; exact Finset.mem_range.mpr (by omega)
      · intro x1 hx1 x2 hx2 h
        have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkm := Finset.mem_range.mp hk
        exact ⟨⟨k + s + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  let P := SepFam (s + 1) R_head S_tail (m + s + 1)
  let Dom := { σ : Equiv.Perm (Fin (m + s + 1)) //
    ∀ i : Fin (m + s + 1), 1 ≤ i.val → i.val ≤ s → ¬ σ.SameCycle 0 i }
  have hP_sub : ∀ σ : Equiv.Perm (Fin (m + s + 1)), P σ →
      ∀ i : Fin (m + s + 1), 1 ≤ i.val → i.val ≤ s → ¬ σ.SameCycle 0 i := by
    intro σ hσ i hi1 his hsc
    have heq := hσ.1 0 i (Nat.succ_pos s) (by omega) hsc
    have : (0 : ℕ) = i.val := congrArg Fin.val heq
    omega
  have hlhs : ∑ σ ∈ Finset.univ.filter P,
      x ^ excedanceCount (m + s + 1) σ * w (cycleQuotientCount σ) =
      ∑ σ : Dom, if P σ.1 then x ^ excedanceCount (m + s + 1) σ.1 * w (cycleQuotientCount σ.1)
        else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro σ hσ
      have hPσ : P σ := (Finset.mem_filter.mp hσ).2
      exact ⟨⟨σ, hP_sub σ hPσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPσ⟩, rfl⟩
    · intro _ _; rfl
  change ∑ σ ∈ Finset.univ.filter P, _ = _
  rw [hlhs, ← (peelZeroSeparatedEquiv s m).symm.sum_comp, Fintype.sum_sigma]
  have hfin_eq : ∀ j : Fin (m + 1),
      (∑ z : { T : Finset (Fin (m + s + 1)) // T ⊆ U ∧ T.card = j.val } ×
          { c : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c.SameCycle a b } ×
          Equiv.Perm (Fin (m - j.val + s)),
        if P ((peelZeroSeparatedEquiv s m).symm ⟨j, z⟩).1 then
          x ^ excedanceCount (m + s + 1) ((peelZeroSeparatedEquiv s m).symm ⟨j, z⟩).1 *
            w (cycleQuotientCount ((peelZeroSeparatedEquiv s m).symm ⟨j, z⟩).1)
        else 0) =
      (m.choose j.val : R) *
        ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j.val + 1)) =>
            (0 < j.val + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j.val + 1 ∈ R_head 0),
          x ^ excedanceCount (j.val + 1) c) *
        ∑ τ ∈ Finset.univ.filter (SepFam s (fun i => R_head (i + 1)) S_tail (m - j.val + s)),
          x ^ excedanceCount (m - j.val + s) τ * w (1 + cycleQuotientCount τ)) := by
    intro j
    have hjm : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
    -- First characterize the pulled-back predicate and statistics for any `(T, c, τ)`.
    have hstat : ∀ (T : { T : Finset (Fin (m + s + 1)) // T ⊆ U ∧ T.card = j.val })
        (c : { c : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c.SameCycle a b })
        (τ : Equiv.Perm (Fin (m - j.val + s))),
        let σ := ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1
        (P σ ↔ j.val + 1 ∈ R_head 0 ∧
            SepFam s (fun i => R_head (i + 1)) S_tail (m - j.val + s) τ) ∧
          excedanceCount (m + s + 1) σ =
            excedanceCount (j.val + 1) c.1 + excedanceCount (m - j.val + s) τ ∧
          cycleQuotientCount σ = 1 + cycleQuotientCount τ := by
      intro ⟨T, hTU, hTc⟩ ⟨c, hc⟩ τ
      have h0notT : (0 : Fin (m + s + 1)) ∉ T := fun h0 => by
        have := (Finset.mem_filter.mp (hTU h0)).2; simp at this
      let S := insert (0 : Fin (m + s + 1)) T
      have hS : S.card = j.val + 1 := by rw [Finset.card_insert_of_notMem h0notT, hTc]
      have hC : Sᶜ.card = m - j.val + s := by
        rw [Finset.card_compl, Fintype.card_fin, hS]; omega
      have hσ_eq : ((peelZeroSeparatedEquiv s m).symm ⟨j, ⟨T, hTU, hTc⟩, ⟨c, hc⟩, τ⟩).1 =
          gluePerm S hS hC c τ := by
        simp only [peelZeroSeparatedEquiv, Equiv.coe_fn_symm_mk]
        rfl
      rw [hσ_eq]
      refine ⟨?_, gluePerm_excedanceCount S hS hC c τ, ?_⟩
      · have h0S : (0 : Fin (m + s + 1)) ∈ S := Finset.mem_insert_self _ _
        let a0 := (S.orderIsoOfFin hS).symm ⟨0, h0S⟩
        have ha0 : (S.orderIsoOfFin hS a0).val = 0 := by simp [a0]
        have h0card :
            (Finset.univ.filter ((gluePerm S hS hC c τ).SameCycle 0)).card = j.val + 1 := by
          rw [← ha0, gluePerm_cycleCard_inl]
          have : Finset.univ.filter (c.SameCycle a0) = Finset.univ :=
            Finset.filter_eq_self.mpr fun b _ => hc a0 b
          rw [this, Finset.card_univ, Fintype.card_fin]
        have hlt_map : ∀ (i : Fin (m - j.val + s)) (hi : i.val < s),
            (Sᶜ.orderIsoOfFin hC i).val = ⟨i.val + 1, by omega⟩ :=
          fun i hi => orderIsoOfFin_compl_lt_s T hTU hTc hjm hC i hi
        constructor
        · intro hP
          refine ⟨h0card ▸ hP.2.1 0 (Nat.succ_pos s), ?_, ?_, ?_⟩
          · intro i1 i2 hi1 hi2 hsc
            have h1 := hlt_map i1 hi1
            have h2 := hlt_map i2 hi2
            have hsc' := (gluePerm_sameCycle_inr_iff S hS hC c τ i1 i2).mpr hsc
            rw [h1, h2] at hsc'
            have heq := hP.1 ⟨i1.val + 1, by omega⟩ ⟨i2.val + 1, by omega⟩
              (by dsimp only; omega) (by dsimp only; omega) hsc'
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
          · intro i hi
            have h1 := hlt_map i hi
            have hmem := hP.2.1 ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
            dsimp only at hmem
            rw [← h1, gluePerm_cycleCard_inr] at hmem
            exact hmem
          · intro i hi
            have hdisj : ∀ k : Fin (m + s + 1), k.val < s + 1 →
                ¬ (gluePerm S hS hC c τ).SameCycle (Sᶜ.orderIsoOfFin hC i).val k := by
              intro k hk
              cases hk0 : k.val with
              | zero =>
                have hk_eq : k = 0 := Fin.ext hk0
                rw [hk_eq, ← ha0]
                exact fun h => gluePerm_not_sameCycle_inl_inr S hS hC c τ a0 i h.symm
              | succ r =>
                let k' : Fin (m - j.val + s) := ⟨r, by omega⟩
                have hk' : k = (Sᶜ.orderIsoOfFin hC k').val := by
                  rw [hlt_map k' (by dsimp only [k']; omega)]
                  exact Fin.ext (by simp [k', hk0])
                rw [hk', gluePerm_sameCycle_inr_iff]
                exact hi k' (by dsimp only [k']; omega)
            have hmem := hP.2.2 (Sᶜ.orderIsoOfFin hC i).val hdisj
            rwa [gluePerm_cycleCard_inr] at hmem
        · rintro ⟨hR0, hτ1, hτ2, hτ3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i1 i2 hi1 hi2 hsc
            cases h1 : i1.val with
            | zero =>
              have hi1' : i1 = 0 := Fin.ext h1
              cases h2 : i2.val with
              | zero => exact hi1'.trans (Fin.ext h2).symm
              | succ r2 =>
                let k2 : Fin (m - j.val + s) := ⟨r2, by omega⟩
                have hi2' : i2 = (Sᶜ.orderIsoOfFin hC k2).val := by
                  rw [hlt_map k2 (by dsimp only [k2]; omega)]; exact Fin.ext (by simp [k2, h2])
                rw [hi1', ← ha0, hi2'] at hsc
                exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ a0 k2 hsc).elim
            | succ r1 =>
              let k1 : Fin (m - j.val + s) := ⟨r1, by omega⟩
              have hi1' : i1 = (Sᶜ.orderIsoOfFin hC k1).val := by
                rw [hlt_map k1 (by dsimp only [k1]; omega)]; exact Fin.ext (by simp [k1, h1])
              cases h2 : i2.val with
              | zero =>
                have hi2' : i2 = 0 := Fin.ext h2
                rw [hi1', hi2', ← ha0] at hsc
                exact (gluePerm_not_sameCycle_inl_inr S hS hC c τ a0 k1 hsc.symm).elim
              | succ r2 =>
                let k2 : Fin (m - j.val + s) := ⟨r2, by omega⟩
                have hi2' : i2 = (Sᶜ.orderIsoOfFin hC k2).val := by
                  rw [hlt_map k2 (by dsimp only [k2]; omega)]; exact Fin.ext (by simp [k2, h2])
                rw [hi1', hi2', gluePerm_sameCycle_inr_iff] at hsc
                have heq := hτ1 k1 k2 (by dsimp only [k1]; omega) (by dsimp only [k2]; omega) hsc
                rw [hi1', hi2', heq]
          · intro i hi
            cases h1 : i.val with
            | zero =>
              have hi' : i = 0 := Fin.ext h1
              rw [hi', h0card]; exact hR0
            | succ r =>
              let k : Fin (m - j.val + s) := ⟨r, by omega⟩
              have hi' : i = (Sᶜ.orderIsoOfFin hC k).val := by
                rw [hlt_map k (by dsimp only [k]; omega)]; exact Fin.ext (by simp [k, h1])
              rw [hi', gluePerm_cycleCard_inr]
              exact hτ2 k (by dsimp only [k]; omega)
          · intro i hi
            by_cases hiS : i ∈ S
            · exfalso
              let a1 := (S.orderIsoOfFin hS).symm ⟨i, hiS⟩
              have ha1 : (S.orderIsoOfFin hS a1).val = i := by simp [a1]
              have hsc : (gluePerm S hS hC c τ).SameCycle i 0 := by
                rw [← ha1, ← ha0, gluePerm_sameCycle_inl_iff]
                exact hc a1 a0
              exact hi 0 (Nat.succ_pos s) hsc
            · let b1 := (Sᶜ.orderIsoOfFin hC).symm ⟨i, Finset.mem_compl.mpr hiS⟩
              have hb1 : (Sᶜ.orderIsoOfFin hC b1).val = i := by simp [b1]
              rw [← hb1, gluePerm_cycleCard_inr]
              refine hτ3 b1 fun k hk hsc => ?_
              have hk_val := hlt_map k hk
              have hsc' := (gluePerm_sameCycle_inr_iff S hS hC c τ b1 k).mpr hsc
              rw [hb1, hk_val] at hsc'
              exact hi ⟨k.val + 1, by omega⟩ (by dsimp only; omega) hsc'
      · rw [gluePerm_cycleQuotientCount, cycleQuotientCount_fullCycle (Nat.succ_pos j.val) c hc]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (T : { T : Finset (Fin (m + s + 1)) // T ⊆ U ∧ T.card = j.val }),
        (∑ c : { c : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c.SameCycle a b },
          ∑ τ : Equiv.Perm (Fin (m - j.val + s)),
            if P ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1 then
              x ^ excedanceCount (m + s + 1) ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1 *
                w (cycleQuotientCount ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1)
            else 0) =
        (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j.val + 1)) =>
            (0 < j.val + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j.val + 1 ∈ R_head 0),
          x ^ excedanceCount (j.val + 1) c) *
        ∑ τ ∈ Finset.univ.filter (SepFam s (fun i => R_head (i + 1)) S_tail (m - j.val + s)),
          x ^ excedanceCount (m - j.val + s) τ * w (1 + cycleQuotientCount τ) := by
      intro T
      have hrew : ∀ (c : { c : Equiv.Perm (Fin (j.val + 1)) // ∀ a b, c.SameCycle a b })
          (τ : Equiv.Perm (Fin (m - j.val + s))),
          (if P ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1 then
              x ^ excedanceCount (m + s + 1) ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1 *
                w (cycleQuotientCount ((peelZeroSeparatedEquiv s m).symm ⟨j, T, c, τ⟩).1)
            else 0) =
          (if j.val + 1 ∈ R_head 0 then x ^ excedanceCount (j.val + 1) c.1 else 0) *
            (if SepFam s (fun i => R_head (i + 1)) S_tail (m - j.val + s) τ then
              x ^ excedanceCount (m - j.val + s) τ * w (1 + cycleQuotientCount τ) else 0) := by
        intro c τ
        obtain ⟨hPeq, hex, hcyc⟩ := hstat T c τ
        simp only [hex, hcyc, pow_add]
        by_cases h1 : j.val + 1 ∈ R_head 0 <;>
          by_cases h2 : SepFam s (fun i => R_head (i + 1)) S_tail (m - j.val + s) τ <;>
          simp [hPeq, h1, h2, mul_assoc]
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      · rw [Finset.sum_filter]
        by_cases hR : j.val + 1 ∈ R_head 0
        · simp only [hR, Nat.succ_pos, true_and, and_true, ite_true]
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
          · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro c hc
            exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        · simp [hR]
      · rw [Finset.sum_filter]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have hcardT : Fintype.card { T : Finset (Fin (m + s + 1)) // T ⊆ U ∧ T.card = j.val } =
        m.choose j.val := by
      have hcard' : Fintype.card { T : Finset (Fin (m + s + 1)) // T ⊆ U ∧ T.card = j.val } =
          (U.powersetCard j.val).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun T => ?_)
        exact Finset.mem_powersetCard.symm
      rw [hcard', Finset.card_powersetCard, hUcard]
    rw [hcardT]
  refine (Finset.sum_congr rfl fun j _ => hfin_eq j).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun j => (m.choose j : R) *
    ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
        (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ R_head 0),
      x ^ excedanceCount (j + 1) c) *
    ∑ τ ∈ Finset.univ.filter (SepFam s (fun i => R_head (i + 1)) S_tail (m - j + s)),
      x ^ excedanceCount (m - j + s) τ * w (1 + cycleQuotientCount τ))) (m + 1)

/-- Coefficient formula for `d⁄dX (cycleEGF S x)`. -/
public theorem coeff_derivative_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set ℕ) [DecidablePred (· ∈ S)] (x : R) (j : ℕ) :
    coeff j (d⁄dX (cycleEGF S x)) =
      ((j.factorial : ℚ)⁻¹) •
        ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ S),
          x ^ excedanceCount (j + 1) c := by
  have h := coeff_iterate_derivative_permExcedanceCycleEGF
    (fun n σ => (0 < n ∧ ∀ a b, σ.SameCycle a b) ∧ n ∈ S) x 1 1 j
  simpa [cycleEGF] using h

/-- **Master Theorem 1 (Exponential Formula for arbitrary cycle-length sets `S`, weight `q`).** -/
public theorem master_cycleLengthsIn_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set ℕ) [DecidablePred (· ∈ S)] [∀ n, DecidablePred (AllCycleLengthsIn S n)]
    (x q : R) :
    permExcedanceCycleEGF (AllCycleLengthsIn S) x q =
      subst (C q * cycleEGF S x) (exp R) := by
  classical
  have hf0 : constantCoeff (C q * cycleEGF S x) = 0 := by
    rw [map_mul, constantCoeff_cycleEGF, mul_zero]
  have hY0 : constantCoeff (permExcedanceCycleEGF (AllCycleLengthsIn S) x q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_permExcedanceCycleEGF]
    have hP0 : AllCycleLengthsIn S 0 (1 : Equiv.Perm (Fin 0)) := fun i => i.elim0
    have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
    have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      rw [cycleQuotientCount_eq]; simp
    have hfilt : Finset.univ.filter (AllCycleLengthsIn S 0) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1, hP0]
    rw [hfilt, Finset.sum_singleton, he, hc]
    simp
  refine eq_subst_exp_of_derivative_eq hf0 hY0 ?_
  simp only [Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero, add_zero]
  ext m
  have hL := coeff_iterate_derivative_permExcedanceCycleEGF (AllCycleLengthsIn S) x q 1 m
  simp only [Function.iterate_one] at hL
  rw [hL, mul_comm (permExcedanceCycleEGF _ x q), mul_assoc]
  rw [coeff_C_mul, coeff_egf_mul (d⁄dX (cycleEGF S x))
    (permExcedanceCycleEGF (AllCycleLengthsIn S) x q)
    (fun j => ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
        (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ S), x ^ excedanceCount (j + 1) c)
    (fun n => ∑ τ ∈ Finset.univ.filter (AllCycleLengthsIn S n),
        x ^ excedanceCount n τ * q ^ cycleQuotientCount τ)
    (coeff_derivative_cycleEGF S x) (coeff_permExcedanceCycleEGF (AllCycleLengthsIn S) x q) m]
  have hstep := sepFam_peel_step_weight 0 (fun _ => S) S x (fun c => q ^ c) m
  have h1 : ∀ n, Finset.univ.filter (SepFam 1 (fun _ => S) S (n + 1)) =
      Finset.univ.filter (AllCycleLengthsIn S (n + 1)) := fun n => by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      by_cases h0 : σ.SameCycle i 0
      · have hcard : Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle 0) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h1 => h0.symm.trans h1, fun h1 => h0.trans h1⟩
        rw [hcard]
        exact h.2.1 0 (Nat.succ_pos 0)
      · refine h.2.2 i fun j hj => ?_
        have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rwa [hj0]
    · intro h
      refine ⟨fun i j hi hj _ => Fin.ext (by omega), fun i _ => h i, fun i _ => h i⟩
  have h0 : ∀ n, Finset.univ.filter (SepFam 0 (fun _ => S) S n) =
      Finset.univ.filter (AllCycleLengthsIn S n) := fun n => by
    ext σ; simp [sepFam_zero_iff]
  simp only [Nat.add_zero, h1, h0] at hstep
  rw [hstep, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : ∀ τ : Equiv.Perm (Fin (m - j)),
      x ^ excedanceCount (m - j) τ * q ^ (1 + cycleQuotientCount τ) =
        q * (x ^ excedanceCount (m - j) τ * q ^ cycleQuotientCount τ) := fun τ => by
    rw [pow_add, pow_one]; ring
  simp_rw [hpow, ← Finset.mul_sum]
  ring

/-- **Master Theorem 2 (Fixed cycle count `k` for arbitrary cycle-length sets `S`).** -/
public theorem master_cycleLengthsIn_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : Set ℕ) [DecidablePred (· ∈ S)] (x : R) (k : ℕ)
    [∀ n, DecidablePred (fun σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k)] :
    permExcedanceCycleEGF (fun n σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycleEGF S x) ^ k := by
  classical
  have : HasUniqueDiv R := .of_module_rat R
  -- Prove for all `k` via induction on `k` using `derivative.ext` and `sepFam_peel_step_weight`.
  suffices hall : ∀ k : ℕ,
      permExcedanceCycleEGF (fun n σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) • (cycleEGF S x) ^ k by
    convert hall k
  intro k'
  induction k' with
  | zero =>
    ext n
    rw [coeff_permExcedanceCycleEGF, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, coeff_one]
    cases n with
    | zero =>
      have hP0 : AllCycleLengthsIn S 0 (1 : Equiv.Perm (Fin 0)) ∧
          cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 :=
        ⟨fun i => i.elim0, by rw [cycleQuotientCount_eq]; simp⟩
      have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) =>
          AllCycleLengthsIn S 0 σ ∧ cycleQuotientCount σ = 0) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1, hP0]
      rw [hfilt, Finset.sum_singleton, he]
      simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
          AllCycleLengthsIn S (n + 1) σ ∧ cycleQuotientCount σ = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ h
        have hpos : 0 < cycleQuotientCount σ := by
          unfold cycleQuotientCount
          exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ 0⟩, Finite.of_fintype _⟩
        omega
      simp [hemp]
  | succ k ih =>
    refine derivative.ext ?_ ?_
    · have hrhs : d⁄dX ((((k + 1).factorial : ℚ)⁻¹) • (cycleEGF S x) ^ (k + 1)) =
          d⁄dX (cycleEGF S x) *
            permExcedanceCycleEGF
              (fun n σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k) x 1 := by
        rw [← IsScalarTower.algebraMap_smul R, smul_eq_C_mul, Derivation.leibniz, derivative_C,
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero, derivative_pow, Nat.add_sub_cancel, ih,
          ← IsScalarTower.algebraMap_smul R, smul_eq_C_mul]
        have hfac : C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹)) * ((k + 1 : ℕ) : PowerSeries R) =
            C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) := by
          rw [← map_natCast C, ← map_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
          congr 2
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp
        calc
          C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹)) *
              (((k + 1 : ℕ) : PowerSeries R) * cycleEGF S x ^ k * d⁄dX (cycleEGF S x))
            = (C (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹)) *
                ((k + 1 : ℕ) : PowerSeries R)) * cycleEGF S x ^ k * d⁄dX (cycleEGF S x) := by ring
          _ = d⁄dX (cycleEGF S x) *
                (C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * cycleEGF S x ^ k) := by
              rw [hfac]; ring
      rw [hrhs]
      ext m
      have hL := coeff_iterate_derivative_permExcedanceCycleEGF
        (fun n σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k + 1) x 1 1 m
      simp only [Function.iterate_one] at hL
      rw [hL, coeff_egf_mul (d⁄dX (cycleEGF S x))
        (permExcedanceCycleEGF (fun n σ => AllCycleLengthsIn S n σ ∧ cycleQuotientCount σ = k) x 1)
        (fun j => ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ S), x ^ excedanceCount (j + 1) c)
        (fun n => ∑ τ ∈ Finset.univ.filter (fun τ =>
            AllCycleLengthsIn S n τ ∧ cycleQuotientCount τ = k),
            x ^ excedanceCount n τ * 1 ^ cycleQuotientCount τ)
        (coeff_derivative_cycleEGF S x)
        (coeff_permExcedanceCycleEGF _ x 1) m]
      have hstep := sepFam_peel_step_weight 0 (fun _ => S) S x
        (fun c => if c = k + 1 then (1 : R) else 0) m
      have h1 : ∀ n, Finset.univ.filter (SepFam 1 (fun _ => S) S (n + 1)) =
          Finset.univ.filter (AllCycleLengthsIn S (n + 1)) := fun n => by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h i
          by_cases h0 : σ.SameCycle i 0
          · have hcard :
                Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle 0) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h1 => h0.symm.trans h1, fun h1 => h0.trans h1⟩
            rw [hcard]; exact h.2.1 0 (Nat.succ_pos 0)
          · refine h.2.2 i fun j hj => ?_
            rw [show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]; exact h0
        · intro h; refine ⟨fun i j hi hj _ => Fin.ext (by omega), fun i _ => h i, fun i _ => h i⟩
      have h0 : ∀ n, Finset.univ.filter (SepFam 0 (fun _ => S) S n) =
          Finset.univ.filter (AllCycleLengthsIn S n) := fun n => by
        ext σ; simp [sepFam_zero_iff]
      simp only [Nat.add_zero, h1, h0] at hstep
      have hfiltL : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
          AllCycleLengthsIn S (m + 1) σ ∧ cycleQuotientCount σ = k + 1),
          x ^ excedanceCount (m + 1) σ * (1 : R) ^ cycleQuotientCount σ =
          ∑ σ ∈ Finset.univ.filter (AllCycleLengthsIn S (m + 1)),
            x ^ excedanceCount (m + 1) σ * (if cycleQuotientCount σ = k + 1 then 1 else 0) := by
        simp only [one_pow, mul_one, mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
      rw [hfiltL, hstep]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      simp only [one_pow, mul_one, show ∀ c : ℕ, (1 + c = k + 1) ↔ c = k by intro c; omega,
        mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
    · rw [← IsScalarTower.algebraMap_smul R, smul_eq_C_mul, map_mul, map_pow,
        constantCoeff_cycleEGF, zero_pow (Nat.succ_ne_zero k), mul_zero,
        ← coeff_zero_eq_constantCoeff, coeff_permExcedanceCycleEGF]
      have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) =>
          AllCycleLengthsIn S 0 σ ∧ cycleQuotientCount σ = k + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ h
        have hc : cycleQuotientCount σ = 0 := by
          rw [Subsingleton.elim σ 1, cycleQuotientCount_eq]; simp
        omega
      rw [hemp, Finset.sum_empty, smul_zero]

/-- **Master Theorem 3 (`s`-th derivative for separated first points, cycle weight `q`).** -/
public theorem master_separated_q_iterate_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (s : ℕ) (R_head : ℕ → Set ℕ) (S_tail : Set ℕ)
    [∀ i, DecidablePred (· ∈ R_head i)]
    [∀ n, DecidablePred (SepFam s R_head S_tail n)]
    [∀ n, DecidablePred (AllCycleLengthsIn S_tail n)]
    (x q : R) :
    (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF (SepFam s R_head S_tail) x q) =
      C (q ^ s) * (∏ i ∈ Finset.range s, d⁄dX (cycleEGF (R_head i) x)) *
        permExcedanceCycleEGF (AllCycleLengthsIn S_tail) x q := by
  classical
  suffices hall : ∀ (s : ℕ) (R_head : ℕ → Set ℕ) [∀ i, DecidablePred (· ∈ R_head i)]
      [∀ n, DecidablePred (SepFam s R_head S_tail n)],
      (PowerSeries.derivative (R := R))^[s]
          (permExcedanceCycleEGF (SepFam s R_head S_tail) x q) =
        C (q ^ s) * (∏ i ∈ Finset.range s, d⁄dX (cycleEGF (R_head i) x)) *
          permExcedanceCycleEGF (AllCycleLengthsIn S_tail) x q by
    exact hall s R_head
  intro s
  induction s with
  | zero =>
    intro R_head _ _
    simp only [Function.iterate_zero, id_eq, pow_zero, map_one, Finset.range_zero,
      Finset.prod_empty, mul_one, one_mul]
    exact permExcedanceCycleEGF_congr (sepFam_zero_iff R_head S_tail) x q
  | succ s ih =>
    intro R_head _ _
    let R_shift := fun i => R_head (i + 1)
    have hstep_egf :
        (PowerSeries.derivative (R := R))^[s + 1]
            (permExcedanceCycleEGF (SepFam (s + 1) R_head S_tail) x q) =
          C q * d⁄dX (cycleEGF (R_head 0) x) *
            (PowerSeries.derivative (R := R))^[s]
              (permExcedanceCycleEGF (SepFam s R_shift S_tail) x q) := by
      ext m
      rw [coeff_iterate_derivative_permExcedanceCycleEGF, mul_assoc, coeff_C_mul,
        coeff_egf_mul (d⁄dX (cycleEGF (R_head 0) x))
          ((PowerSeries.derivative (R := R))^[s]
            (permExcedanceCycleEGF (SepFam s R_shift S_tail) x q))
          (fun j => ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
              (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ R_head 0),
              x ^ excedanceCount (j + 1) c)
          (fun n => ∑ τ ∈ Finset.univ.filter (SepFam s R_shift S_tail (n + s)),
              x ^ excedanceCount (n + s) τ * q ^ cycleQuotientCount τ)
          (coeff_derivative_cycleEGF (R_head 0) x)
          (coeff_iterate_derivative_permExcedanceCycleEGF (SepFam s R_shift S_tail) x q s) m]
      have hpeel := sepFam_peel_step_weight s R_head S_tail x (fun c => q ^ c) m
      rw [show m + (s + 1) = m + s + 1 by omega, hpeel, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : ∀ τ : Equiv.Perm (Fin (m - j + s)),
          x ^ excedanceCount (m - j + s) τ * q ^ (1 + cycleQuotientCount τ) =
            q * (x ^ excedanceCount (m - j + s) τ * q ^ cycleQuotientCount τ) := fun τ => by
        rw [pow_add, pow_one]; ring
      simp_rw [hpow, ← Finset.mul_sum]
      ring
    rw [hstep_egf, ih R_shift, Finset.prod_range_succ', pow_succ, map_mul]
    ring

/-- **Master Theorem 4 (`s`-th derivative for separated first points, fixed cycle count `k`).** -/
public theorem master_separated_cycleCount_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (s k : ℕ) (hk : s ≤ k) (R_head : ℕ → Set ℕ) (S_tail : Set ℕ)
    [∀ i, DecidablePred (· ∈ R_head i)]
    [∀ n, DecidablePred (fun σ => SepFam s R_head S_tail n σ ∧ cycleQuotientCount σ = k)]
    [∀ n, DecidablePred (fun σ => AllCycleLengthsIn S_tail n σ ∧ cycleQuotientCount σ = k - s)]
    (x : R) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF (fun n σ => SepFam s R_head S_tail n σ ∧ cycleQuotientCount σ = k)
          x 1) =
      (∏ i ∈ Finset.range s, d⁄dX (cycleEGF (R_head i) x)) *
        permExcedanceCycleEGF
          (fun n σ => AllCycleLengthsIn S_tail n σ ∧ cycleQuotientCount σ = k - s) x 1 := by
  classical
  suffices hall : ∀ (s k : ℕ) (_hk : s ≤ k) (R_head : ℕ → Set ℕ)
      [∀ i, DecidablePred (· ∈ R_head i)]
      [∀ n, DecidablePred (fun σ => SepFam s R_head S_tail n σ ∧ cycleQuotientCount σ = k)]
      [∀ n, DecidablePred (fun σ => AllCycleLengthsIn S_tail n σ ∧ cycleQuotientCount σ = k - s)],
      (PowerSeries.derivative (R := R))^[s]
          (permExcedanceCycleEGF (fun n σ => SepFam s R_head S_tail n σ ∧ cycleQuotientCount σ = k)
            x 1) =
        (∏ i ∈ Finset.range s, d⁄dX (cycleEGF (R_head i) x)) *
          permExcedanceCycleEGF
            (fun n σ => AllCycleLengthsIn S_tail n σ ∧ cycleQuotientCount σ = k - s) x 1 by
    exact hall s k hk R_head
  intro s
  induction s with
  | zero =>
    intro k _ R_head _ _ _
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.sub_zero]
    exact permExcedanceCycleEGF_congr
      (fun n σ => and_congr_left fun _ => sepFam_zero_iff R_head S_tail n σ) x 1
  | succ s ih =>
    intro k hk R_head _ _ _
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let R_shift := fun i => R_head (i + 1)
    have hstep_egf :
        (PowerSeries.derivative (R := R))^[s + 1]
            (permExcedanceCycleEGF
              (fun n σ => SepFam (s + 1) R_head S_tail n σ ∧ cycleQuotientCount σ = k' + 1) x 1) =
          d⁄dX (cycleEGF (R_head 0) x) *
            (PowerSeries.derivative (R := R))^[s]
              (permExcedanceCycleEGF
                (fun n σ => SepFam s R_shift S_tail n σ ∧ cycleQuotientCount σ = k') x 1) := by
      ext m
      rw [coeff_iterate_derivative_permExcedanceCycleEGF,
        coeff_egf_mul (d⁄dX (cycleEGF (R_head 0) x))
          ((PowerSeries.derivative (R := R))^[s]
            (permExcedanceCycleEGF
              (fun n σ => SepFam s R_shift S_tail n σ ∧ cycleQuotientCount σ = k') x 1))
          (fun j => ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
              (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ R_head 0),
              x ^ excedanceCount (j + 1) c)
          (fun n => ∑ τ ∈ Finset.univ.filter (fun τ =>
              SepFam s R_shift S_tail (n + s) τ ∧ cycleQuotientCount τ = k'),
              x ^ excedanceCount (n + s) τ * 1 ^ cycleQuotientCount τ)
          (coeff_derivative_cycleEGF (R_head 0) x)
          (coeff_iterate_derivative_permExcedanceCycleEGF _ x 1 s) m]
      have hpeel := sepFam_peel_step_weight s R_head S_tail x
        (fun c => if c = k' + 1 then (1 : R) else 0) m
      rw [show m + (s + 1) = m + s + 1 by omega]
      have hfiltL : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + s + 1)) =>
          SepFam (s + 1) R_head S_tail (m + s + 1) σ ∧ cycleQuotientCount σ = k' + 1),
          x ^ excedanceCount (m + s + 1) σ * (1 : R) ^ cycleQuotientCount σ =
          ∑ σ ∈ Finset.univ.filter (SepFam (s + 1) R_head S_tail (m + s + 1)),
            x ^ excedanceCount (m + s + 1) σ *
              (if cycleQuotientCount σ = k' + 1 then 1 else 0) := by
        simp only [one_pow, mul_one, mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
        exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
      rw [hfiltL, hpeel]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      simp only [one_pow, mul_one, show ∀ c : ℕ, (1 + c = k' + 1) ↔ c = k' by intro c; omega,
        mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_filter]
      exact Finset.sum_congr (by ext σ; simp [R_shift]) fun _ _ => rfl
    rw [hstep_egf, ih k' (by omega) R_shift, ← mul_assoc, Finset.prod_range_succ',
      mul_comm (d⁄dX (cycleEGF (R_head 0) x))]
    congr 1
    exact permExcedanceCycleEGF_congr (fun n σ => by rw [Nat.succ_sub_succ]) x 1

/-! ### Part 4: Bridge to `CyclicExcedanceEGF` (Theorems 5 & 6 + closed form over `ℚ`) -/

/-- Closed form of `permExcedanceCycleEGF (fun _ _ => True) x 1` over `ℚ` for `x ≠ 1`. -/
public theorem permEGF_eq_rat (x : ℚ) (hx : x ≠ 1) :
    permExcedanceCycleEGF (fun _ _ => True) x 1 =
      C (x - 1) * exp ℚ * (C x * exp ℚ - rescale x (exp ℚ))⁻¹ := by
  classical
  have hcyc : cycleEGF Set.univ x =
      X + logOf (C (x - 1) * (C x * exp ℚ - rescale x (exp ℚ))⁻¹) := by
    rw [← cyclicExcedanceEGF_eq x hx]
    ext n
    rw [cycleEGF, coeff_permExcedanceCycleEGF, coeff_mk]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), smul_eq_mul, div_eq_inv_mul]
      congr 1
      let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i j, σ.SameCycle i j)
      have hcard : ∀ m, circularEulerian (n + 1) m =
          (S.filter (fun σ => excedanceCount (n + 1) σ = m)).card := fun m => by
        simp [S, circularEulerian, Finset.filter_filter, and_comm]
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
          (0 < n + 1 ∧ ∀ i j, σ.SameCycle i j) ∧ n + 1 ∈ (Set.univ : Set ℕ)) = S := by
        ext σ; simp [S]
      rw [hfilt]
      simp only [one_pow, mul_one]
      have hle : ∀ σ : Equiv.Perm (Fin (n + 1)), excedanceCount (n + 1) σ < n + 2 := fun σ => by
        have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (n + 1))))
          (p := fun i => i < σ i)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        unfold excedanceCount; omega
      symm
      calc
        ∑ m ∈ Finset.range (n + 2), (circularEulerian (n + 1) m : ℚ) * x ^ m
          = ∑ m ∈ Finset.range (n + 2),
              ∑ σ ∈ S.filter (fun σ => excedanceCount (n + 1) σ = m),
                x ^ excedanceCount (n + 1) σ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        _ = ∑ σ ∈ S, x ^ excedanceCount (n + 1) σ :=
            Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _
  have hmaster := master_cycleLengthsIn_q_eq_exp (R := ℚ) Set.univ x 1
  have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
  rw [htrue, map_one, one_mul, hcyc] at hmaster
  let D : PowerSeries ℚ := C x * exp ℚ - rescale x (exp ℚ)
  let U : PowerSeries ℚ := C (x - 1) * D⁻¹
  have hE : constantCoeff (rescale x (exp ℚ)) = 1 := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  have hD : constantCoeff D = x - 1 := by simp [D, hE, constantCoeff_exp]
  have hU : constantCoeff U = 1 := by
    simp [U, constantCoeff_inv, hD, sub_ne_zero.mpr hx]
  rw [hmaster, subst_exp_add (by simp) (constantCoeff_logOf hU), X_subst, subst_exp_logOf hU]
  dsimp only [U, D]
  ring

/-- Derivative of `cycleEGF Set.univ x` over `ℚ` for `x ≠ 1` in both forms. -/
public theorem derivative_cycleEGF_univ_rat (x : ℚ) (hx : x ≠ 1) :
    d⁄dX (cycleEGF Set.univ x) =
      C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1) ∧
    d⁄dX (cycleEGF Set.univ x) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 * rescale (x - 1) (exp ℚ) := by
  classical
  let E : PowerSeries ℚ := rescale x (exp ℚ)
  let D : PowerSeries ℚ := C x * exp ℚ - E
  let U : PowerSeries ℚ := C (x - 1) * D⁻¹
  have hE0 : constantCoeff E = 1 := by simp [E, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  have hD0 : constantCoeff D = x - 1 := by simp [D, hE0, constantCoeff_exp]
  have hDD : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by rwa [hD0, sub_ne_zero])
  have hA : permExcedanceCycleEGF (fun _ _ => True) x 1 = exp ℚ * U := by
    rw [permEGF_eq_rat x hx]; dsimp only [U, D, E]; ring
  have hC : cycleEGF Set.univ x = X + logOf U := by
    have hmaster := master_cycleLengthsIn_q_eq_exp (R := ℚ) Set.univ x 1
    have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
        permExcedanceCycleEGF (fun _ _ => True) x 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
    rw [htrue, map_one, one_mul] at hmaster
    have hU0 : constantCoeff U = 1 := by
      simp [U, constantCoeff_inv, hD0, sub_ne_zero.mpr hx]
    refine eq_of_subst_exp_eq (constantCoeff_cycleEGF Set.univ x)
      (by simp [constantCoeff_logOf hU0]) ?_
    rw [← hmaster, hA, subst_exp_add (by simp) (constantCoeff_logOf hU0), X_subst,
      subst_exp_logOf hU0]
  have hA_deriv : d⁄dX (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 * d⁄dX (cycleEGF Set.univ x) := by
    have hmaster := master_cycleLengthsIn_q_eq_exp (R := ℚ) Set.univ x 1
    have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
        permExcedanceCycleEGF (fun _ _ => True) x 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
    rw [htrue, map_one, one_mul] at hmaster
    rw [hmaster, derivative_subst_exp (constantCoeff_cycleEGF Set.univ x)]
  have dE : d⁄dX E = C x * E := by
    have h1 : E = subst (C x * X) (exp ℚ) := (subst_exp_C_mul_X x).symm
    rw [h1, derivative_subst_exp (by simp), derivative_C_mul_X]
    ring
  have dD : d⁄dX D = D - C (x - 1) * E := by
    simp only [D, map_sub, map_one, Derivation.leibniz, derivative_C, smul_eq_mul, derivative_exp,
      dE]
    ring
  have dU : d⁄dX U = U * (E * U - 1) := by
    have key : D⁻¹ ^ 2 * D = D⁻¹ := by calc D⁻¹ ^ 2 * D = D⁻¹ * (D * D⁻¹) := by ring
      _ = D⁻¹ := by rw [hDD, mul_one]
    simp only [U, Derivation.leibniz, derivative_C, smul_eq_mul, derivative_inv', dD]
    rw [mul_sub, neg_mul, neg_mul, key]
    ring
  have hAU : d⁄dX (exp ℚ * U) = (exp ℚ * U) * (E * U) := by
    rw [Derivation.leibniz, derivative_exp, dU, smul_eq_mul, smul_eq_mul]
    ring
  have hEU : d⁄dX (cycleEGF Set.univ x) = E * U := by
    rw [hA] at hA_deriv
    have hunit : IsUnit (exp ℚ * U) :=
      isUnit_iff_constantCoeff.mpr (by
        rw [map_mul, constantCoeff_exp, one_mul]
        simp [U, constantCoeff_inv, hD0, sub_ne_zero.mpr hx])
    exact hunit.mul_left_cancel (hA_deriv.symm.trans hAU)
  rw [hEU, hA]
  constructor
  · have hmul : (C x * (exp ℚ * U) - C (x - 1)) * D = (E * U) * D := by
      have hUD : U * D = C (x - 1) := by dsimp only [U]; rw [mul_assoc, mul_comm D⁻¹, hDD, mul_one]
      calc
        (C x * (exp ℚ * U) - C (x - 1)) * D
          = C x * exp ℚ * (U * D) - C (x - 1) * D := by ring
        _ = C (x - 1) * (C x * exp ℚ - D) := by rw [hUD]; ring
        _ = E * (U * D) := by rw [hUD]; dsimp only [D]; ring
        _ = (E * U) * D := by ring
    calc
      E * U = (E * U) * (D * D⁻¹) := by rw [hDD, mul_one]
      _ = ((E * U) * D) * D⁻¹ := by ring
      _ = ((C x * (exp ℚ * U) - C (x - 1)) * D) * D⁻¹ := by rw [hmul]
      _ = (C x * (exp ℚ * U) - C (x - 1)) * (D * D⁻¹) := by ring
      _ = C x * (exp ℚ * U) - C (x - 1) := by rw [hDD, mul_one]
  · have hEfac : E = exp ℚ * rescale (x - 1) (exp ℚ) := by
      dsimp only [E]
      have h1 := exp_mul_exp_eq_exp_add (A := ℚ) 1 (x - 1)
      rw [show (1 : ℚ) + (x - 1) = x by ring, rescale_one] at h1
      exact h1.symm
    rw [hEfac]
    ring

end AssociatedStirlingEulerianCore

open AssociatedStirlingEulerianCore PowerSeries

/-- **Logarithm of the Eulerian generating function.** Let $R$ be a commutative $\mathbb{Q}$-algebra
and $x \in R$, and work with formal power series in $u$ over $R$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$), and let $S_n$ be the
set of permutations of $\{0, \dots, n-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$ be the exponential generating
function of excedances over all permutations, and let $C(x,u)$ be the same sum restricted to
circular permutations, that is, to the permutations of $n \ge 1$ points that consist of a single
cycle. Then $\exp C(x,u) = A(x,u)$, that is, $C(x,u) = \ln A(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`). -/
public theorem exp_circularPermEGF_eq_permEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) Set.univ x 1
  rw [map_one, one_mul] at h1
  have hL : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
  have hC : cycleEGF (R := R) Set.univ x =
      permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1
  rw [hL, hC] at h1
  exact h1.symm

/-- **Circular Eulerian numbers are shifted Eulerian numbers.** An excedance of a permutation
$\sigma$ of $n$ objects $1, \dots, n$ is an index $i$ with $\sigma(i) > i$. Let $C_{n,m}$ be the
number of circular permutations of $n$ objects (permutations with a single cycle through all
$n \ge 1$ points) with exactly $m$ excedances, and let $A_{n,m}$ be the number of permutations of
$n$ objects with exactly $m$ excedances (the $0$-associated Stirling Eulerian number, which
counts the permutations all of whose cycle lengths exceed $0$, that is, all permutations). Then
$C_{1,0} = 1$; for all $n \ge 2$ and $1 \le m \le n$ we have $C_{n,m} = A_{n-1,m-1}$; and for
every $n \ge 2$ the polynomial identity $C_n(x) = x\,A_{n-1}(x)$ holds in $\mathbb{Z}[x]$, where
$C_n(x) = \sum_{m=0}^{n} C_{n,m} x^m$ and $A_{n-1}(x) = \sum_{m=0}^{n-1} A_{n-1,m} x^m$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 5 (`jis-2025-25.5.7-thm-5`). -/
public theorem circularEulerian_eq_eulerian :
    circularEulerian 1 0 = 1 ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n →
      circularEulerian n m = rAssociatedStirlingEulerian 0 (n - 1) (m - 1)) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * Polynomial.X ^ m) =
        Polynomial.X * ∑ m ∈ Finset.range n,
          (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * Polynomial.X ^ m := by
  have hpoly : ∀ n : ℕ, 2 ≤ n →
      (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * Polynomial.X ^ m) =
        Polynomial.X * ∑ m ∈ Finset.range n,
          (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * Polynomial.X ^ m := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    refine intPoly_eq_of_eval_rat_ne_one fun x hx => ?_
    have hd := congrArg (coeff (k + 1)) (derivative_cycleEGF_univ_rat x hx).1
    rw [coeff_derivative_cycleEGF, map_sub, coeff_C_mul, coeff_permExcedanceCycleEGF,
      coeff_C, ite_eq_right (Nat.succ_ne_zero k), sub_zero] at hd
    simp only [smul_eq_mul, one_pow, mul_one, Set.mem_univ, and_true, Finset.filter_true] at hd
    have hfac : (((k + 1).factorial : ℚ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)))
    rw [mul_left_comm] at hd
    have hsum := mul_left_cancel₀ hfac hd
    -- Rewrite both sides of `hsum` as evaluations of the polynomials at `x`.
    have hL : Polynomial.aeval x
        (∑ m ∈ Finset.range (k + 3), (circularEulerian (k + 2) m : ℤ[X]) * Polynomial.X ^ m) =
        ∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (k + 2)) =>
          0 < k + 2 ∧ ∀ a b, c.SameCycle a b), x ^ excedanceCount (k + 2) c := by
      rw [map_sum]
      let S := Finset.univ.filter (fun c : Equiv.Perm (Fin (k + 2)) =>
        0 < k + 2 ∧ ∀ a b, c.SameCycle a b)
      have hcard : ∀ m, circularEulerian (k + 2) m =
          (S.filter (fun σ => excedanceCount (k + 2) σ = m)).card := fun m => by
        simp [S, circularEulerian, Finset.filter_filter]
      have hle : ∀ σ : Equiv.Perm (Fin (k + 2)), excedanceCount (k + 2) σ < k + 3 := fun σ => by
        have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (k + 2))))
          (p := fun i => i < σ i)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        unfold excedanceCount; omega
      calc
        ∑ m ∈ Finset.range (k + 3),
            Polynomial.aeval x ((circularEulerian (k + 2) m : ℤ[X]) * Polynomial.X ^ m)
          = ∑ m ∈ Finset.range (k + 3),
              ∑ σ ∈ S.filter (fun σ => excedanceCount (k + 2) σ = m),
                x ^ excedanceCount (k + 2) σ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
            rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        _ = ∑ σ ∈ S, x ^ excedanceCount (k + 2) σ :=
            Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _
    have hR : Polynomial.aeval x
        (Polynomial.X * ∑ m ∈ Finset.range (k + 2),
          (rAssociatedStirlingEulerian 0 (k + 1) m : ℤ[X]) * Polynomial.X ^ m) =
        x * ∑ σ : Equiv.Perm (Fin (k + 1)), x ^ excedanceCount (k + 1) σ := by
      rw [map_mul, Polynomial.aeval_X, map_sum]
      congr 1
      have hall0 : ∀ σ : Equiv.Perm (Fin (k + 1)), IsRAssociatedCyclePerm 0 (k + 1) σ := fun σ =>
        ⟨fun _ _ => Nat.zero_lt_one, fun m hm => by
          have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hm); omega⟩
      have hcard : ∀ m, rAssociatedStirlingEulerian 0 (k + 1) m =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) =>
            excedanceCount (k + 1) σ = m)).card := fun m => by
        simp [rAssociatedStirlingEulerian, Finset.filter_eq_self.mpr fun σ _ => hall0 σ]
      have hle : ∀ σ : Equiv.Perm (Fin (k + 1)), excedanceCount (k + 1) σ < k + 2 := fun σ => by
        have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (k + 1))))
          (p := fun i => i < σ i)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        unfold excedanceCount; omega
      calc
        ∑ m ∈ Finset.range (k + 2),
            Polynomial.aeval x
              ((rAssociatedStirlingEulerian 0 (k + 1) m : ℤ[X]) * Polynomial.X ^ m)
          = ∑ m ∈ Finset.range (k + 2),
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) =>
                excedanceCount (k + 1) σ = m), x ^ excedanceCount (k + 1) σ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
            rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        _ = ∑ σ : Equiv.Perm (Fin (k + 1)), x ^ excedanceCount (k + 1) σ :=
            Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _
    rw [hL, hR]
    exact hsum
  refine ⟨circularEulerian_small.2.1, ?_, hpoly⟩
  intro n m hn hm1 hmn
  have hEq := congrArg (fun p : ℤ[X] => p.coeff m) (hpoly n hn)
  have hL :
      (∑ i ∈ Finset.range (n + 1), (circularEulerian n i : ℤ[X]) * Polynomial.X ^ i).coeff m =
      (circularEulerian n m : ℤ) := by
    have hlin := map_sum (Polynomial.lcoeff ℤ m)
      (fun i => (circularEulerian n i : ℤ[X]) * Polynomial.X ^ i) (Finset.range (n + 1))
    simp only [Polynomial.lcoeff_apply] at hlin
    rw [hlin]
    rw [Finset.sum_eq_single m
      (fun i _ him => by rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow,
        ite_eq_right (Ne.symm him), mul_zero])
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  have hR : (Polynomial.X * ∑ i ∈ Finset.range n,
      (rAssociatedStirlingEulerian 0 (n - 1) i : ℤ[X]) * Polynomial.X ^ i).coeff m =
      (rAssociatedStirlingEulerian 0 (n - 1) (m - 1) : ℤ) := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', Polynomial.coeff_X_mul]
    have hlin := map_sum (Polynomial.lcoeff ℤ (m - 1))
      (fun i => (rAssociatedStirlingEulerian 0 (n - 1) i : ℤ[X]) * Polynomial.X ^ i)
      (Finset.range n)
    simp only [Polynomial.lcoeff_apply] at hlin
    rw [hlin]
    rw [Finset.sum_eq_single (m - 1)
      (fun i _ him => by rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow,
        ite_eq_right (Ne.symm him), mul_zero])
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  rw [hL, hR] at hEq
  exact Int.ofNat.inj hEq

namespace AssociatedStirlingEulerianCore

/-- Circular permutation excedance polynomial equals `x * A_{n-1}(x)` in any commutative ring. -/
public theorem sum_circularPerm_excedance {R : Type*} [CommRing R] (x : R) (n : ℕ) (hn : 2 ≤ n) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j),
        x ^ excedanceCount n σ =
      x * ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ := by
  have hpoly := congrArg (Polynomial.aeval x) (circularEulerian_eq_eulerian.2.2 n hn)
  have hL : Polynomial.aeval x
      (∑ m ∈ Finset.range (n + 1), (circularEulerian n m : ℤ[X]) * Polynomial.X ^ m) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j),
        x ^ excedanceCount n σ := by
    rw [map_sum]
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j)
    have hcard : ∀ m, circularEulerian n m = (S.filter (fun σ => excedanceCount n σ = m)).card :=
      fun m => by simp [S, circularEulerian, Finset.filter_filter]
    have hle : ∀ σ : Equiv.Perm (Fin n), excedanceCount n σ < n + 1 := fun σ => by
      have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => i < σ i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      unfold excedanceCount; omega
    calc
      ∑ m ∈ Finset.range (n + 1),
          Polynomial.aeval x ((circularEulerian n m : ℤ[X]) * Polynomial.X ^ m)
        = ∑ m ∈ Finset.range (n + 1),
            ∑ σ ∈ S.filter (fun σ => excedanceCount n σ = m), x ^ excedanceCount n σ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
          rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      _ = ∑ σ ∈ S, x ^ excedanceCount n σ :=
          Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _
  have hR : Polynomial.aeval x
      (Polynomial.X * ∑ m ∈ Finset.range n,
        (rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * Polynomial.X ^ m) =
      x * ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ := by
    rw [map_mul, Polynomial.aeval_X, map_sum]
    congr 1
    have hall0 : ∀ σ : Equiv.Perm (Fin (n - 1)), IsRAssociatedCyclePerm 0 (n - 1) σ := fun σ =>
      ⟨fun _ _ => Nat.zero_lt_one, fun m hm => by
        have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hm); omega⟩
    have hcard : ∀ m, rAssociatedStirlingEulerian 0 (n - 1) m =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n - 1)) =>
          excedanceCount (n - 1) σ = m)).card := fun m => by
      simp [rAssociatedStirlingEulerian, Finset.filter_eq_self.mpr fun σ _ => hall0 σ]
    have hle : ∀ σ : Equiv.Perm (Fin (n - 1)), excedanceCount (n - 1) σ < n := fun σ => by
      have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (n - 1))))
        (p := fun i => i < σ i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      unfold excedanceCount; omega
    calc
      ∑ m ∈ Finset.range n,
          Polynomial.aeval x
            ((rAssociatedStirlingEulerian 0 (n - 1) m : ℤ[X]) * Polynomial.X ^ m)
        = ∑ m ∈ Finset.range n,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n - 1)) =>
              excedanceCount (n - 1) σ = m), x ^ excedanceCount (n - 1) σ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
          rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      _ = ∑ σ : Equiv.Perm (Fin (n - 1)), x ^ excedanceCount (n - 1) σ :=
          Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _
  rw [← hL, ← hR]
  exact hpoly

/-- For ANY commutative `ℚ`-algebra `R` and `x : R`, `d⁄dX (cycleEGF Set.univ x)` equals both
`C x * A(x, u) - C (x - 1)` and `A(x, u) * exp ((x - 1) * u)`. -/
public theorem derivative_cycleEGF_univ {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    d⁄dX (cycleEGF Set.univ x) =
      C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1) ∧
    d⁄dX (cycleEGF Set.univ x) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        subst (C (x - 1) * X) (exp R) := by
  have h1 : d⁄dX (cycleEGF Set.univ x) =
      C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1) := by
    ext n
    rw [coeff_derivative_cycleEGF, map_sub, coeff_C_mul, coeff_permExcedanceCycleEGF, coeff_C]
    simp only [Set.mem_univ, and_true, one_pow, mul_one, Finset.filter_true]
    cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, ite_true]
      have h0 : ∑ σ : Equiv.Perm (Fin 0), x ^ excedanceCount 0 σ = 1 := by
        have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
        simp [Finset.univ_unique, he]
      have h1' : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          0 < 1 ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount 1 σ = 1 := by
        have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
        have h1c : ∀ i j : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle i j := fun i j => by
          rw [Subsingleton.elim i j]
        have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
            0 < 1 ∧ ∀ i j, σ.SameCycle i j) = {1} := by
          ext σ; simp [Subsingleton.elim σ 1, h1c]
        rw [hfilt, Finset.sum_singleton, he, pow_zero]
      rw [h0, h1']; ring
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), sub_zero, mul_smul_comm]
      congr 1
      have hcirc := sum_circularPerm_excedance x (n + 2) (by omega)
      simpa [Nat.add_sub_cancel] using hcirc
  refine ⟨h1, ?_⟩
  -- For the second identity, lift coefficient-by-coefficient from `ℤ[X]` via
  -- `intPoly_eq_of_eval_rat_ne_one`.
  ext n
  rw [coeff_derivative_cycleEGF, subst_exp_C_mul_X,
    coeff_egf_mul (permExcedanceCycleEGF (fun _ _ => True) x 1) (rescale (x - 1) (exp R))
      (fun k => ∑ σ : Equiv.Perm (Fin k), x ^ excedanceCount k σ)
      (fun k => (x - 1) ^ k)
      (fun k => by simp [coeff_permExcedanceCycleEGF])
      (fun k => by
        rw [coeff_rescale, coeff_exp, Algebra.smul_def, one_div, mul_comm]) n]
  congr 1
  simp only [Set.mem_univ, and_true]
  let P : ℤ[X] := ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      0 < n + 1 ∧ ∀ a b, σ.SameCycle a b), Polynomial.X ^ excedanceCount (n + 1) σ
  let Q : ℤ[X] := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ[X]) *
      ((∑ σ : Equiv.Perm (Fin j), Polynomial.X ^ excedanceCount j σ) *
        (Polynomial.X - 1) ^ (n - j))
  have hPQ : P = Q := by
    refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
    have hd := congrArg (coeff n) (derivative_cycleEGF_univ_rat r hr).2
    rw [coeff_derivative_cycleEGF,
      coeff_egf_mul (permExcedanceCycleEGF (fun _ _ => True) r 1) (rescale (r - 1) (exp ℚ))
        (fun k => ∑ σ : Equiv.Perm (Fin k), r ^ excedanceCount k σ)
        (fun k => (r - 1) ^ k)
        (fun k => by simp [coeff_permExcedanceCycleEGF])
        (fun k => by simp [coeff_rescale, coeff_exp, one_div, mul_comm]) n] at hd
    simp only [Set.mem_univ, and_true, smul_eq_mul] at hd
    have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hsum := mul_left_cancel₀ hfac hd
    simpa [P, Q, map_sum, map_mul, map_sub, map_pow, map_natCast, map_one] using hsum
  have hev := congrArg (Polynomial.aeval x) hPQ
  simpa [P, Q, map_sum, map_mul, map_sub, map_pow, map_natCast, map_one] using hev

end AssociatedStirlingEulerianCore

end

end MetaMathlibExt

