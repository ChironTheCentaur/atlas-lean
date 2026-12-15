/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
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

/-!
# Associated Stirling–Eulerian numbers and generating functions (closed)

This file closes all remaining 58 statements (complementing Theorems 5 and 6 in
`AssociatedStirlingEulerianCore`) from Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao,
*Associated Stirling Eulerian Numbers and Their $q$-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open scoped Polynomial
open AssociatedStirlingEulerianCore

/-! ### Private bridge lemmas -/

private theorem sameCycle_filter_eq_support_cycleOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : σ i ≠ i) :
    Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).support := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.Perm.mem_support_cycleOf_iff]
  exact ⟨fun h => ⟨h, Equiv.Perm.mem_support.mpr hi⟩, fun h => h.1⟩

private theorem sameCycle_filter_eq_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : σ i = i) :
    Finset.univ.filter (σ.SameCycle i) = {i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => (h.eq_of_left hi).symm, fun h => h ▸ Equiv.Perm.SameCycle.refl σ j⟩

private theorem isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n σ ↔ AllCycleLengthsIn {l | l ≤ r} n σ := by
  constructor
  · rintro ⟨h1, h2⟩ i
    change (Finset.univ.filter (σ.SameCycle i)).card ≤ r
    by_cases hi : σ i = i
    · rw [sameCycle_filter_eq_singleton σ i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [sameCycle_filter_eq_support_cycleOf σ i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hi)), rfl⟩
  · intro h
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · have := h i
      change (Finset.univ.filter (σ.SameCycle i)).card ≤ r at this
      rwa [sameCycle_filter_eq_singleton σ i hi, Finset.card_singleton] at this
    · rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← sameCycle_filter_eq_support_cycleOf σ a hσa]
      exact h a

private theorem isRAssociatedCyclePerm_iff_allCycleLengthsIn (r n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    IsRAssociatedCyclePerm r n σ ↔ AllCycleLengthsIn {l | r < l} n σ := by
  constructor
  · rintro ⟨h1, h2⟩ i
    change r < (Finset.univ.filter (σ.SameCycle i)).card
    by_cases hi : σ i = i
    · rw [sameCycle_filter_eq_singleton σ i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [sameCycle_filter_eq_support_cycleOf σ i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hi)), rfl⟩
  · intro h
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · have := h i
      change r < (Finset.univ.filter (σ.SameCycle i)).card at this
      rwa [sameCycle_filter_eq_singleton σ i hi, Finset.card_singleton] at this
    · rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← sameCycle_filter_eq_support_cycleOf σ a hσa]
      exact h a

private theorem isRCyclePerm_iff_allCycleLengthsIn (r n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ AllCycleLengthsIn {r} n σ := Iff.rfl

private theorem fixedPointsLessThanS_iff_sepFam (s n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ) ↔
      SepFam s (fun _ => Set.univ) {l | 1 < l} n σ := by
  constructor
  · rintro ⟨hfp, hsep⟩
    refine ⟨hsep, fun _ _ => trivial, fun i hi => ?_⟩
    change 1 < (Finset.univ.filter (σ.SameCycle i)).card
    have hne : σ i ≠ i := fun h => hi i (hfp i h) Equiv.Perm.SameCycle.rfl
    have h2 : ({i, σ i} : Finset (Fin n)) ⊆ Finset.univ.filter (σ.SameCycle i) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr
          Equiv.Perm.SameCycle.rfl⟩
    have hcard := Finset.card_le_card h2
    rw [Finset.card_pair hne.symm] at hcard
    omega
  · rintro ⟨hsep, _, htail⟩
    refine ⟨fun i hi => ?_, hsep⟩
    by_contra hge
    have hdisj : ∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j := by
      intro j hj hsc
      have hji : j = i := (hsc.eq_of_left hi).symm
      subst hji
      exact hge hj
    have hgt := htail i hdisj
    change 1 < (Finset.univ.filter (σ.SameCycle i)).card at hgt
    rw [sameCycle_filter_eq_singleton σ i hi, Finset.card_singleton] at hgt
    omega

private theorem derangement_iff_isRAssociatedCyclePerm_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ i : Fin n, σ i ≠ i) ↔ IsRAssociatedCyclePerm 1 n σ := by
  constructor
  · intro h
    refine ⟨fun i hi => absurd hi (h i), fun m hm => ?_⟩
    have h2 := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp hm)
    omega
  · intro h i hi
    have := h.1 i hi
    omega

private theorem derangement_cycleType_card_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, σ i ≠ i) :
    σ.cycleType.card = cycleQuotientCount σ := by
  rw [cycleQuotientCount_eq]
  have : IsEmpty (Function.fixedPoints σ) := ⟨fun ⟨i, hi⟩ => h i hi⟩
  rw [Fintype.card_eq_zero, add_zero]

private theorem circularEulerian_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    circularEulerian n 0 = 0 := by
  unfold circularEulerian
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro σ _ ⟨⟨_, hall⟩, hexc⟩
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ σ ⟨0, by omega⟩ := by
    intro h0eq
    have hsc := hall ⟨0, by omega⟩ ⟨1, by omega⟩
    have h10 : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := (hsc.eq_of_left h0eq.symm).symm
    have hval := congrArg Fin.val h10
    dsimp only at hval
    exact Nat.one_ne_zero hval
  have hlt : (⟨0, by omega⟩ : Fin n) < σ ⟨0, by omega⟩ :=
    Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv.symm))
  have hmem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n => i < σ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hpos : 0 < excedanceCount n σ := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

private theorem sum_excedance_eq_poly_sum {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] :
    (∑ σ ∈ Finset.univ.filter P, (Polynomial.X : ℤ[X]) ^ excedanceCount n σ) =
      ∑ m ∈ Finset.range (n + 1),
        (((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)).card : ℤ[X]) *
          Polynomial.X ^ m := by
  have hle : ∀ σ : Equiv.Perm (Fin n), excedanceCount n σ < n + 1 := fun σ => by
    have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => i < σ i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold excedanceCount; omega
  symm
  calc
    ∑ m ∈ Finset.range (n + 1),
        (((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)).card : ℤ[X]) *
          Polynomial.X ^ m
      = ∑ m ∈ Finset.range (n + 1),
          ∑ σ ∈ (Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m),
            (Polynomial.X : ℤ[X]) ^ excedanceCount n σ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    _ = ∑ σ ∈ Finset.univ.filter P, (Polynomial.X : ℤ[X]) ^ excedanceCount n σ :=
        Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_range.mpr (hle σ)) _

private theorem coeff_sum_excedance {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] (m : ℕ) (hm : m ≤ n) :
    (∑ σ ∈ Finset.univ.filter P, (Polynomial.X : ℤ[X]) ^ excedanceCount n σ).coeff m =
      (((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)).card : ℤ) := by
  rw [sum_excedance_eq_poly_sum]
  have hlin := map_sum (Polynomial.lcoeff ℤ m)
    (fun k => (((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = k)).card : ℤ[X]) *
      Polynomial.X ^ k) (Finset.range (n + 1))
  simp only [Polynomial.lcoeff_apply] at hlin
  rw [hlin]
  rw [Finset.sum_eq_single m
    (fun k _ hkm => by rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow,
      ite_eq_right (Ne.symm hkm), mul_zero])
    (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
    Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]

private theorem coeff_sum_excedance_any {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] (m : ℕ) :
    (∑ σ ∈ Finset.univ.filter P, (Polynomial.X : ℤ[X]) ^ excedanceCount n σ).coeff m =
      (((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)).card : ℤ) := by
  by_cases hm : m ≤ n
  · exact coeff_sum_excedance P m hm
  · have hlin := map_sum (Polynomial.lcoeff ℤ m)
      (fun σ : Equiv.Perm (Fin n) => (Polynomial.X : ℤ[X]) ^ excedanceCount n σ)
      (Finset.univ.filter P)
    simp only [Polynomial.lcoeff_apply] at hlin
    rw [hlin]
    have hlt : ∀ σ : Equiv.Perm (Fin n), excedanceCount n σ < m := fun σ => by
      have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => i < σ i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      unfold excedanceCount; omega
    have h0 : ∑ σ ∈ Finset.univ.filter P,
        ((Polynomial.X : ℤ[X]) ^ excedanceCount n σ).coeff m = 0 :=
      Finset.sum_eq_zero fun σ _ => by
        rw [Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_gt (hlt σ))]
    have hemp : ((Finset.univ.filter P).filter (fun σ => excedanceCount n σ = m)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ heq; have := hlt σ; omega
    rw [h0, hemp, Finset.card_empty, Nat.cast_zero]

private theorem cycleEGF_Iic {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    cycleEGF {l | l ≤ r} x =
      PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) * PowerSeries.X ^ (j + 1) := by
  ext n
  rw [cycleEGF, coeff_permExcedanceCycleEGF, map_add, PowerSeries.coeff_X, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Set.mem_ofPred_eq, one_pow, mul_one]
  cases n with
  | zero =>
    simp only [Nat.zero_ne_one, ↓reduceIte, zero_add]
    simp
  | succ n =>
    cases n with
    | zero =>
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          (0 < 1 ∧ ∀ i j, σ.SameCycle i j) ∧ 1 ≤ r), x ^ excedanceCount 1 σ = 1 := by
        have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
            (0 < 1 ∧ ∀ i j, σ.SameCycle i j) ∧ 1 ≤ r) = {1} := by
          ext σ
          have h1c : ∀ i j : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle i j := fun i j => by
            rw [Subsingleton.elim i j]
          simp [Subsingleton.elim σ 1, h1c, hr]
        have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
        rw [hfilt, Finset.sum_singleton, he, pow_zero]
      have hR : ∑ j ∈ Finset.Icc 1 (r - 1),
          ((((j + 1).factorial : ℚ)⁻¹) • (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            (if 0 = j then (1 : R) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have := (Finset.mem_Icc.mp hj).1
          rw [ite_eq_right (by omega), mul_zero]
      rw [h1, hR, add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    | succ m =>
      rw [ite_eq_right (by omega), zero_add]
      by_cases hmr : m + 2 ≤ r
      · rw [Finset.sum_eq_single (m + 1)
          (fun j _ hjm => by rw [ite_eq_right (by omega), mul_zero])
          (fun h => (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim),
          ite_eq_left rfl, mul_one]
        congr 1
        have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) =>
            (0 < m + 2 ∧ ∀ i j, σ.SameCycle i j) ∧ m + 2 ≤ r) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) =>
              0 < m + 2 ∧ ∀ i j, σ.SameCycle i j) := by
          ext σ; simp [hmr]
        rw [hfilt]
        simpa [Nat.add_sub_cancel] using sum_circularPerm_excedance x (m + 2) (by omega)
      · have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) =>
            (0 < m + 2 ∧ ∀ i j, σ.SameCycle i j) ∧ m + 2 ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro σ _ h; exact hmr h.2
        have hR : ∑ j ∈ Finset.Icc 1 (r - 1),
            ((((j + 1).factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
              (if m + 2 = j + 1 then (1 : R) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have := (Finset.mem_Icc.mp hj).2
            rw [ite_eq_right (by omega), mul_zero]
        rw [hemp, Finset.sum_empty, smul_zero, hR]

private theorem derivative_cycleEGF_Iic {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative (R := R) (cycleEGF {l | l ≤ r} x) =
      1 + ∑ i ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C (((i.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i := by
  rw [cycleEGF_Iic x r hr, map_add, PowerSeries.derivative_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    Nat.add_sub_cancel, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul]
  congr 2
  rw [Algebra.smul_def, Algebra.smul_def, mul_comm _ ((i + 1 : ℕ) : R), ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h2 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  field_simp

private theorem cycleEGF_singleton {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    cycleEGF {r} x =
      PowerSeries.C (((r.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
        PowerSeries.X ^ r := by
  ext n
  rw [cycleEGF, coeff_permExcedanceCycleEGF, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp only [Set.mem_singleton_iff, one_pow, mul_one]
  by_cases hnr : n = r
  · subst hnr
    rw [ite_eq_left rfl, mul_one]
    congr 1
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = n) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j) := by
      ext σ; simp
    rw [hfilt]
    exact sum_circularPerm_excedance x n hr
  · rw [ite_eq_right hnr, mul_zero]
    have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro σ _ h; exact hnr h.2
    rw [hemp, Finset.sum_empty, smul_zero]

private theorem derivative_cycleEGF_singleton {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.derivative (R := R) (cycleEGF {r} x) =
      PowerSeries.C x *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) := by
  rw [cycleEGF_singleton x r hr, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul,
    smul_eq_mul, mul_zero, add_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X,
    mul_one, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul, ← mul_assoc, ← map_mul]
  congr 2
  rw [Algebra.smul_def, Algebra.smul_def]
  have hfac : algebraMap ℚ R ((r.factorial : ℚ)⁻¹) * (r : R) =
      algebraMap ℚ R (((r - 1).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  calc
    algebraMap ℚ R ((r.factorial : ℚ)⁻¹) *
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) * (r : R)
      = x * ((algebraMap ℚ R ((r.factorial : ℚ)⁻¹) * (r : R)) *
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) := by ring
    _ = x * (algebraMap ℚ R (((r - 1).factorial : ℚ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) := by rw [hfac]

private theorem cycleEGF_finset {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (ℛ : Finset ℕ) (hℛ : ∀ r ∈ ℛ, 2 ≤ r) :
    cycleEGF (ℛ : Set ℕ) x =
      ∑ r ∈ ℛ, PowerSeries.C (((r.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
        PowerSeries.X ^ r := by
  ext n
  rw [cycleEGF, coeff_permExcedanceCycleEGF, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Finset.mem_coe, one_pow, mul_one]
  by_cases hn : n ∈ ℛ
  · rw [Finset.sum_eq_single n
      (fun r _ hrn => by rw [ite_eq_right (Ne.symm hrn), mul_zero])
      (fun h => (h hn).elim),
      ite_eq_left rfl, mul_one]
    congr 1
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∈ ℛ) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j) := by
      ext σ; simp [hn]
    rw [hfilt]
    exact sum_circularPerm_excedance x n (hℛ n hn)
  · have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∈ ℛ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro σ _ h; exact hn h.2
    have hR : ∑ r ∈ ℛ,
        (((r.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
          (if n = r then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [ite_eq_right (fun (h : n = r) => hn (h ▸ hr)), mul_zero]
    rw [hemp, Finset.sum_empty, smul_zero, hR]

private theorem cycleEGF_add_compl {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    cycleEGF S x + cycleEGF Sᶜ x = cycleEGF Set.univ x := by
  ext n
  rw [map_add, cycleEGF, cycleEGF, cycleEGF, coeff_permExcedanceCycleEGF,
    coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF, ← smul_add]
  congr 1
  simp only [Set.mem_compl_iff, Set.mem_univ, and_true, one_pow, mul_one]
  by_cases hn : n ∈ S
  · have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∈ S) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j) := by
      ext σ; simp [hn]
    have h2 : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∉ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro σ _ h; exact h.2 hn
    rw [h1, h2, Finset.sum_empty, add_zero]
  · have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∈ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro σ _ h; exact hn h.2
    have h2 : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ∉ S) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j) := by
      ext σ; simp [hn]
    rw [h1, h2, Finset.sum_empty, zero_add]

private theorem cycleEGF_Ioi_eq_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) :
    cycleEGF {l | r < l} x = cycleEGF Set.univ x - cycleEGF {l | l ≤ r} x := by
  have hadd := cycleEGF_add_compl x {l | l ≤ r}
  have hceq : cycleEGF {l | l ≤ r}ᶜ x = cycleEGF {l | r < l} x :=
    permExcedanceCycleEGF_congr (fun n σ => by simp) x 1
  rw [hceq] at hadd
  exact eq_sub_of_add_eq' hadd

private theorem derivative_cycleEGF_Ioi {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative (R := R) (cycleEGF {l | r < l} x) =
      PowerSeries.C x *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) := by
  rw [cycleEGF_Ioi_eq_sub, map_sub, (derivative_cycleEGF_univ x).1, derivative_cycleEGF_Iic x r hr]
  have hsum : ∑ n ∈ Finset.range r,
      PowerSeries.C (((n.factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n =
      1 + ∑ i ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C (((i.factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ) * PowerSeries.X ^ i := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h0 : PowerSeries.C ((((0 : ℕ).factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin 0), x ^ excedanceCount 0 σ) * (PowerSeries.X : PowerSeries R) ^ 0 =
        1 := by
      have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
      simp [Finset.univ_unique, he]
    rw [h0, add_comm]
    congr 1
    rw [Nat.add_sub_cancel]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro a _ b _ h; dsimp only at h; omega
    · intro i hi
      have h1 := (Finset.mem_Icc.mp hi).1
      have h2 := (Finset.mem_Icc.mp hi).2
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsum, mul_sub, mul_add, mul_one, Finset.mul_sum]
  have hC : PowerSeries.C (x - 1) + (1 : PowerSeries R) = PowerSeries.C x := by
    rw [map_sub, map_one]; ring
  have hCx : ∀ i : ℕ, PowerSeries.C x *
      (PowerSeries.C (((i.factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ) * PowerSeries.X ^ i) =
      PowerSeries.C (((i.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i := fun i => by
    rw [← mul_assoc, ← map_mul, mul_smul_comm]
  simp_rw [hCx]
  calc
    PowerSeries.C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - PowerSeries.C (x - 1) -
        (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i)
      = PowerSeries.C x * permExcedanceCycleEGF (fun _ _ => True) x 1 -
          (PowerSeries.C (x - 1) + 1) -
          ∑ i ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C (((i.factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i := by
        ring
    _ = PowerSeries.C x * permExcedanceCycleEGF (fun _ _ => True) x 1 -
          (PowerSeries.C x + ∑ i ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C (((i.factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) := by
        rw [hC]; ring

private theorem coeff_subst_C_mul_X_pow_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ r) (PowerSeries.exp R)) =
      if r ∣ n then (((n / r).factorial : ℚ)⁻¹) • a ^ (n / r) else 0 := by
  let G : PowerSeries R := PowerSeries.mk fun k =>
    if r ∣ k then (((k / r).factorial : ℚ)⁻¹) • a ^ (k / r) else 0
  have hG : G = PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ r) (PowerSeries.exp R) := by
    refine eq_subst_exp_of_derivative_eq (by simp [Nat.ne_of_gt hr]) ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [G]
    · rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
      ext m
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      have hmul : G * (PowerSeries.C a * ((r : PowerSeries R) * PowerSeries.X ^ (r - 1))) =
          PowerSeries.C ((r : R) * a) * (PowerSeries.X ^ (r - 1) * G) := by
        rw [← map_natCast PowerSeries.C, map_mul]; ring
      rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases hdiv : r ∣ m + 1
      · obtain ⟨k1, hk1⟩ := hdiv
        obtain ⟨k, rfl⟩ : ∃ k, k1 = k + 1 := ⟨k1 - 1, by
          cases k1 with
          | zero => simp at hk1
          | succ t => omega⟩
        have hk1d : m + 1 = r * k + r := by rw [hk1, mul_add, mul_one]
        have hge : r - 1 ≤ m := by omega
        have hsub : m - (r - 1) = r * k := by omega
        have hdivk : r ∣ r * k := dvd_mul_right r k
        have hdiv_eq1 : (m + 1) / r = k + 1 := by
          rw [hk1, Nat.mul_div_cancel_left _ (by omega)]
        have hdiv_eq2 : (r * k) / r = k := Nat.mul_div_cancel_left _ (by omega)
        rw [ite_eq_left ⟨k + 1, hk1⟩, ite_eq_left hge, hsub, PowerSeries.coeff_mk,
          ite_eq_left hdivk, hdiv_eq1, hdiv_eq2, pow_succ, Algebra.smul_def, Algebra.smul_def]
        have hfac : ((m : R) + 1) * algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) =
            (r : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) := by
          rw [show (m : R) + 1 = algebraMap ℚ R ((m : ℚ) + 1) by simp,
            show (r : R) = algebraMap ℚ R (r : ℚ) by simp, ← map_mul, ← map_mul]
          congr 1
          have hm1 : (m : ℚ) + 1 = (r : ℚ) * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast hk1
          rw [hm1, Nat.factorial_succ, Nat.cast_mul]
          have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1f : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp
        calc
          algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * (a ^ k * a) * ((m : R) + 1)
            = (((m : R) + 1) * algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹)) * (a ^ k * a) := by
              ring
          _ = ((r : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * (a ^ k * a) := by rw [hfac]
          _ = (r : R) * a * (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * a ^ k) := by ring
      · rw [ite_eq_right hdiv, zero_mul]
        by_cases hge : r - 1 ≤ m
        · rw [ite_eq_left hge, PowerSeries.coeff_mk]
          have hndiv : ¬ r ∣ m - (r - 1) := by
            intro ⟨t, ht⟩
            apply hdiv
            refine ⟨t + 1, by rw [mul_add, mul_one]; omega⟩
          rw [ite_eq_right hndiv, mul_zero]
        · rw [ite_eq_right hge, mul_zero]
  rw [← hG, PowerSeries.coeff_mk]

private theorem factorial_mul_pow_dvd (r k : ℕ) (hr : 1 ≤ r) :
    r.factorial ^ k * k.factorial ∣ (r * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    have hch := Nat.choose_mul_factorial_mul_factorial
      (n := r * k + r - 1) (k := r - 1) (by omega)
    rw [show r * k + r - 1 - (r - 1) = r * k by omega] at hch
    have hmul : (r * (k + 1)).factorial =
        (r * k + r - 1).choose (r - 1) * r.factorial * (k + 1) * (r * k).factorial := by
      have h1 : r * (k + 1) = (r * k + r - 1) + 1 := by rw [mul_add, mul_one]; omega
      have h2 : r = (r - 1) + 1 := by omega
      calc
        (r * (k + 1)).factorial = (r * (k + 1)) * (r * k + r - 1).factorial := by
          conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
        _ = (r * (k + 1)) * ((r * k + r - 1).choose (r - 1) * (r - 1).factorial *
              (r * k).factorial) := by rw [hch]
        _ = (r * k + r - 1).choose (r - 1) * (r * (r - 1).factorial) * (k + 1) *
              (r * k).factorial := by ring
        _ = (r * k + r - 1).choose (r - 1) * r.factorial * (k + 1) * (r * k).factorial := by
          conv_rhs => rw [h2, Nat.factorial_succ, ← h2]
    refine ⟨(r * k + r - 1).choose (r - 1) * q, ?_⟩
    rw [hmul, hq, pow_succ, Nat.factorial_succ]
    ring

/-! ### Section B: Combinatorial Recurrences (Theorems 10, 20, 30, 31) -/

/-- **Recurrence for permutations with cycle lengths at most r, by excedances.** Let $r \ge 2$.
An excedance of a permutation $\sigma$ is an $i$ with $\sigma(i) > i$. Let $A^{r-}_{n,m}$ be the
number of permutations of $\{1, \dots, n\}$ all of whose cycles have length at most $r$ and which
have exactly $m$ excedances, and let $C_{\ell,i}$ be the number of circular permutations of
$\ell$ objects (permutations with a single cycle through all points) with exactly $i$
excedances. Then for all natural numbers $m \le n$,
$$A^{r-}_{n+1,m} = \sum_{j=1}^{r-1} \binom{n}{j} \sum_{i=0}^{m} C_{j+1,i}\, A^{r-}_{n-j,m-i} +
A^{r-}_{n,m}.$$
A term with $j > n$ vanishes because $\binom{n}{j} = 0$; there $n - j$ is read as $0$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 10 (`jis-2025-25.5.7-thm-10`). -/
public theorem rMinusAssociatedStirlingEulerian_succ (r n m : ℕ)
    (hr : 2 ≤ r) (hm : m ≤ n) :
    rMinusAssociatedStirlingEulerian r (n + 1) m =
      ∑ j ∈ Finset.Icc 1 (r - 1), n.choose j *
          ∑ i ∈ Finset.range (m + 1),
            circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian r (n - j) (m - i) +
        rMinusAssociatedStirlingEulerian r n m := by
  classical
  have hpeel := sepFam_peel_step_weight (R := ℤ[X]) 0 (fun _ => {l | l ≤ r}) {l | l ≤ r}
    Polynomial.X (fun _ => 1) n
  have h1 : ∀ k, Finset.univ.filter (SepFam 1 (fun _ => {l | l ≤ r}) {l | l ≤ r} (k + 1)) =
      Finset.univ.filter (IsRMinusAssociatedCyclePerm r (k + 1)) := fun k => by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn]
    constructor
    · intro h i
      by_cases h0 : σ.SameCycle i 0
      · have hcard : Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle 0) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h1 => h0.symm.trans h1, fun h1 => h0.trans h1⟩
        rw [hcard]; exact h.2.1 0 (Nat.succ_pos 0)
      · refine h.2.2 i fun j hj => ?_
        rw [show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]; exact h0
    · intro h
      refine ⟨fun i j hi hj _ => Fin.ext (by omega), fun i _ => h i, fun i _ => h i⟩
  have h0 : ∀ k, Finset.univ.filter (SepFam 0 (fun _ => {l | l ≤ r}) {l | l ≤ r} k) =
      Finset.univ.filter (IsRMinusAssociatedCyclePerm r k) := fun k => by
    ext σ; simp [SepFam, isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn, AllCycleLengthsIn,
      firstPointsInDistinctCycles_zero]
  simp only [Nat.add_zero, mul_one, h1, h0] at hpeel
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff m) hpeel
  rw [coeff_sum_excedance_any] at hcoeff
  change (rMinusAssociatedStirlingEulerian r (n + 1) m : ℤ) = _ at hcoeff
  have hlin := map_sum (Polynomial.lcoeff ℤ m)
    (fun j => (n.choose j : ℤ[X]) *
      ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | l ≤ r} : Set ℕ)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
      ∑ τ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n - j)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)) (Finset.range (n + 1))
  simp only [Polynomial.lcoeff_apply] at hlin
  rw [hlin] at hcoeff
  have hterm : ∀ j : ℕ,
      ((n.choose j : ℤ[X]) *
        ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | l ≤ r} : Set ℕ)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
        ∑ τ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n - j)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)).coeff m =
      if j + 1 ≤ r then
        (n.choose j : ℤ) * ∑ i ∈ Finset.range (m + 1),
          (circularEulerian (j + 1) i : ℤ) *
            (rMinusAssociatedStirlingEulerian r (n - j) (m - i) : ℤ)
      else 0 := by
    intro j
    rw [Polynomial.coeff_natCast_mul]
    by_cases hjr : j + 1 ≤ r
    · rw [ite_eq_left hjr]
      congr 1
      have hfilt : Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | l ≤ r} : Set ℕ)) =
          Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            0 < j + 1 ∧ ∀ a b, c.SameCycle a b) := by
        ext c; simp [hjr]
      rw [hfilt, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_sum_excedance_any, coeff_sum_excedance_any]
      have hc : ((Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          0 < j + 1 ∧ ∀ a b, c.SameCycle a b)).filter
          (fun σ => excedanceCount (j + 1) σ = i)).card = circularEulerian (j + 1) i := by
        simp [circularEulerian, Finset.filter_filter]
      rw [hc]; rfl
    · rw [ite_eq_right hjr]
      have hemp : Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | l ≤ r} : Set ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c _ h; exact hjr h.2
      rw [hemp, Finset.sum_empty, zero_mul, Polynomial.coeff_zero, mul_zero]
  simp_rw [hterm] at hcoeff
  rw [Finset.sum_range_succ'] at hcoeff
  have hj0 : (if 0 + 1 ≤ r then (n.choose 0 : ℤ) * ∑ i ∈ Finset.range (m + 1),
      (circularEulerian (0 + 1) i : ℤ) *
        (rMinusAssociatedStirlingEulerian r (n - 0) (m - i) : ℤ) else 0) =
      (rMinusAssociatedStirlingEulerian r n m : ℤ) := by
    rw [ite_eq_left (by omega), Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [Finset.sum_eq_single 0
      (fun i _ hi0 => by
        have h0c : circularEulerian 1 i = 0 := by
          unfold circularEulerian
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro σ _ h
          have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
          rw [Subsingleton.elim σ 1, he] at h
          exact hi0 h.2.symm
        simp [h0c])
      (fun h => (h (Finset.mem_range.mpr (Nat.succ_pos m))).elim)]
    simp [circularEulerian_small.2.1]
  rw [hj0] at hcoeff
  have hsum_eq :
      (∑ k ∈ Finset.range n, if k + 1 + 1 ≤ r then (n.choose (k + 1) : ℤ) *
          ∑ i ∈ Finset.range (m + 1), (circularEulerian (k + 1 + 1) i : ℤ) *
            (rMinusAssociatedStirlingEulerian r (n - (k + 1)) (m - i) : ℤ) else 0) =
      ∑ j ∈ Finset.Icc 1 (r - 1), (n.choose j : ℤ) *
        ∑ i ∈ Finset.range (m + 1), (circularEulerian (j + 1) i : ℤ) *
          (rMinusAssociatedStirlingEulerian r (n - j) (m - i) : ℤ) := by
    let F : ℕ → ℤ := fun j => (n.choose j : ℤ) * ∑ i ∈ Finset.range (m + 1),
      (circularEulerian (j + 1) i : ℤ) * (rMinusAssociatedStirlingEulerian r (n - j) (m - i) : ℤ)
    change ∑ k ∈ Finset.range n, (if k + 1 + 1 ≤ r then F (k + 1) else 0) =
      ∑ j ∈ Finset.Icc 1 (r - 1), F j
    have h1 : ∑ k ∈ Finset.range n, (if k + 1 + 1 ≤ r then F (k + 1) else 0) =
        ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j + 1 ≤ r), F j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkr, hle⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hkr; omega⟩, hle⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro j hj
        obtain ⟨hjI, hle⟩ := Finset.mem_filter.mp hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hjI
        exact ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
          by dsimp only; omega⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hjI, hle⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1, by omega⟩
    · intro j hj
      obtain ⟨hjI, hnot⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hjI
      have hgt : n < j := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, by omega⟩)
      simp [F, Nat.choose_eq_zero_of_lt hgt]
  rw [hsum_eq] at hcoeff
  have _ := hm
  exact_mod_cast hcoeff

/-- **Recurrence for $r$-cycle Stirling Eulerian numbers.** An excedance of a permutation
$\sigma$ of $\{0, \dots, N-1\}$ is an index $i$ with $\sigma(i) > i$. Let $A^{(r)}_{N,M}$ be the
number of permutations of $\{0, \dots, N-1\}$ with exactly $M$ excedances all of whose cycles,
fixed points included, have exactly $r$ elements, and let $C_{r,k}$ be the number of permutations
of $\{0, \dots, r-1\}$ with exactly $k$ excedances that consist of a single cycle through all $r$
points. Then for all natural numbers $r$, $n$, $m$ with $r \ge 2$ and $m \le n$,
$$A^{(r)}_{n+1,m} = \binom{n}{r-1} \sum_{k=1}^{m} C_{r,k}\, A^{(r)}_{n-(r-1),\,m-k},$$
where $n - (r-1)$ is truncated subtraction, equal to $0$ when $n < r - 1$ (harmless, since then
$\binom{n}{r-1} = 0$).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 20 (`jis-2025-25.5.7-thm-20`). -/
public theorem rCycleStirlingEulerian_succ (r n m : ℕ) (hr : 2 ≤ r) (hm : m ≤ n) :
    rCycleStirlingEulerian r (n + 1) m =
      n.choose (r - 1) * ∑ k ∈ Finset.Icc 1 m,
        circularEulerian r k * rCycleStirlingEulerian r (n - (r - 1)) (m - k) := by
  classical
  have hpeel := sepFam_peel_step_weight (R := ℤ[X]) 0 (fun _ => {r}) {r} Polynomial.X (fun _ => 1) n
  have h1 : ∀ k, Finset.univ.filter (SepFam 1 (fun _ => {r}) {r} (k + 1)) =
      Finset.univ.filter (IsRCyclePerm r (k + 1)) := fun k => by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isRCyclePerm_iff_allCycleLengthsIn]
    constructor
    · intro h i
      by_cases h0 : σ.SameCycle i 0
      · have hcard : Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle 0) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h1 => h0.symm.trans h1, fun h1 => h0.trans h1⟩
        rw [hcard]; exact h.2.1 0 (Nat.succ_pos 0)
      · refine h.2.2 i fun j hj => ?_
        rw [show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]; exact h0
    · intro h
      refine ⟨fun i j hi hj _ => Fin.ext (by omega), fun i _ => h i, fun i _ => h i⟩
  have h0 : ∀ k, Finset.univ.filter (SepFam 0 (fun _ => {r}) {r} k) =
      Finset.univ.filter (IsRCyclePerm r k) := fun k => by
    ext σ; simp [SepFam, isRCyclePerm_iff_allCycleLengthsIn, AllCycleLengthsIn,
      firstPointsInDistinctCycles_zero]
  simp only [Nat.add_zero, mul_one, h1, h0] at hpeel
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff m) hpeel
  rw [coeff_sum_excedance_any] at hcoeff
  change (rCycleStirlingEulerian r (n + 1) m : ℤ) = _ at hcoeff
  have hlin := map_sum (Polynomial.lcoeff ℤ m)
    (fun j => (n.choose j : ℤ[X]) *
      ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({r} : Set ℕ)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
      ∑ τ ∈ Finset.univ.filter (IsRCyclePerm r (n - j)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)) (Finset.range (n + 1))
  simp only [Polynomial.lcoeff_apply] at hlin
  rw [hlin] at hcoeff
  have hterm : ∀ j : ℕ,
      ((n.choose j : ℤ[X]) *
        ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({r} : Set ℕ)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
        ∑ τ ∈ Finset.univ.filter (IsRCyclePerm r (n - j)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)).coeff m =
      if j = r - 1 then
        (n.choose (r - 1) : ℤ) * ∑ k ∈ Finset.Icc 1 m,
          (circularEulerian r k : ℤ) *
            (rCycleStirlingEulerian r (n - (r - 1)) (m - k) : ℤ)
      else 0 := by
    intro j
    rw [Polynomial.coeff_natCast_mul]
    by_cases hj : j = r - 1
    · subst hj
      rw [ite_eq_left rfl]
      congr 1
      have hj1 : r - 1 + 1 = r := by omega
      have hfilt : Finset.univ.filter (fun c : Equiv.Perm (Fin (r - 1 + 1)) =>
          (0 < r - 1 + 1 ∧ ∀ a b, c.SameCycle a b) ∧ r - 1 + 1 ∈ ({r} : Set ℕ)) =
          Finset.univ.filter (fun c : Equiv.Perm (Fin (r - 1 + 1)) =>
            0 < r - 1 + 1 ∧ ∀ a b, c.SameCycle a b) := by
        ext c; simp [hj1]
      rw [hfilt, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hinner : ∀ k,
          (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (r - 1 + 1)) =>
              0 < r - 1 + 1 ∧ ∀ a b, c.SameCycle a b),
            (Polynomial.X : ℤ[X]) ^ excedanceCount (r - 1 + 1) c).coeff k *
          (∑ τ ∈ Finset.univ.filter (IsRCyclePerm r (n - (r - 1))),
            (Polynomial.X : ℤ[X]) ^ excedanceCount (n - (r - 1)) τ).coeff (m - k) =
          (circularEulerian r k : ℤ) * (rCycleStirlingEulerian r (n - (r - 1)) (m - k) : ℤ) := by
        intro k
        rw [coeff_sum_excedance_any, coeff_sum_excedance_any]
        have hc : ((Finset.univ.filter (fun c : Equiv.Perm (Fin (r - 1 + 1)) =>
            0 < r - 1 + 1 ∧ ∀ a b, c.SameCycle a b)).filter
            (fun σ => excedanceCount (r - 1 + 1) σ = k)).card = circularEulerian r k := by
          rw [← hj1]; simp [circularEulerian, Finset.filter_filter]
        rw [hc]; rfl
      simp_rw [hinner]
      rw [Finset.sum_range_succ']
      simp only [circularEulerian_zero_of_two_le hr, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro _ _; rfl
    · rw [ite_eq_right hj]
      have hemp : Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({r} : Set ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c _ h
        have : j + 1 = r := h.2
        exact hj (by omega)
      rw [hemp, Finset.sum_empty, zero_mul, Polynomial.coeff_zero, mul_zero]
  simp_rw [hterm] at hcoeff
  by_cases hnr : r - 1 ≤ n
  · rw [Finset.sum_eq_single (r - 1)
      (fun j _ hj => ite_eq_right hj)
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim),
      ite_eq_left rfl] at hcoeff
    have _ := hm
    exact_mod_cast hcoeff
  · have hsum0 : ∑ j ∈ Finset.range (n + 1),
        (if j = r - 1 then (n.choose (r - 1) : ℤ) * ∑ k ∈ Finset.Icc 1 m,
          (circularEulerian r k : ℤ) * (rCycleStirlingEulerian r (n - (r - 1)) (m - k) : ℤ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        exact ite_eq_right (by omega)
    rw [hsum0] at hcoeff
    have hch0 : n.choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, zero_mul]
    have _ := hm
    exact_mod_cast hcoeff

/-- **Convolution recurrence for the $r$-associated Stirling Eulerian numbers.** For natural
numbers $r$, $n$, $m$ let $A^r_{n,m}$ be the number of permutations $\sigma$ of
$\{0, \dots, n-1\}$ with exactly $m$ excedances (points $i$ with $\sigma(i) > i$) all of whose
cycles (fixed points counted as cycles of length one) have length greater than $r$, and for
natural numbers $a$, $b$ let $C_{a,b}$ be the circular Eulerian number, the number of
permutations of $\{0, \dots, a-1\}$, $a \ge 1$, that consist of a single cycle through all
points and have exactly $b$ excedances ($C_{0,b} = 0$). If $r \ge 1$, $m \le n$ and
$n \ge r + 1$, then
$$A^r_{n+1,m} = \sum_{j=r}^{n} \binom{n}{j} \sum_{i=1}^{m} C_{j+1,i} A^r_{n-j,m-i}.$$

The hypothesis $r \ge 1$ is needed: for $r = 0$, $n = 1$, $m = 0$ the left side is
$A^0_{2,0} = 1$ (the identity) while the right side is $0$, every inner sum over $1 \le i \le 0$
being empty.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 31 (`jis-2025-25.5.7-thm-31`). -/
public theorem rAssociatedStirlingEulerian_succ (r n m : ℕ) (hr : 1 ≤ r)
    (hm : m ≤ n) (hn : r + 1 ≤ n) :
    rAssociatedStirlingEulerian r (n + 1) m =
      ∑ j ∈ Finset.Icc r n, n.choose j *
        ∑ i ∈ Finset.Icc 1 m,
          circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i) := by
  classical
  have hpeel := sepFam_peel_step_weight (R := ℤ[X]) 0 (fun _ => {l | r < l}) {l | r < l}
    Polynomial.X (fun _ => 1) n
  have h1 : ∀ k, Finset.univ.filter (SepFam 1 (fun _ => {l | r < l}) {l | r < l} (k + 1)) =
      Finset.univ.filter (IsRAssociatedCyclePerm r (k + 1)) := fun k => by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isRAssociatedCyclePerm_iff_allCycleLengthsIn]
    constructor
    · intro h i
      by_cases h0 : σ.SameCycle i 0
      · have hcard : Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle 0) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h1 => h0.symm.trans h1, fun h1 => h0.trans h1⟩
        rw [hcard]; exact h.2.1 0 (Nat.succ_pos 0)
      · refine h.2.2 i fun j hj => ?_
        rw [show j = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]; exact h0
    · intro h
      refine ⟨fun i j hi hj _ => Fin.ext (by omega), fun i _ => h i, fun i _ => h i⟩
  have h0 : ∀ k, Finset.univ.filter (SepFam 0 (fun _ => {l | r < l}) {l | r < l} k) =
      Finset.univ.filter (IsRAssociatedCyclePerm r k) := fun k => by
    ext σ; simp [SepFam, isRAssociatedCyclePerm_iff_allCycleLengthsIn, AllCycleLengthsIn,
      firstPointsInDistinctCycles_zero]
  simp only [Nat.add_zero, mul_one, h1, h0] at hpeel
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff m) hpeel
  rw [coeff_sum_excedance_any] at hcoeff
  change (rAssociatedStirlingEulerian r (n + 1) m : ℤ) = _ at hcoeff
  have hlin := map_sum (Polynomial.lcoeff ℤ m)
    (fun j => (n.choose j : ℤ[X]) *
      ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | r < l} : Set ℕ)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
      ∑ τ ∈ Finset.univ.filter (IsRAssociatedCyclePerm r (n - j)),
        (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)) (Finset.range (n + 1))
  simp only [Polynomial.lcoeff_apply] at hlin
  rw [hlin] at hcoeff
  have hterm : ∀ j : ℕ,
      ((n.choose j : ℤ[X]) *
        ((∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | r < l} : Set ℕ)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c) *
        ∑ τ ∈ Finset.univ.filter (IsRAssociatedCyclePerm r (n - j)),
          (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ)).coeff m =
      if r ≤ j then
        (n.choose j : ℤ) * ∑ i ∈ Finset.Icc 1 m,
          (circularEulerian (j + 1) i : ℤ) *
            (rAssociatedStirlingEulerian r (n - j) (m - i) : ℤ)
      else 0 := by
    intro j
    rw [Polynomial.coeff_natCast_mul]
    by_cases hjr : r ≤ j
    · rw [ite_eq_left hjr]
      congr 1
      have hfilt : Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | r < l} : Set ℕ)) =
          Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            0 < j + 1 ∧ ∀ a b, c.SameCycle a b) := by
        ext c; simp [show r < j + 1 by omega]
      rw [hfilt, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hinner : ∀ i,
          (∑ c ∈ Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
              0 < j + 1 ∧ ∀ a b, c.SameCycle a b),
            (Polynomial.X : ℤ[X]) ^ excedanceCount (j + 1) c).coeff i *
          (∑ τ ∈ Finset.univ.filter (IsRAssociatedCyclePerm r (n - j)),
            (Polynomial.X : ℤ[X]) ^ excedanceCount (n - j) τ).coeff (m - i) =
          (circularEulerian (j + 1) i : ℤ) *
            (rAssociatedStirlingEulerian r (n - j) (m - i) : ℤ) := by
        intro i
        rw [coeff_sum_excedance_any, coeff_sum_excedance_any]
        have hc : ((Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
            0 < j + 1 ∧ ∀ a b, c.SameCycle a b)).filter
            (fun σ => excedanceCount (j + 1) σ = i)).card = circularEulerian (j + 1) i := by
          simp [circularEulerian, Finset.filter_filter]
        rw [hc]; rfl
      simp_rw [hinner]
      rw [Finset.sum_range_succ']
      simp only [circularEulerian_zero_of_two_le (by omega : 2 ≤ j + 1), Nat.cast_zero, zero_mul,
        add_zero]
      refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
      · intro a _ b _ h; dsimp only at h; omega
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro _ _; rfl
    · rw [ite_eq_right hjr]
      have hemp : Finset.univ.filter (fun c : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, c.SameCycle a b) ∧ j + 1 ∈ ({l | r < l} : Set ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c _ h
        have : r < j + 1 := h.2
        exact hjr (by omega)
      rw [hemp, Finset.sum_empty, zero_mul, Polynomial.coeff_zero, mul_zero]
  simp_rw [hterm] at hcoeff
  rw [← Finset.sum_filter] at hcoeff
  have hfiltI : (Finset.range (n + 1)).filter (fun j => r ≤ j) = Finset.Icc r n := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfiltI] at hcoeff
  have _ := hm; have _ := hn
  exact_mod_cast hcoeff

/-- **Recurrence for the $r$-associated Stirling Eulerian numbers.** For natural numbers $r$, $n$,
$m$ let $A^r_{n,m}$ be the number of permutations $\sigma$ of $\{0, \dots, n-1\}$ with exactly
$m$ excedances (points $i$ with $\sigma(i) > i$) all of whose cycles (fixed points counted as
cycles of length one) have length greater than $r$, and for natural numbers $a$, $b$ let
$C_{a,b}$ be the circular Eulerian number, the number of permutations of $\{0, \dots, a-1\}$,
$a \ge 1$, that consist of a single cycle through all points and have exactly $b$ excedances
($C_{0,b} = 0$). If $m \le n$ and $n \ge r + 1$, then
$$A^r_{n,m} = m A^r_{n-1,m} + (n-m) A^r_{n-1,m-1} +
\binom{n-1}{r} \sum_{s=0}^{m} C_{r+1,s} A^r_{n-r-1,m-s},$$
where the term $(n-m) A^r_{n-1,m-1}$ is read as $0$ when $m = 0$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 30 (`jis-2025-25.5.7-thm-30`). -/
public theorem rAssociatedStirlingEulerian_recurrence (r n m : ℕ)
    (hm : m ≤ n) (hn : r + 1 ≤ n) :
    rAssociatedStirlingEulerian r n m =
      m * rAssociatedStirlingEulerian r (n - 1) m +
        (if m = 0 then 0 else (n - m) * rAssociatedStirlingEulerian r (n - 1) (m - 1)) +
        (n - 1).choose r *
          ∑ s ∈ Finset.range (m + 1),
            circularEulerian (r + 1) s * rAssociatedStirlingEulerian r (n - r - 1) (m - s) := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hrN : r ≤ N := by omega
  let Aset : Finset (Equiv.Perm (Fin (N + 1))) :=
    (Finset.univ.filter (IsRAssociatedCyclePerm r (N + 1))).filter
      (fun σ => excedanceCount (N + 1) σ = m)
  change Aset.card = _
  -- Partition `Aset` into `A_gt` (cycle of `Fin.last N` has size `> r + 1`) and `A_eq` (`= r + 1`).
  let isEq : Equiv.Perm (Fin (N + 1)) → Prop :=
    fun σ => (Finset.univ.filter (σ.SameCycle (Fin.last N))).card = r + 1
  have hpart : Aset.card = (Aset.filter (fun σ => ¬ isEq σ)).card + (Aset.filter isEq).card :=
    (Finset.card_filter_add_card_filter_not isEq).symm.trans (add_comm _ _)
  rw [hpart]
  -- Prove Part 1 (`A_gt`) via `Fin.last N` insertion and Part 2 (`A_eq`) via peeling `Fin.last N`.
  congr 1
  · -- Part 1: `(Aset.filter (¬ isEq)).card = m * A^r_{N, m} + (if m = 0 then 0 else ...)`
    -- Define the lift `ins (τ : Perm (Fin N)) (a : Fin N) : Perm (Fin (N + 1))`
    -- inserting `Fin.last N` right after `a` in `a`'s cycle:
    -- `liftN τ * swap (castSucc a) (last N)`.
    let liftN : Equiv.Perm (Fin N) → Equiv.Perm (Fin (N + 1)) := fun τ =>
      { toFun := fun i => if h : i.val < N then (τ ⟨i.val, h⟩).castSucc else Fin.last N
        invFun := fun i => if h : i.val < N then (τ.symm ⟨i.val, h⟩).castSucc else Fin.last N
        left_inv := fun i => by
          by_cases h : i.val < N
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, (τ ⟨i.val, h⟩).isLt, Fin.eta,
              Equiv.symm_apply_apply]
            exact Fin.ext rfl
          · have hi : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hi]
        right_inv := fun i => by
          by_cases h : i.val < N
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, (τ.symm ⟨i.val, h⟩).isLt, Fin.eta,
              Equiv.apply_symm_apply]
            exact Fin.ext rfl
          · have hi : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hi] }
    let ins : Equiv.Perm (Fin N) × Fin N → Equiv.Perm (Fin (N + 1)) := fun p =>
      liftN p.1 * Equiv.swap p.2.castSucc (Fin.last N)
    have hins_cast : ∀ (τ : Equiv.Perm (Fin N)) (a i : Fin N),
        ins (τ, a) i.castSucc = if i = a then Fin.last N else (τ i).castSucc := by
      intro τ a i
      dsimp only [ins, Equiv.Perm.mul_apply]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_left rfl, Equiv.swap_apply_left]
        simp [liftN]
      · rw [ite_eq_right hia, Equiv.swap_apply_of_ne_of_ne (fun h => hia (Fin.castSucc_inj.mp h))
          (Fin.castSucc_ne_last i)]
        simp [liftN, i.isLt]
    have hins_last : ∀ (τ : Equiv.Perm (Fin N)) (a : Fin N),
        ins (τ, a) (Fin.last N) = (τ a).castSucc := by
      intro τ a
      dsimp only [ins, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_right]
      simp [liftN, a.isLt]
    have hins_inj : Function.Injective ins := by
      intro ⟨τ1, a1⟩ ⟨τ2, a2⟩ h
      have ha : a1 = a2 := by
        have h1 := congrArg (fun σ : Equiv.Perm (Fin (N + 1)) => σ a1.castSucc) h
        rw [hins_cast, ite_eq_left rfl, hins_cast] at h1
        by_contra hne
        rw [ite_eq_right hne] at h1
        exact Fin.castSucc_ne_last _ h1.symm
      subst ha
      refine Prod.ext (Equiv.ext fun i => ?_) rfl
      by_cases hia : i = a1
      · subst hia
        have hL := congrArg (fun σ : Equiv.Perm (Fin (N + 1)) => σ (Fin.last N)) h
        rw [hins_last, hins_last] at hL
        exact Fin.castSucc_inj.mp hL
      · have hi := congrArg (fun σ : Equiv.Perm (Fin (N + 1)) => σ i.castSucc) h
        rw [hins_cast, hins_cast, ite_eq_right hia, ite_eq_right hia] at hi
        exact Fin.castSucc_inj.mp hi
    -- Characterize cycle sizes of `ins (τ, a)`: `last N` is in the cycle of `a.castSucc`,
    -- increasing that cycle's size by 1, while all other cycles have unchanged size.
    have hins_sameCycle : ∀ (τ : Equiv.Perm (Fin N)) (a x y : Fin N),
        (ins (τ, a)).SameCycle x.castSucc y.castSucc ↔ τ.SameCycle x y := by
      intro τ a x y
      -- Use induction on orbits via invariance of `S := {i : Fin (N + 1) | ...}`.
      have hstep : ∀ i : Fin N, (ins (τ, a)).SameCycle i.castSucc (τ i).castSucc := fun i => by
        by_cases hia : i = a
        · subst hia
          have h1 : (ins (τ, i)).SameCycle i.castSucc (Fin.last N) :=
            ⟨1, by simp [hins_cast]⟩
          have h2 : (ins (τ, i)).SameCycle (Fin.last N) (τ i).castSucc :=
            ⟨1, by simp [hins_last]⟩
          exact h1.trans h2
        · exact ⟨1, by simp [hins_cast, hia]⟩
      constructor
      · intro hsc
        -- The relation `R u v` defined by `τ.SameCycle (proj u) (proj v)` where `proj (last) = a`
        -- is preserved by `ins (τ, a)` and its inverse!
        let proj : Fin (N + 1) → Fin N := fun u =>
          if h : u.val < N then ⟨u.val, h⟩ else a
        have hproj_step : ∀ u : Fin (N + 1), τ.SameCycle (proj u) (proj (ins (τ, a) u)) := by
          intro u
          refine Fin.lastCases ?_ (fun i => ?_) u
          · rw [hins_last]
            have h1 : proj (Fin.last N) = a := by simp [proj]
            have h2 : proj (τ a).castSucc = τ a := by simp [proj, (τ a).isLt]
            rw [h1, h2]
            exact ⟨1, rfl⟩
          · rw [hins_cast]
            have h1 : proj i.castSucc = i := by simp [proj, i.isLt]
            rw [h1]
            by_cases hia : i = a
            · subst hia
              have h2 : proj (Fin.last N) = i := by simp [proj]
              rw [ite_eq_left rfl, h2]
            · rw [ite_eq_right hia]
              have h2 : proj (τ i).castSucc = τ i := by simp [proj, (τ i).isLt]
              rw [h2]; exact ⟨1, rfl⟩
        have hproj_zpow : ∀ (k : ℤ) (u : Fin (N + 1)),
            τ.SameCycle (proj u) (proj (((ins (τ, a)) ^ k) u)) := by
          intro k
          refine Int.induction_on k ?_ ?_ ?_
          · intro u
            simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
            exact Equiv.Perm.SameCycle.rfl
          · intro k ih u
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            exact (ih u).trans (hproj_step _)
          · intro k ih u
            rw [show (-(k : ℤ) - 1) = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            have hinv : τ.SameCycle (proj (((ins (τ, a))⁻¹) (((ins (τ, a)) ^ (-k : ℤ)) u)))
                (proj (((ins (τ, a)) ^ (-k : ℤ)) u)) := by
              have hs := hproj_step (((ins (τ, a))⁻¹) (((ins (τ, a)) ^ (-k : ℤ)) u))
              have hfix : ins (τ, a) ((ins (τ, a))⁻¹ (((ins (τ, a)) ^ (-k : ℤ)) u)) =
                  ((ins (τ, a)) ^ (-k : ℤ)) u := by
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
              rwa [hfix] at hs
            exact (ih u).trans hinv.symm
        obtain ⟨k, hk⟩ := hsc
        have := hproj_zpow k x.castSucc
        rw [hk] at this
        simpa [proj, x.isLt, y.isLt] using this
      · rintro ⟨k, rfl⟩
        refine Int.induction_on k ?_ ?_ ?_
        · simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
          exact Equiv.Perm.SameCycle.rfl
        · intro k ih
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          exact ih.trans (hstep _)
        · intro k ih
          rw [show (-(k : ℤ) - 1) = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hprev := hstep ((τ⁻¹) ((τ ^ (-k : ℤ)) x))
          have hτinv : τ ((τ⁻¹) ((τ ^ (-k : ℤ)) x)) = (τ ^ (-k : ℤ)) x := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
          rw [hτinv] at hprev
          exact ih.trans hprev.symm
    have hins_sc_last : ∀ (τ : Equiv.Perm (Fin N)) (a x : Fin N),
        (ins (τ, a)).SameCycle (Fin.last N) x.castSucc ↔ τ.SameCycle a x := by
      intro τ a x
      have haL : (ins (τ, a)).SameCycle a.castSucc (Fin.last N) :=
        ⟨1, by simp [hins_cast]⟩
      exact ⟨fun h => (hins_sameCycle τ a a x).mp (haL.trans h),
        fun h => haL.symm.trans ((hins_sameCycle τ a a x).mpr h)⟩
    have hins_card_last : ∀ (τ : Equiv.Perm (Fin N)) (a : Fin N),
        (Finset.univ.filter ((ins (τ, a)).SameCycle (Fin.last N))).card =
          (Finset.univ.filter (τ.SameCycle a)).card + 1 := by
      intro τ a
      have hmemL : Fin.last N ∈ Finset.univ.filter ((ins (τ, a)).SameCycle (Fin.last N)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
      rw [← Finset.card_erase_add_one hmemL]
      congr 1
      refine Finset.card_bij (fun u hu => ⟨u.val, by
        have hne : u ≠ Fin.last N := (Finset.mem_erase.mp hu).1
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
          (fun h => hne (Fin.ext h))⟩) ?_ ?_ ?_
      · intro u hu
        have hsc := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        have hne : u ≠ Fin.last N := (Finset.mem_erase.mp hu).1
        let i : Fin N := ⟨u.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
          (fun h => hne (Fin.ext h))⟩
        have hui : u = i.castSucc := Fin.ext rfl
        rw [hui, hins_sc_last] at hsc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
      · intro u1 _ u2 _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
      · intro i hi
        refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hins_sc_last τ a i).mpr (Finset.mem_filter.mp hi).2⟩⟩, Fin.ext rfl⟩
    have hins_card_other : ∀ (τ : Equiv.Perm (Fin N)) (a i : Fin N), ¬ τ.SameCycle a i →
        (Finset.univ.filter ((ins (τ, a)).SameCycle i.castSucc)).card =
          (Finset.univ.filter (τ.SameCycle i)).card := by
      intro τ a i hnot
      refine Finset.card_bij (fun u hu => ⟨u.val, by
        have hsc := (Finset.mem_filter.mp hu).2
        have hne : u ≠ Fin.last N := fun h => by
          rw [h] at hsc
          exact hnot ((hins_sc_last τ a i).mp hsc.symm)
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
          (fun h => hne (Fin.ext h))⟩) ?_ ?_ ?_
      · intro u hu
        have hsc := (Finset.mem_filter.mp hu).2
        have hne : u ≠ Fin.last N := fun h => by
          rw [h] at hsc; exact hnot ((hins_sc_last τ a i).mp hsc.symm)
        let j : Fin N := ⟨u.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
          (fun h => hne (Fin.ext h))⟩
        have huj : u = j.castSucc := Fin.ext rfl
        rw [huj, hins_sameCycle] at hsc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
      · intro u1 _ u2 _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
      · intro j hj
        refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hins_sameCycle τ a i j).mpr (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
    have hins_rAssoc : ∀ (τ : Equiv.Perm (Fin N)) (a : Fin N),
        IsRAssociatedCyclePerm r N τ →
          IsRAssociatedCyclePerm r (N + 1) (ins (τ, a)) ∧ ¬ isEq (ins (τ, a)) := by
      intro τ a hτ
      rw [isRAssociatedCyclePerm_iff_allCycleLengthsIn] at hτ ⊢
      have hL := hτ a
      change r < (Finset.univ.filter (τ.SameCycle a)).card at hL
      have hcardL := hins_card_last τ a
      refine ⟨fun u => ?_, by change (Finset.univ.filter _).card ≠ r + 1; omega⟩
      refine Fin.lastCases ?_ (fun i => ?_) u
      · change r < (Finset.univ.filter _).card; omega
      · by_cases hsc : τ.SameCycle a i
        · have hsc' := (hins_sc_last τ a i).mpr hsc
          have heq : Finset.univ.filter ((ins (τ, a)).SameCycle i.castSucc) =
              Finset.univ.filter ((ins (τ, a)).SameCycle (Fin.last N)) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hsc'.trans h, fun h => hsc'.symm.trans h⟩
          change r < (Finset.univ.filter _).card
          rw [heq]; omega
        · change r < (Finset.univ.filter _).card
          rw [hins_card_other τ a i hsc]
          exact hτ i
    have hins_exc : ∀ (τ : Equiv.Perm (Fin N)) (a : Fin N),
        excedanceCount (N + 1) (ins (τ, a)) =
          excedanceCount N τ + (if a < τ a then 0 else 1) := by
      intro τ a
      rw [excedanceCount_eq_sum, excedanceCount_eq_sum, Fin.sum_univ_castSucc]
      have hlast0 : (if Fin.last N < ins (τ, a) (Fin.last N) then 1 else 0) = 0 := by
        rw [ite_eq_right (not_lt.mpr (Fin.le_last _))]
      rw [hlast0, add_zero]
      have hsplit : ∀ f : Fin N → ℕ,
          ∑ i : Fin N, f i = f a + ∑ i ∈ Finset.univ.erase a, f i := fun f =>
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
      rw [hsplit (fun i => if i.castSucc < ins (τ, a) i.castSucc then 1 else 0),
        hsplit (fun i => if i < τ i then 1 else 0)]
      have hrest : ∑ i ∈ Finset.univ.erase a,
          (if i.castSucc < ins (τ, a) i.castSucc then 1 else 0) =
          ∑ i ∈ Finset.univ.erase a, (if i < τ i then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rw [hins_cast, ite_eq_right hia]
        simp [Fin.castSucc_lt_castSucc_iff]
      rw [hrest, hins_cast, ite_eq_left rfl, ite_eq_left (Fin.castSucc_lt_last a)]
      by_cases hlt : a < τ a
      · simp [hlt]
      · simp [hlt]; omega
    -- Now characterize the image of `ins` on `B1 ∪ B2`:
    let B1 : Finset (Equiv.Perm (Fin N) × Fin N) :=
      Finset.univ.filter (fun p => IsRAssociatedCyclePerm r N p.1 ∧
        excedanceCount N p.1 = m ∧ p.2 < p.1 p.2)
    let B2 : Finset (Equiv.Perm (Fin N) × Fin N) :=
      Finset.univ.filter (fun p => IsRAssociatedCyclePerm r N p.1 ∧
        m ≠ 0 ∧ excedanceCount N p.1 = m - 1 ∧ ¬ p.2 < p.1 p.2)
    have hdisj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.2.2.2 (Finset.mem_filter.mp hp1).2.2.2
    have hcard_B1 : B1.card = m * rAssociatedStirlingEulerian r N m := by
      have hfib : B1.card = ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
          (fun τ => excedanceCount N τ = m),
          (Finset.univ.filter (fun a : Fin N => a < τ a)).card := by
        rw [show B1 = (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
            IsRAssociatedCyclePerm r N τ ∧ excedanceCount N τ = m)).biUnion
            (fun τ => (Finset.univ.filter (fun a : Fin N => a < τ a)).map
              ⟨fun a => (τ, a), fun a b h => (Prod.mk.inj h).2⟩) by
          ext ⟨τ, a⟩
          simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨τ, ⟨h1, h2⟩, a, h3, rfl⟩,
            by rintro ⟨τ', ⟨h1, h2⟩, a', h3, h4⟩; cases h4; exact ⟨h1, h2, h3⟩⟩]
        rw [Finset.card_biUnion]
        · rw [Finset.filter_filter]
          refine Finset.sum_congr rfl fun τ _ => Finset.card_map _
        · intro τ1 _ τ2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨a1, _, rfl⟩ := Finset.mem_map.mp hp1
          obtain ⟨a2, _, h2⟩ := Finset.mem_map.mp hp2
          exact hne (Prod.mk.inj h2).1.symm
      rw [hfib]
      have hcongr : ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
          (fun τ => excedanceCount N τ = m), (Finset.univ.filter (fun a : Fin N => a < τ a)).card =
          ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
            (fun τ => excedanceCount N τ = m), m :=
        Finset.sum_congr rfl fun τ hτ => (Finset.mem_filter.mp hτ).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    have hcard_B2 : B2.card =
        if m = 0 then 0 else (N + 1 - m) * rAssociatedStirlingEulerian r N (m - 1) := by
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0]
        have hemp : B2 = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p _ h; exact h.2.1 hm0
        rw [hemp, Finset.card_empty]
      · rw [ite_eq_right hm0]
        have hfib : B2.card = ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
            (fun τ => excedanceCount N τ = m - 1),
            (Finset.univ.filter (fun a : Fin N => ¬ a < τ a)).card := by
          rw [show B2 = (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
              IsRAssociatedCyclePerm r N τ ∧ excedanceCount N τ = m - 1)).biUnion
              (fun τ => (Finset.univ.filter (fun a : Fin N => ¬ a < τ a)).map
                ⟨fun a => (τ, a), fun a b h => (Prod.mk.inj h).2⟩) by
            ext ⟨τ, a⟩
            simp only [B2, true_and, Finset.mem_filter, Finset.mem_univ, Finset.mem_biUnion,
              Finset.mem_map]
            exact ⟨fun ⟨h1, _, h2, h3⟩ => ⟨τ, ⟨h1, h2⟩, a, h3, rfl⟩,
              by rintro ⟨τ', ⟨h1, h2⟩, a', h3, h4⟩; cases h4; exact ⟨h1, hm0, h2, h3⟩⟩]
          rw [Finset.card_biUnion]
          · rw [Finset.filter_filter]
            refine Finset.sum_congr rfl fun τ _ => Finset.card_map _
          · intro τ1 _ τ2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨a1, _, rfl⟩ := Finset.mem_map.mp hp1
            obtain ⟨a2, _, h2⟩ := Finset.mem_map.mp hp2
            exact hne (Prod.mk.inj h2).1.symm
        rw [hfib]
        have hcongr : ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
            (fun τ => excedanceCount N τ = m - 1),
            (Finset.univ.filter (fun a : Fin N => ¬ a < τ a)).card =
            ∑ τ ∈ (Finset.univ.filter (IsRAssociatedCyclePerm r N)).filter
              (fun τ => excedanceCount N τ = m - 1), (N + 1 - m) := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have he : (Finset.univ.filter (fun a : Fin N => a < τ a)).card = m - 1 :=
            (Finset.mem_filter.mp hτ).2
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin N))) (p := fun a => a < τ a)
          rw [Finset.card_univ, Fintype.card_fin, he] at htot
          omega
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
        rfl
    rw [← hcard_B1, ← hcard_B2, ← Finset.card_union_of_disjoint hdisj]
    symm
    refine Finset.card_bij (fun p _ => ins p) ?_ (fun _ _ _ _ h => hins_inj h) ?_
    · intro ⟨τ, a⟩ hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · obtain ⟨hτ, he, hlt⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨hrA, hneq⟩ := hins_rAssoc τ a hτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrA⟩, ?_⟩, hneq⟩
        rw [hins_exc, ite_eq_left hlt, add_zero, he]
      · obtain ⟨hτ, hm0, he, hnlt⟩ := (Finset.mem_filter.mp h2).2
        obtain ⟨hrA, hneq⟩ := hins_rAssoc τ a hτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrA⟩, ?_⟩, hneq⟩
        rw [hins_exc, ite_eq_right hnlt, he]; omega
    · intro σ hσ
      obtain ⟨hA, hneq⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hrA_mem, heσ⟩ := Finset.mem_filter.mp hA
      have hrA : IsRAssociatedCyclePerm r (N + 1) σ := (Finset.mem_filter.mp hrA_mem).2
      have hrA' := (isRAssociatedCyclePerm_iff_allCycleLengthsIn r (N + 1) σ).mp hrA
      have hcardL : r + 2 ≤ (Finset.univ.filter (σ.SameCycle (Fin.last N))).card := by
        have hgt := hrA' (Fin.last N)
        change r < (Finset.univ.filter (σ.SameCycle (Fin.last N))).card at hgt
        change (Finset.univ.filter (σ.SameCycle (Fin.last N))).card ≠ r + 1 at hneq
        omega
      have hLne : σ.symm (Fin.last N) ≠ Fin.last N := by
        intro hfix
        have hfix' : σ (Fin.last N) = Fin.last N := by
          simpa using congrArg σ hfix.symm
        rw [sameCycle_filter_eq_singleton σ (Fin.last N) hfix', Finset.card_singleton] at hcardL
        omega
      let a : Fin N := ⟨(σ.symm (Fin.last N)).val, Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (σ.symm (Fin.last N)).isLt) (fun hv => hLne (Fin.ext hv))⟩
      have ha_eq : a.castSucc = σ.symm (Fin.last N) := Fin.ext rfl
      have hσa : σ a.castSucc = Fin.last N := by rw [ha_eq, Equiv.apply_symm_apply]
      let τ' : Equiv.Perm (Fin (N + 1)) := σ * Equiv.swap a.castSucc (Fin.last N)
      have hτ'_last : τ' (Fin.last N) = Fin.last N := by
        dsimp only [τ', Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_right, hσa]
      have hτ'_lt : ∀ i : Fin N, (τ' i.castSucc).val < N := fun i =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ' i.castSucc).isLt) fun hv => by
          have h1 : τ' i.castSucc = τ' (Fin.last N) := (Fin.ext hv).trans hτ'_last.symm
          exact Fin.castSucc_ne_last i (τ'.injective h1)
      have hτ'inv_lt : ∀ i : Fin N, (τ'.symm i.castSucc).val < N := fun i =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ'.symm i.castSucc).isLt) fun hv => by
          have h1 : τ'.symm i.castSucc = Fin.last N := Fin.ext hv
          have h2 : i.castSucc = τ' (Fin.last N) := by rw [← h1, Equiv.apply_symm_apply]
          rw [hτ'_last] at h2
          exact Fin.castSucc_ne_last i h2
      let τ : Equiv.Perm (Fin N) :=
        { toFun := fun i => ⟨(τ' i.castSucc).val, hτ'_lt i⟩
          invFun := fun i => ⟨(τ'.symm i.castSucc).val, hτ'inv_lt i⟩
          left_inv := fun i => Fin.ext (by
            dsimp only
            have : (⟨(τ' i.castSucc).val, hτ'_lt i⟩ : Fin N).castSucc = τ' i.castSucc :=
              Fin.ext rfl
            rw [this, Equiv.symm_apply_apply]; rfl)
          right_inv := fun i => Fin.ext (by
            dsimp only
            have : (⟨(τ'.symm i.castSucc).val, hτ'inv_lt i⟩ : Fin N).castSucc =
                τ'.symm i.castSucc := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]; rfl) }
      have hins_eq : ins (τ, a) = σ := by
        ext u
        refine Fin.lastCases ?_ (fun i => ?_) u
        · rw [hins_last]
          have : (τ a).castSucc = τ' a.castSucc := Fin.ext rfl
          rw [this]
          simp [τ', Equiv.swap_apply_left]
        · rw [hins_cast]
          by_cases hia : i = a
          · subst hia; rw [ite_eq_left rfl, hσa]
          · rw [ite_eq_right hia]
            have : (τ i).castSucc = τ' i.castSucc := Fin.ext rfl
            rw [this]
            dsimp only [τ', Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hia (Fin.castSucc_inj.mp h))
              (Fin.castSucc_ne_last i)]
      have hτ_rAssoc : IsRAssociatedCyclePerm r N τ := by
        rw [isRAssociatedCyclePerm_iff_allCycleLengthsIn]
        intro i
        change r < (Finset.univ.filter (τ.SameCycle i)).card
        by_cases hsc : τ.SameCycle a i
        · have heq : Finset.univ.filter (τ.SameCycle i) = Finset.univ.filter (τ.SameCycle a) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hsc.trans h, fun h => hsc.symm.trans h⟩
          rw [heq]
          have hcL := hins_card_last τ a
          rw [hins_eq] at hcL
          omega
        · rw [← hins_card_other τ a i hsc, hins_eq]
          exact hrA' i.castSucc
      refine ⟨(τ, a), ?_, hins_eq⟩
      have hexc := hins_exc τ a
      rw [hins_eq, heσ] at hexc
      by_cases hlt : a < τ a
      · rw [ite_eq_left hlt, add_zero] at hexc
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_rAssoc,
          hexc.symm, hlt⟩)
      · rw [ite_eq_right hlt] at hexc
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_rAssoc,
          by omega, by dsimp only; omega, hlt⟩)
  · -- Part 2: `(Aset.filter isEq).card = N.choose r * ∑ s, C_{r+1, s} * A^r_{N-r, m-s}`.
    -- Directly peel the cycle of `Fin.last N` via `orderIsoOfFin` on `S = insert (Fin.last N) T`.
    let U : Finset (Fin (N + 1)) := Finset.univ.erase (Fin.last N)
    have hUcard : U.card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    -- For each `T ∈ U.powersetCard r`, `S = insert (Fin.last N) T` has `|S| = r + 1`, and the
    -- order-preserving splitting `e : Fin (r+1) ⊕ Fin (N-r) ≃ Fin (N+1)` preserves `excedanceCount`
    -- and cycle lengths, giving uniform fiber count `∑ s, C_{r+1, s} * A^r_{N-r, m-s}`.
    have hfiber : ∀ T ∈ U.powersetCard r,
        ((Aset.filter isEq).filter (fun σ => (Finset.univ.filter (σ.SameCycle (Fin.last N))).erase
          (Fin.last N) = T)).card =
        ∑ s ∈ Finset.range (m + 1),
          circularEulerian (r + 1) s * rAssociatedStirlingEulerian r (N - r) (m - s) := by
      intro T hT
      obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hLnotT : Fin.last N ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
      let S : Finset (Fin (N + 1)) := insert (Fin.last N) T
      have hS : S.card = r + 1 := by rw [Finset.card_insert_of_notMem hLnotT, hTcard]
      have hC : Sᶜ.card = N - r := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
      let e : Fin (r + 1) ⊕ Fin (N - r) ≃ Fin (N + 1) :=
        (Equiv.sumCongr (S.orderIsoOfFin hS).toEquiv (Sᶜ.orderIsoOfFin hC).toEquiv).trans
          { toFun := Sum.elim Subtype.val Subtype.val
            invFun := fun x =>
              if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
            left_inv := fun y => by
              cases y with
              | inl x => simp [x.2]
              | inr x => have hns : x.1 ∉ S := Finset.mem_compl.mp x.2; simp [hns]
            right_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx] }
      let g : Equiv.Perm (Fin (r + 1)) × Equiv.Perm (Fin (N - r)) → Equiv.Perm (Fin (N + 1)) :=
        fun p => e.permCongr (Equiv.Perm.sumCongr p.1 p.2)
      have hg_inj : Function.Injective g := fun ⟨c1, τ1⟩ ⟨c2, τ2⟩ h => by
        have h1 := e.permCongr.injective h
        refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
        · exact Sum.inl.inj (congrArg (fun f : Equiv.Perm _ => f (Sum.inl i)) h1)
        · exact Sum.inr.inj (congrArg (fun f : Equiv.Perm _ => f (Sum.inr j)) h1)
      have hg_sc : ∀ (c : Equiv.Perm (Fin (r + 1))) (τ : Equiv.Perm (Fin (N - r)))
          (u v : Fin (r + 1) ⊕ Fin (N - r)),
          (g (c, τ)).SameCycle (e u) (e v) ↔
            match u, v with
            | Sum.inl i, Sum.inl j => c.SameCycle i j
            | Sum.inr i, Sum.inr j => τ.SameCycle i j
            | _, _ => False := by
        intro c τ u v
        have hpow : ∀ (k : ℤ) (w : Fin (r + 1) ⊕ Fin (N - r)),
            ((g (c, τ)) ^ k) (e w) = e (match w with
              | Sum.inl i => Sum.inl ((c ^ k) i)
              | Sum.inr i => Sum.inr ((τ ^ k) i)) := by
          intro k w
          have h1 : (g (c, τ)) ^ k = e.permCongr (Equiv.Perm.sumCongr (c ^ k) (τ ^ k)) := by
            dsimp only [g]
            rw [permCongr_zpow]
            congr 1
            change (Equiv.Perm.sumCongrHom _ _ (c, τ)) ^ k = _
            rw [← map_zpow]; rfl
          rw [h1, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          cases w <;> rfl
        cases u <;> cases v <;> simp only [Equiv.Perm.SameCycle, hpow]
        · exact ⟨fun ⟨k, hk⟩ => ⟨k, Sum.inl.inj (e.injective hk)⟩,
            fun ⟨k, hk⟩ => ⟨k, by rw [hk]⟩⟩
        · exact ⟨fun ⟨_, hk⟩ => Sum.inl_ne_inr (e.injective hk), False.elim⟩
        · exact ⟨fun ⟨_, hk⟩ => Sum.inr_ne_inl (e.injective hk), False.elim⟩
        · exact ⟨fun ⟨k, hk⟩ => ⟨k, Sum.inr.inj (e.injective hk)⟩,
            fun ⟨k, hk⟩ => ⟨k, by rw [hk]⟩⟩
      have hg_exc : ∀ (c : Equiv.Perm (Fin (r + 1))) (τ : Equiv.Perm (Fin (N - r))),
          excedanceCount (N + 1) (g (c, τ)) =
            excedanceCount (r + 1) c + excedanceCount (N - r) τ := by
        intro c τ
        rw [excedanceCount_eq_sum, excedanceCount_eq_sum, excedanceCount_eq_sum,
          ← e.sum_comp, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : g (c, τ) (e (Sum.inl i)) = e (Sum.inl (c i)) := by
            simp [g, Equiv.permCongr_apply]
          rw [h1]
          change (if (S.orderIsoOfFin hS i).val < (S.orderIsoOfFin hS (c i)).val then 1 else 0) = _
          simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : g (c, τ) (e (Sum.inr i)) = e (Sum.inr (τ i)) := by
            simp [g, Equiv.permCongr_apply]
          rw [h1]
          change (if (Sᶜ.orderIsoOfFin hC i).val < (Sᶜ.orderIsoOfFin hC (τ i)).val
            then 1 else 0) = _
          simp
      have hg_card_inl : ∀ (c : Equiv.Perm (Fin (r + 1))) (τ : Equiv.Perm (Fin (N - r)))
          (i : Fin (r + 1)),
          (Finset.univ.filter ((g (c, τ)).SameCycle (e (Sum.inl i)))).card =
            (Finset.univ.filter (c.SameCycle i)).card := by
        intro c τ i
        have hbij : (Finset.univ.filter ((g (c, τ)).SameCycle (e (Sum.inl i)))).card =
            (Finset.univ.filter (fun w : Fin (r + 1) ⊕ Fin (N - r) =>
              (g (c, τ)).SameCycle (e (Sum.inl i)) (e w))).card := by
          refine Finset.card_bij (fun x _ => e.symm x) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hx).2⟩
          · intro w hw
            exact ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩,
              Equiv.symm_apply_apply _ _⟩
        rw [hbij]
        refine Finset.card_bij (fun w _ => w.getLeft?.getD i) ?_ ?_ ?_
        · intro w hw
          have hsc := (Finset.mem_filter.mp hw).2
          rw [hg_sc] at hsc
          cases w with
          | inl j => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
          | inr j => exact hsc.elim
        · intro w1 hw1 w2 hw2 h
          have h1 := (Finset.mem_filter.mp hw1).2; rw [hg_sc] at h1
          have h2 := (Finset.mem_filter.mp hw2).2; rw [hg_sc] at h2
          cases w1 <;> cases w2
          · exact congrArg Sum.inl h
          · exact h2.elim
          · exact h1.elim
          · exact h1.elim
        · intro j hj
          exact ⟨Sum.inl j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hg_sc c τ (Sum.inl i) (Sum.inl j)).mpr (Finset.mem_filter.mp hj).2⟩, rfl⟩
      have hg_card_inr : ∀ (c : Equiv.Perm (Fin (r + 1))) (τ : Equiv.Perm (Fin (N - r)))
          (i : Fin (N - r)),
          (Finset.univ.filter ((g (c, τ)).SameCycle (e (Sum.inr i)))).card =
            (Finset.univ.filter (τ.SameCycle i)).card := by
        intro c τ i
        have hbij : (Finset.univ.filter ((g (c, τ)).SameCycle (e (Sum.inr i)))).card =
            (Finset.univ.filter (fun w : Fin (r + 1) ⊕ Fin (N - r) =>
              (g (c, τ)).SameCycle (e (Sum.inr i)) (e w))).card := by
          refine Finset.card_bij (fun x _ => e.symm x) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hx).2⟩
          · intro w hw
            exact ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩,
              Equiv.symm_apply_apply _ _⟩
        rw [hbij]
        refine Finset.card_bij (fun w _ => w.getRight?.getD i) ?_ ?_ ?_
        · intro w hw
          have hsc := (Finset.mem_filter.mp hw).2; rw [hg_sc] at hsc
          cases w with
          | inl j => exact hsc.elim
          | inr j => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
        · intro w1 hw1 w2 hw2 h
          have h1 := (Finset.mem_filter.mp hw1).2; rw [hg_sc] at h1
          have h2 := (Finset.mem_filter.mp hw2).2; rw [hg_sc] at h2
          cases w1 <;> cases w2
          · exact h1.elim
          · exact h1.elim
          · exact h2.elim
          · exact congrArg Sum.inr h
        · intro j hj
          exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hg_sc c τ (Sum.inr i) (Sum.inr j)).mpr (Finset.mem_filter.mp hj).2⟩, rfl⟩
      -- Count pairs `(c, τ)` with `c` circular, `τ` `r`-associated, `exc c + exc τ = m`.
      let Pairs : Finset (Equiv.Perm (Fin (r + 1)) × Equiv.Perm (Fin (N - r))) :=
        Finset.univ.filter (fun p => (∀ a b, p.1.SameCycle a b) ∧
          IsRAssociatedCyclePerm r (N - r) p.2 ∧
          excedanceCount (r + 1) p.1 + excedanceCount (N - r) p.2 = m)
      have hPairs_card : Pairs.card = ∑ s ∈ Finset.range (m + 1),
          circularEulerian (r + 1) s * rAssociatedStirlingEulerian r (N - r) (m - s) := by
        have hfib : Pairs = (Finset.range (m + 1)).biUnion (fun s =>
            (Finset.univ.filter (fun c : Equiv.Perm (Fin (r + 1)) =>
              (0 < r + 1 ∧ ∀ a b, c.SameCycle a b) ∧ excedanceCount (r + 1) c = s)) ×ˢ
            ((Finset.univ.filter (IsRAssociatedCyclePerm r (N - r))).filter
              (fun τ => excedanceCount (N - r) τ = m - s))) := by
          ext ⟨c, τ⟩
          simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_product, Nat.succ_pos]
          constructor
          · rintro ⟨hc, hτ, hsum⟩
            exact ⟨excedanceCount (r + 1) c, by omega, ⟨hc, rfl⟩, hτ, by omega⟩
          · rintro ⟨s, hs, ⟨hc, hce⟩, hτ, hτe⟩
            exact ⟨hc, hτ, by omega⟩
        rw [hfib, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.card_product]; rfl
        · intro s1 _ s2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2.2)
      rw [← hPairs_card]
      symm
      refine Finset.card_bij (fun p _ => g p) ?_ (fun _ _ _ _ h => hg_inj h) ?_
      · intro ⟨c, τ⟩ hp
        obtain ⟨hc, hτ, hexc⟩ := (Finset.mem_filter.mp hp).2
        have hLS : Fin.last N ∈ S := Finset.mem_insert_self _ _
        let aL := (S.orderIsoOfFin hS).symm ⟨Fin.last N, hLS⟩
        have haL : e (Sum.inl aL) = Fin.last N := by simp [e, aL]
        have hScyc : Finset.univ.filter ((g (c, τ)).SameCycle (Fin.last N)) = S := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← haL]
          rcases hxw : e.symm x with j | j
          · have hx : x = e (Sum.inl j) := by rw [← Equiv.apply_symm_apply e x, hxw]
            rw [hx, hg_sc]
            have hxS : e (Sum.inl j) ∈ S := (S.orderIsoOfFin hS j).2
            simp [hc aL j, hxS]
          · have hx : x = e (Sum.inr j) := by rw [← Equiv.apply_symm_apply e x, hxw]
            rw [hx, hg_sc]
            have hxC : e (Sum.inr j) ∈ Sᶜ := (Sᶜ.orderIsoOfFin hC j).2
            simp [Finset.mem_compl.mp hxC]
        have hrAg : IsRAssociatedCyclePerm r (N + 1) (g (c, τ)) := by
          rw [isRAssociatedCyclePerm_iff_allCycleLengthsIn] at hτ ⊢
          intro x
          change r < (Finset.univ.filter ((g (c, τ)).SameCycle x)).card
          rcases hxw : e.symm x with j | j
          · have hx : x = e (Sum.inl j) := by rw [← Equiv.apply_symm_apply e x, hxw]
            rw [hx, hg_card_inl]
            have : Finset.univ.filter (c.SameCycle j) = Finset.univ :=
              Finset.filter_eq_self.mpr fun b _ => hc j b
            rw [this, Finset.card_univ, Fintype.card_fin]; omega
          · have hx : x = e (Sum.inr j) := by rw [← Equiv.apply_symm_apply e x, hxw]
            rw [hx, hg_card_inr]
            exact hτ j
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrAg⟩, by rw [hg_exc, hexc]⟩,
          by change (Finset.univ.filter _).card = r + 1; rw [hScyc, hS]⟩,
          by rw [hScyc, Finset.erase_insert hLnotT]⟩
      · intro σ hσ
        obtain ⟨hσ1, hTeq⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hA, _⟩ := Finset.mem_filter.mp hσ1
        obtain ⟨hrA_mem, heσ⟩ := Finset.mem_filter.mp hA
        have hrA : IsRAssociatedCyclePerm r (N + 1) σ := (Finset.mem_filter.mp hrA_mem).2
        have hLS : Fin.last N ∈ Finset.univ.filter (σ.SameCycle (Fin.last N)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
        have hScyc : Finset.univ.filter (σ.SameCycle (Fin.last N)) = S := by
          rw [← Finset.insert_erase hLS, hTeq]
        have hinvS : ∀ x, σ x ∈ S ↔ x ∈ S := fun x => by
          rw [← hScyc]; simp [Equiv.Perm.sameCycle_apply_right]
        have hinvC : ∀ x, σ x ∈ Sᶜ ↔ x ∈ Sᶜ := fun x => by simp [Finset.mem_compl, hinvS]
        let c : Equiv.Perm (Fin (r + 1)) :=
          (S.orderIsoOfFin hS).toEquiv.symm.permCongr (σ.subtypePerm hinvS)
        let τ : Equiv.Perm (Fin (N - r)) :=
          (Sᶜ.orderIsoOfFin hC).toEquiv.symm.permCongr (σ.subtypePerm hinvC)
        have hgeq : g (c, τ) = σ := by
          ext x
          by_cases hx : x ∈ S
          · let i := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
            have hxi : x = e (Sum.inl i) := by simp [e, i]
            rw [hxi]
            simp only [g, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
              Sum.map_inl]
            simp [e, c, i, Equiv.permCongr_apply]
          · let j := (Sᶜ.orderIsoOfFin hC).symm ⟨x, Finset.mem_compl.mpr hx⟩
            have hxj : x = e (Sum.inr j) := by simp [e, j]
            rw [hxj]
            simp only [g, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
              Sum.map_inr]
            simp [e, τ, j, Equiv.permCongr_apply]
        have hc : ∀ a b : Fin (r + 1), c.SameCycle a b := fun a b => by
          have haS : e (Sum.inl a) ∈ S := (S.orderIsoOfFin hS a).2
          have hbS : e (Sum.inl b) ∈ S := (S.orderIsoOfFin hS b).2
          rw [← hScyc] at haS hbS
          have hsc : σ.SameCycle (e (Sum.inl a)) (e (Sum.inl b)) :=
            (Finset.mem_filter.mp haS).2.symm.trans (Finset.mem_filter.mp hbS).2
          rw [← hgeq] at hsc
          exact (hg_sc c τ (Sum.inl a) (Sum.inl b)).mp hsc
        have hτ : IsRAssociatedCyclePerm r (N - r) τ := by
          rw [isRAssociatedCyclePerm_iff_allCycleLengthsIn] at hrA ⊢
          intro i
          change r < (Finset.univ.filter (τ.SameCycle i)).card
          rw [← hg_card_inr c τ i, hgeq]
          exact hrA (e (Sum.inr i))
        refine ⟨(c, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hτ, ?_⟩, hgeq⟩
        rw [← hg_exc, hgeq, heσ]
    -- Sum `hfiber` over `T ∈ U.powersetCard r`.
    have hmaps : ∀ σ ∈ Aset.filter isEq,
        (Finset.univ.filter (σ.SameCycle (Fin.last N))).erase (Fin.last N) ∈ U.powersetCard r := by
      intro σ hσ
      have hcard : (Finset.univ.filter (σ.SameCycle (Fin.last N))).card = r + 1 :=
        (Finset.mem_filter.mp hσ).2
      have hmemL : Fin.last N ∈ Finset.univ.filter (σ.SameCycle (Fin.last N)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem hmemL, hcard]; omega
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp_rw [← Finset.card_eq_sum_ones]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hUcard,
      smul_eq_mul, show N + 1 - r - 1 = N - r by omega]

/-! ### Section C: Exponential Generating Functions (Theorems 7–35, Corollaries 12–44, 65, 67) -/

/-- **Excedance generating function of circular permutations of at most $r$ objects.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 1$. For a permutation $\sigma$
let $e(\sigma)$ be its number of excedances (indices $i$ with $\sigma(i) > i$), and for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects. Then in $R[[u]]$
$\sum_{n=1}^{r} \sum_{\sigma} x^{e(\sigma)} u^n/n! =
u + x \sum_{j=1}^{r-1} A_j(x)\,u^{j+1}/(j+1)!$, where the inner sum on the left runs over the
circular permutations $\sigma$ of $n$ objects (those with a single cycle through all $n$
points).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 7 (`jis-2025-25.5.7-thm-7`). -/
public theorem circularRMinusPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1 =
      PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) * PowerSeries.X ^ (j + 1) :=
  cycleEGF_Iic x r hr

/-- **Excedance generating function of circular permutations of $r$ objects.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$. For a permutation $\sigma$ let
$e(\sigma)$ be its number of excedances (indices $i$ with $\sigma(i) > i$), and for $j \ge 0$ let
$A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of $j$ objects. Then
the power series $\sum_{\sigma} x^{e(\sigma)} u^r/r!$ in $R[[u]]$, summed over the circular
permutations $\sigma$ of $r$ objects (those with a single cycle through all $r$ points), equals
$x\,A_{r-1}(x)\,u^r/r!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 8 (`jis-2025-25.5.7-thm-8`). -/
public theorem circularRCyclePermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r) x 1 =
      PowerSeries.C (((r.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
        PowerSeries.X ^ r :=
  cycleEGF_singleton x r hr

/-- **Excedance generating function of circular permutations of more than $r$ objects.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$, and work with formal power series
in $u$ over $R$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$). For $j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over
all permutations $\sigma$ of $j$ objects, and let $A(x,u) = \sum_{n \ge 0} A_n(x)\, u^n/n!$. Let
$C^{r+}(x,u) = \sum_{n \ge r+1} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, where the inner sum runs over
the circular permutations $\sigma$ of $n$ objects (those with a single cycle through all $n$
points). Then
$$\exp C^{r+}(x,u) =
A(x,u) \exp\Bigl(-u - x \sum_{i=1}^{r-1} A_i(x)\, \frac{u^{i+1}}{(i+1)!}\Bigr).$$

This is the identity
$C^{r+}(x,u) = \ln\bigl(A(x,u) \exp(-u - x \sum_{i=1}^{r-1} A_i(x)\, u^{i+1}/(i+1)!)\bigr)$
written in exponential form.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 9 (`jis-2025-25.5.7-thm-9`). -/
public theorem exp_circularRPlusPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst
          (-(PowerSeries.X + ∑ i ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C ((((i + 1).factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) *
              PowerSeries.X ^ (i + 1)))
          (PowerSeries.exp R) := by
  have h1 : permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1 =
      cycleEGF {l | r < l} x :=
    permExcedanceCycleEGF_congr (fun n σ => by simp) x 1
  rw [h1, cycleEGF_Ioi_eq_sub, sub_eq_add_neg,
    subst_exp_add (constantCoeff_cycleEGF _ _) (by simp [constantCoeff_cycleEGF]),
    cycleEGF_Iic x r (by omega)]
  have hC : cycleEGF (R := R) Set.univ x =
      permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1
  rw [hC, exp_circularPermEGF_eq_permEGF]

/-- **Logarithm of the generating function of permutations with short cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$ an integer, and work with formal power
series in $u$ over $R$. For a permutation $\sigma$ write $e(\sigma)$ for its number of excedances
(points $i$ with $\sigma(i) > i$). Let
$C^{r-}(x,u) = \sum_{n=1}^{r} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points that consist of a single cycle, and let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points all of whose cycles, fixed points included, have length at most $r$.
Then $\exp C^{r-}(x,u) = A^{r-}(x,u)$, that is, $C^{r-}(x,u) = \ln A^{r-}(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 12 (`jis-2025-25.5.7-cor-12`). -/
public theorem exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
  classical
  have _ := hr
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {l | l ≤ r} x 1
  rw [map_one, one_mul] at h1
  rw [permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]
  exact h1.symm

/-- **Exponential generating function of permutations with cycle lengths at most $r$.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r \ge 2$ be a natural number. For a
permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances
(indices $i$ with $\sigma(i) > i$), and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements. Then
$$A^{r-}(x,u) = \exp\left(u + x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\right),$$
where $\exp$ of a series with zero constant term is its substitution into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 11 (`jis-2025-25.5.7-thm-11`). -/
public theorem rMinusAssociatedPermEGF_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 =
      PowerSeries.subst
        (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1))
        (PowerSeries.exp R) := by
  rw [← exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF x r hr,
    circularRMinusPermEGF_eq x r (by omega)]

/-- **Primitive of the Eulerian generating function.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x \in R$, and work with formal power series in $u$ over $R$. For a
permutation $\sigma$ write $e(\sigma)$ for its number of excedances (points $i$ with
$\sigma(i) > i$), let $S_n$ be the set of permutations of $\{0, \dots, n-1\}$, and let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$. If $P(u)$ is a formal power
series in $u$ over $R$ with zero constant term whose derivative is $A(x,u)$, then
$\exp\bigl(x P(u) - (x-1)u\bigr) = A(x,u)$.

This is the paper's $P(x,u) = (\ln A(x,u) + u(x-1))/x$ with the division by $x$ cleared and the
logarithm exponentiated.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 13 (`jis-2025-25.5.7-cor-13`). -/
public theorem exp_eulerianEGF_primitive {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (P : PowerSeries R) (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : PowerSeries.derivative (R := R) P = permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.subst (PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have heq : PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X =
      cycleEGF Set.univ x := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [map_sub, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, hP, PowerSeries.derivative_C_mul_X, (derivative_cycleEGF_univ x).1]
    · simp [hP0, constantCoeff_cycleEGF]
  rw [heq]
  have hC : cycleEGF (R := R) Set.univ x =
      permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1
  rw [hC]
  exact exp_circularPermEGF_eq_permEGF x

/-- **Generating function of permutations with cycle lengths at most $r$ and $k$ cycles.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, k$ be natural numbers with
$r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of
excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed
points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $A^{r-}_k(x,u)$ be the same series with the inner sum restricted to
those $\sigma$ with $c(\sigma) = k$. Then
$$A^{r-}_k(x,u) = \frac{1}{k!}\Big(u + x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\Big)^k,$$
and $A^{r-}_k(x,u) = L^k/k!$ for every $L \in R[[u]]$ with zero constant term and
$\exp(L) = A^{r-}(x,u)$, where $\exp$ of a series with zero constant term is its substitution
into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 14 (`jis-2025-25.5.7-thm-14`). -/
public theorem rMinusAssociatedPermEGF_cycleCount_eq {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r k : ℕ) (hr : 2 ≤ r) :
    (∀ L : PowerSeries R, PowerSeries.constantCoeff L = 0 →
      PowerSeries.subst L (PowerSeries.exp R) =
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 →
      permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) • L ^ k) ∧
    permExcedanceCycleEGF
        (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) •
        (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1)) ^ k := by
  classical
  have hmain : permExcedanceCycleEGF
      (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycleEGF {l | l ≤ r} x) ^ k := by
    rw [permExcedanceCycleEGF_congr (fun n σ =>
      and_congr_left fun _ => isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r n σ) x 1]
    exact master_cycleLengthsIn_cycleCount_eq {l | l ≤ r} x k
  refine ⟨fun L hL0 hL => ?_, ?_⟩
  · have hLeq : L = cycleEGF {l | l ≤ r} x :=
      eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
        (hL.trans (exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF x r hr).symm)
    rw [hLeq, hmain]
  · rw [hmain, cycleEGF_Iic x r (by omega)]

/-- **Cycle-counting generating function for cycle lengths at most r.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$ and let $r \ge 2$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its
number of cycles, fixed points included, and for $j \ge 1$ let
$A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over the permutations $\sigma$ of
$\{1, \dots, j\}$. Then, as formal power series in $u$ over $R$,
$$\sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} =
\exp\Bigl(q\Bigl(u + x \sum_{j=1}^{r-1} A_j(x) \frac{u^{j+1}}{(j+1)!}\Bigr)\Bigr),$$
where the inner sum on the left runs over the permutations $\sigma$ of $\{1, \dots, n\}$ all of
whose cycles have length at most $r$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 15 (`jis-2025-25.5.7-thm-15`). -/
public theorem rMinusAssociatedPermEGF_q_eq_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1)))
        (PowerSeries.exp R) := by
  classical
  rw [permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x q,
    master_cycleLengthsIn_q_eq_exp {l | l ≤ r} x q, cycleEGF_Iic x r (by omega)]

/-- **Cycle lengths at most r: the q-analogue is a q-th power.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, let $x, q \in R$ and let $r \ge 2$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its
number of cycles, fixed points included, and for $t \in R$ let
$$F_t(u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} t^{c(\sigma)},$$
where the inner sum runs over the permutations $\sigma$ of $\{1, \dots, n\}$ all of whose cycles
have length at most $r$. If $L$ is a formal power series in $u$ over $R$ with constant term $0$
and $\exp(L) = F_1(u)$, then $F_q(u) = \exp(qL)$. This is the identity $F_q = F_1^{\,q}$ with the
power read as $\exp(q \ln F_1)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 16 (`jis-2025-25.5.7-cor-16`). -/
public theorem rMinusAssociatedPermEGF_q_eq_pow {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r : ℕ) (hr : 2 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF {l | l ≤ r} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (exp_circularRMinusPermEGF_eq_rMinusAssociatedPermEGF x r hr).symm)
  rw [hLeq, permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x q]
  exact master_cycleLengthsIn_q_eq_exp {l | l ≤ r} x q

/-- **Excedance generating function of permutations with all cycles of length $r$.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$, and let $A_{r-1}(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed
over all permutations of $\{0, \dots, r-2\}$. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
counted as cycles of length one) have length exactly $r$. Then, as formal power series in $u$
over $R$,
$$A^{(r)}(x,u) = \exp\left(\frac{x A_{r-1}(x)\, u^r}{r!}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 21 (`jis-2025-25.5.7-thm-21`). -/
public theorem rCyclePermEGF_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRCyclePerm r) x 1 =
      PowerSeries.subst
        (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
          PowerSeries.X ^ r)
        (PowerSeries.exp R) := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {r} x 1
  rw [map_one, one_mul, cycleEGF_singleton x r hr] at h1
  rw [permExcedanceCycleEGF_congr (isRCyclePerm_iff_allCycleLengthsIn r) x 1]
  exact h1

/-- **Excedance generating function of permutations with $k$ cycles, all of length $r$.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r$, $k$ be natural numbers with
$r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be
the number of points $i$ with $\sigma(i) > i$, and let
$A_{r-1}(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations of
$\{0, \dots, r-2\}$. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
counted as cycles of length one) have length exactly $r$, and let $A^{(r)}_k(x,u)$ be the same
series with the inner sum restricted to the permutations with exactly $k$ cycles. Then
$$A^{(r)}_k(x,u) = \frac{1}{k!} \left(\frac{x A_{r-1}(x)\, u^r}{r!}\right)^k,$$
and for every formal power series $L$ in $u$ over $R$ with $L(0) = 0$ and
$\exp L = A^{(r)}(x,u)$ also $A^{(r)}_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 22 (`jis-2025-25.5.7-thm-22`). -/
public theorem rCyclePermEGF_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r k : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) •
          (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
            PowerSeries.X ^ r) ^ k ∧
    ∀ L : PowerSeries R, PowerSeries.constantCoeff L = 0 →
      PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1 →
      permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) • L ^ k := by
  classical
  have hmain : permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycleEGF {r} x) ^ k := by
    rw [permExcedanceCycleEGF_congr (fun n σ =>
      and_congr_left fun _ => isRCyclePerm_iff_allCycleLengthsIn r n σ) x 1]
    exact master_cycleLengthsIn_cycleCount_eq {r} x k
  refine ⟨by rw [hmain, cycleEGF_singleton x r hr], fun L hL0 hL => ?_⟩
  have hLeq : L = cycleEGF {r} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by rw [rCyclePermEGF_eq_exp x r hr, cycleEGF_singleton x r hr]))
  rw [hLeq, hmain]

/-- **Cycle-weighted exponential formula for $r$-cycle permutations.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $r \ge 2$ be a natural number. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points included, and let
$A_{r-1}(x) = \sum_{\sigma \in S_{r-1}} x^{e(\sigma)}$. Call $\sigma$ an $r$-cycle permutation
when every cycle of $\sigma$, fixed points included, has exactly $r$ elements, and let
$A^{(r)}(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! \in R[[u]]$,
the inner sum over the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$. Then
$$A^{(r)}(q,x,u) = \exp\left(\frac{q\, x\, A_{r-1}(x)\, u^r}{r!}\right),$$
where $\exp$ of a series with zero constant term is its substitution into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 23 (`jis-2025-25.5.7-thm-23`). -/
public theorem rCyclePermEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRCyclePerm r) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
          PowerSeries.X ^ r))
        (PowerSeries.exp R) := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {r} x q
  rw [cycleEGF_singleton x r hr] at h1
  rw [permExcedanceCycleEGF_congr (isRCyclePerm_iff_allCycleLengthsIn r) x q]
  exact h1

/-- **Excedance and cycle polynomial of permutations with k cycles, all of length r.** Let $R$ be
a commutative ring, let $x, q \in R$, let $r \ge 2$ and let $n, k \ge 0$. For a permutation
$\pi$ write $e(\pi)$ for its number of excedances (the $i$ with $\pi(i) > i$) and $c(\pi)$ for
its number of cycles, fixed points included, and let $A_{r-1}(x) = \sum_{\sigma} x^{e(\sigma)}$,
summed over the permutations $\sigma$ of $\{1, \dots, r - 1\}$. Summing over the permutations
$\pi$ of $\{1, \dots, n\}$ that have exactly $k$ cycles, all of length exactly $r$,
$$\sum_{\pi} x^{e(\pi)} q^{c(\pi)} = \frac{(rk)!}{(r!)^k\, k!}\, x^k q^k A_{r-1}(x)^k$$
if $n = kr$, and the sum is $0$ otherwise.

The quotient $(rk)!/((r!)^k k!)$ is an exact natural-number division.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 24 (`jis-2025-25.5.7-cor-24`). -/
public theorem sum_rCyclePerm_cycleCount_eq {R : Type*} [CommRing R] (x q : R)
    (r n k : ℕ) (hr : 2 ≤ r) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
      x ^ excedanceCount n σ * q ^ cycleQuotientCount σ =
    if n = k * r then
      (((r * k).factorial / (r.factorial ^ k * k.factorial) : ℕ) : R) * x ^ k * q ^ k *
        (∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) ^ k
    else 0 := by
  have hq : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
        x ^ excedanceCount n σ * q ^ cycleQuotientCount σ =
      q ^ k * ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
          x ^ excedanceCount n σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2.2, mul_comm]
  rw [hq]
  -- Prove the polynomial identity in `ℤ[X]` via `ℚ[X]` and `rCyclePermEGF_cycleCount_eq`.
  let P : ℤ[X] := ∑ σ ∈ Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
      Polynomial.X ^ excedanceCount n σ
  let Q : ℤ[X] := if n = k * r then
      (((r * k).factorial / (r.factorial ^ k * k.factorial) : ℕ) : ℤ[X]) * Polynomial.X ^ k *
        (∑ σ : Equiv.Perm (Fin (r - 1)), Polynomial.X ^ excedanceCount (r - 1) σ) ^ k
    else 0
  have hPQ : P = Q := by
    refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    have hc := congrArg (PowerSeries.coeff n)
      (rCyclePermEGF_cycleCount_eq (R := ℚ[X]) Polynomial.X r k hr).1
    rw [coeff_permExcedanceCycleEGF] at hc
    simp only [one_pow, mul_one] at hc
    have hpow_rhs :
        (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
            (Polynomial.X * ∑ σ : Equiv.Perm (Fin (r - 1)),
              (Polynomial.X : ℚ[X]) ^ excedanceCount (r - 1) σ)) *
            PowerSeries.X ^ r) ^ k =
          PowerSeries.C ((((r.factorial : ℚ)⁻¹) •
            (Polynomial.X * ∑ σ : Equiv.Perm (Fin (r - 1)),
              (Polynomial.X : ℚ[X]) ^ excedanceCount (r - 1) σ)) ^ k) *
            PowerSeries.X ^ (r * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [hpow_rhs, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hc
    have hmul : P.map (Int.castRingHom ℚ) =
        (n.factorial : ℚ) • (PowerSeries.coeff n
          (permExcedanceCycleEGF
            (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k)
            (Polynomial.X : ℚ[X]) 1)) := by
      rw [coeff_permExcedanceCycleEGF, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
      simp [P, Polynomial.map_sum]
    rw [hmul, coeff_permExcedanceCycleEGF]
    simp only [one_pow, mul_one]
    rw [hc, smul_smul]
    by_cases hnk : n = k * r
    · subst hnk
      rw [mul_comm k r, ite_eq_left rfl, mul_one]
      have hdiv := factorial_mul_pow_dvd r k (by omega)
      have hqrat : (((r * k).factorial : ℚ) * ((k.factorial : ℚ)⁻¹) *
          ((r.factorial : ℚ)⁻¹) ^ k) =
          (((r * k).factorial / (r.factorial ^ k * k.factorial) : ℕ) : ℚ) := by
        have hmul_div : ((r * k).factorial / (r.factorial ^ k * k.factorial)) *
            (r.factorial ^ k * k.factorial) = (r * k).factorial :=
          Nat.div_mul_cancel hdiv
        have hqeq : (((r * k).factorial / (r.factorial ^ k * k.factorial) : ℕ) : ℚ) *
            ((r.factorial : ℚ) ^ k * (k.factorial : ℚ)) = ((r * k).factorial : ℚ) := by
          exact_mod_cast hmul_div
        have h1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [← hqeq, inv_pow]
        field_simp
      rw [smul_pow, mul_pow, smul_smul, hqrat]
      simp only [Q, ↓reduceIte, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sum, Algebra.smul_def, Polynomial.algebraMap_eq,
        map_natCast]
      ring
    · have hnk' : n ≠ r * k := by rwa [mul_comm]
      rw [ite_eq_right hnk', mul_zero, smul_zero]
      simp [Q, hnk]
  have hev := congrArg (Polynomial.aeval x) hPQ
  by_cases hnk : n = k * r
  · rw [ite_eq_left hnk]
    simp only [P, Q, ite_eq_left hnk, map_sum, map_mul, map_pow, map_natCast,
      Polynomial.aeval_X] at hev
    rw [hev]; ring
  · rw [ite_eq_right hnk]
    simp only [P, Q, ite_eq_right hnk, map_sum, map_pow, Polynomial.aeval_X, map_zero] at hev
    rw [hev, mul_zero]

/-- **Exponential generating function for permutations with all cycles of length $r$.** Let
$r \ge 2$ and, for each $n$, let $S_n^r$ be the set of permutations of $\{0, \dots, n-1\}$ all
of whose cycles (fixed points counted as cycles of length one) have length exactly $r$. Then, as
formal power series over $\mathbb{Q}$,
$$\sum_{n \ge 0} |S_n^r| \frac{u^n}{n!} = \exp\left(\frac{u^r}{r}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 26 (`jis-2025-25.5.7-cor-26`). -/
public theorem rCyclePermCountEGF_eq_exp (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.mk (fun n => ((Finset.univ.filter (IsRCyclePerm r n)).card : ℚ) /
        n.factorial) =
      PowerSeries.subst (PowerSeries.C ((r : ℚ)⁻¹) * PowerSeries.X ^ r) (PowerSeries.exp ℚ) := by
  have h1 := rCyclePermEGF_eq_exp (R := ℚ) 1 r hr
  have hL : PowerSeries.mk (fun n => ((Finset.univ.filter (IsRCyclePerm r n)).card : ℚ) /
      n.factorial) = permExcedanceCycleEGF (IsRCyclePerm r) (1 : ℚ) 1 := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_permExcedanceCycleEGF]
    simp [div_eq_inv_mul]
  rw [hL, h1]
  congr 2
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp

/-- **Number of permutations with all cycles of length $r$.** Let $r \ge 2$ and $n \ge 0$. The
number of permutations of $n$ objects all of whose cycles, fixed points counted as cycles of
length one, have length exactly $r$ equals $n!/(r^{n/r}\,(n/r)!)$ if $r$ divides $n$, and $0$
otherwise.

When $r$ divides $n$ the quotient is an integer, so the natural-number division is exact.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 25 (`jis-2025-25.5.7-cor-25`). -/
public theorem card_rCyclePerm (r n : ℕ) (hr : 2 ≤ r) :
    (Finset.univ.filter (IsRCyclePerm r n)).card =
      if r ∣ n then n.factorial / (r ^ (n / r) * (n / r).factorial) else 0 := by
  have hc := congrArg (PowerSeries.coeff n) (rCyclePermCountEGF_eq_exp r hr)
  rw [PowerSeries.coeff_mk, coeff_subst_C_mul_X_pow_exp (r : ℚ)⁻¹ r (by omega) n] at hc
  by_cases hdvd : r ∣ n
  · rw [ite_eq_left hdvd] at hc ⊢
    have hrat : ((Finset.univ.filter (IsRCyclePerm r n)).card : ℚ) *
        ((r ^ (n / r) * (n / r).factorial : ℕ) : ℚ) = (n.factorial : ℚ) := by
      have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : ((n / r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [smul_eq_mul, inv_pow, Nat.cast_mul, Nat.cast_pow] at hc ⊢
      field_simp at hc ⊢
      linarith
    have hnat : (Finset.univ.filter (IsRCyclePerm r n)).card *
        (r ^ (n / r) * (n / r).factorial) = n.factorial := by exact_mod_cast hrat
    rw [← hnat, Nat.mul_div_cancel _ (by positivity)]
  · rw [ite_eq_right hdvd] at hc ⊢
    have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcard0 : ((Finset.univ.filter (IsRCyclePerm r n)).card : ℚ) = 0 :=
      (div_eq_zero_iff.mp hc).resolve_right h1
    exact_mod_cast hcard0

/-- **Logarithm of the generating function of permutations with long cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 0$ an integer, and work with formal power
series in $u$ over $R$. For a permutation $\sigma$ write $e(\sigma)$ for its number of excedances
(points $i$ with $\sigma(i) > i$). Let
$C^{r+}(x,u) = \sum_{n \ge r+1} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points that consist of a single cycle, and let
$A^{r}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, the inner sum over the
permutations of $n$ points all of whose cycles, fixed points included, have length greater than
$r$. Then $\exp C^{r+}(x,u) = A^{r}(x,u)$, that is, $C^{r+}(x,u) = \ln A^{r}(x,u)$.

At $r = 0$ every permutation has all cycle lengths greater than $0$, so $A^{0}(x,u)$ runs over
all permutations, $C^{0+}(x,u)$ over all circular permutations, and this is Theorem 6.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 33 (`jis-2025-25.5.7-cor-33`). -/
public theorem exp_circularRPlusPermEGF_eq_rAssociatedPermEGF {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r : ℕ) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {l | r < l} x 1
  rw [map_one, one_mul] at h1
  have hC : permExcedanceCycleEGF
      (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1 =
      cycleEGF {l | r < l} x :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1
  rw [hC, permExcedanceCycleEGF_congr (isRAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]
  exact h1.symm

/-- **Excedance generating function of permutations with all cycles longer than $r$.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 1$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$, let $A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all
permutations of $\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let
$A^r(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner sum
over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points counted
as cycles of length one) have length greater than $r$. Then, as formal power series in $u$
over $R$,
$$A^r(x,u) = A(x,u) \exp\left(-u - x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 32 (`jis-2025-25.5.7-thm-32`). -/
public theorem rAssociatedPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst
          (-(PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
              PowerSeries.X ^ (j + 1)))
          (PowerSeries.exp R) := by
  rw [← exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x r]
  have h1 : permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1 =
      cycleEGF {l | r < l} x :=
    permExcedanceCycleEGF_congr (fun n σ => by simp) x 1
  rw [h1, cycleEGF_Ioi_eq_sub, sub_eq_add_neg,
    subst_exp_add (constantCoeff_cycleEGF _ _) (by simp [constantCoeff_cycleEGF]),
    cycleEGF_Iic x r hr]
  have hC : cycleEGF (R := R) Set.univ x =
      permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1
  rw [hC, exp_circularPermEGF_eq_permEGF]

/-- **Permutations with $k$ cycles, all of length greater than $r$, by excedances.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r, k \in \mathbb{N}$. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and
$c(\sigma)$ the number of cycles of $\sigma$, fixed points included. Let
$A^r(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
included, as cycles of length $1$) have length greater than $r$, and let $A^r_k(x,u)$ be the same
series with the inner sum further restricted to the $\sigma$ with $c(\sigma) = k$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A^r(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A^r_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 34 (`jis-2025-25.5.7-thm-34`). -/
public theorem rAssociatedPermEGF_cycleCount_eq {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r k : ℕ) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (fun n σ => IsRAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • L ^ k := by
  classical
  have hLeq : L = cycleEGF {l | r < l} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x r]
        congr 1))
  rw [hLeq, permExcedanceCycleEGF_congr (fun n σ =>
    and_congr_left fun _ => isRAssociatedCyclePerm_iff_allCycleLengthsIn r n σ) x 1]
  exact master_cycleLengthsIn_cycleCount_eq {l | r < l} x k

/-- **The $q$-analogue for cycles longer than $r$ is a $q$-th power.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $r$ a natural number. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$ and $\operatorname{cyc}(\sigma)$ its number of cycles (fixed points counted as
cycles of length one). Let
$$A^r(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!}
\sum_{\sigma} x^{\operatorname{exc}(\sigma)} q^{\operatorname{cyc}(\sigma)},$$
the inner sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles have
length greater than $r$, and let $A^r(x,u) = A^r(1,x,u)$. If $L$ is a formal power series in
$u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then $A^r(q,x,u) = \exp(qL)$.

This is the paper's $A^r(q,x,u) = (A^r(x,u))^q$, with the power read through the logarithm $L$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 35 (`jis-2025-25.5.7-thm-35`). -/
public theorem rAssociatedPermEGF_q_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF {l | r < l} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x r]
        congr 1))
  rw [hLeq, permExcedanceCycleEGF_congr (isRAssociatedCyclePerm_iff_allCycleLengthsIn r) x q]
  exact master_cycleLengthsIn_q_eq_exp {l | r < l} x q

/-- **Excedance generating function of involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ write $e(\sigma)$ for the number
of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included.
Summing over the involutions $\sigma$ of $\{0, \dots, n-1\}$ (permutations all of whose cycles
have length at most $2$), the following identity of formal power series in $u$ over $R$ holds:
$$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \frac{u^n}{n!} = \exp(q(u + x u^2/2)).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 39 (`jis-2025-25.5.7-cor-39`). -/
public theorem involutionEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2))
        (PowerSeries.exp R) := by
  have h1 := rMinusAssociatedPermEGF_q_eq_exp x q 2 (le_refl 2)
  have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  simpa [Finset.Icc_self, Finset.univ_unique, he, Nat.factorial_two] using h1

/-- **Excedance generating function of fixed-point-free involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ write $e(\sigma)$ for the number
of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included.
Summing over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles have length
exactly $2$, the following identity of formal power series in $u$ over $R$ holds:
$$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \frac{u^n}{n!} = \exp(q x u^2/2).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 41 (`jis-2025-25.5.7-cor-41`). -/
public theorem fixedPointFreeInvolutionEGF_q_eq_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) :
    permExcedanceCycleEGF (IsRCyclePerm 2) x q =
      PowerSeries.subst (PowerSeries.C ((2 : ℚ)⁻¹ • (q * x)) * PowerSeries.X ^ 2)
        (PowerSeries.exp R) := by
  have h1 := rCyclePermEGF_q_eq_exp x q 2 (le_refl 2)
  have he : excedanceCount 1 (default : Equiv.Perm (Fin 1)) = 0 := by decide
  rw [h1]
  congr 1
  simp only [Nat.reduceSub, Finset.univ_unique, Finset.sum_singleton, he, pow_zero, mul_one,
    Nat.factorial_two, Nat.cast_ofNat, ← mul_assoc, ← map_mul, mul_smul_comm]

/-- **Excedance generating function of permutations with $k$ cycles.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x \in R$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of
$\sigma$, fixed points included. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and for $k \ge 0$ let $A_k(x,u)$ be the
same series with the inner sum restricted to the $\sigma$ with $c(\sigma) = k$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 43 (`jis-2025-25.5.7-cor-43`). -/
public theorem permEGF_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • L ^ k := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have hcongr : permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => AllCycleLengthsIn Set.univ n σ ∧ cycleQuotientCount σ = k) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
  rw [hLeq, hcongr]
  exact master_cycleLengthsIn_cycleCount_eq Set.univ x k

/-- **Brenti's excedance and cycle generating function.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of
$\sigma$, fixed points included. Let
$A(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \in R[[u]]$,
the inner sum over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and $A(x,u) = A(1,x,u)$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A(q,x,u) = \exp(qL)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 44 (`jis-2025-25.5.7-cor-44`). -/
public theorem permEGF_q_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ _ => True) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have hcongr : permExcedanceCycleEGF (fun _ _ => True) x q =
      permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x q :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x q
  rw [hLeq, hcongr]
  exact master_cycleLengthsIn_q_eq_exp Set.univ x q

/-- **Permutations with all cycle lengths in a prescribed set.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $\mathcal{R}$ be a finite set of integers, each at
least $2$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$
with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included, and for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects. Then in $R[[u]]$
$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! =
\exp\big(q x \sum_{r \in \mathcal{R}} A_{r-1}(x)\,u^r/r!\big)$, where the inner sum on the left
runs over the permutations $\sigma$ of $n$ objects all of whose cycles, fixed points included,
have length in $\mathcal{R}$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 65 (`jis-2025-25.5.7-thm-65`). -/
public theorem cycleLengthsInEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (ℛ : Finset ℕ) (hℛ : ∀ r ∈ ℛ, 2 ≤ r) :
    permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q =
      PowerSeries.subst
        (PowerSeries.C q * ∑ r ∈ ℛ,
          PowerSeries.C (((r.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
            PowerSeries.X ^ r)
        (PowerSeries.exp R) := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) (ℛ : Set ℕ) x q
  rw [cycleEGF_finset x ℛ hℛ] at h1
  have hcongr : permExcedanceCycleEGF
      (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q =
      permExcedanceCycleEGF (AllCycleLengthsIn (ℛ : Set ℕ)) x q :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x q
  rw [hcongr]
  exact h1

/-- **Permutations avoiding a prescribed set of cycle lengths.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $\mathcal{R}$ be a finite set of integers, each at
least $2$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$
with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included; for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects; and let $A(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$,
summed over all permutations $\sigma$ of $n$ objects. Then in $R[[u]]$
$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! =
A(q,x,u) \exp\big(-q x \sum_{r \in \mathcal{R}} A_{r-1}(x)\,u^r/r!\big)$, where the inner sum on
the left runs over the permutations $\sigma$ of $n$ objects none of whose cycles has length in
$\mathcal{R}$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 67 (`jis-2025-25.5.7-cor-67`). -/
public theorem cycleLengthsNotInEGF_q_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (ℛ : Finset ℕ) (hℛ : ∀ r ∈ ℛ, 2 ≤ r) :
    permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∉ ℛ) x q =
      permExcedanceCycleEGF (fun _ _ => True) x q *
        PowerSeries.subst
          (-(PowerSeries.C q * ∑ r ∈ ℛ,
            PowerSeries.C (((r.factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
              PowerSeries.X ^ r))
          (PowerSeries.exp R) := by
  classical
  have h1 := master_cycleLengthsIn_q_eq_exp (R := R) ((ℛ : Set ℕ)ᶜ) x q
  have h2 := master_cycleLengthsIn_q_eq_exp (R := R) Set.univ x q
  have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x q =
      permExcedanceCycleEGF (fun _ _ => True) x q :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x q
  rw [htrue] at h2
  have hadd := cycleEGF_add_compl x (ℛ : Set ℕ)
  have hsub : cycleEGF (ℛ : Set ℕ)ᶜ x = cycleEGF Set.univ x - cycleEGF (ℛ : Set ℕ) x :=
    eq_sub_of_add_eq' hadd
  have hcongr : permExcedanceCycleEGF
      (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∉ ℛ) x q =
      permExcedanceCycleEGF (AllCycleLengthsIn (ℛ : Set ℕ)ᶜ) x q :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x q
  rw [hcongr, h1, hsub, mul_sub, sub_eq_add_neg,
    subst_exp_add (by simp [constantCoeff_cycleEGF]) (by simp [constantCoeff_cycleEGF]),
    ← h2, cycleEGF_finset x ℛ hℛ]

/-! ### Section D: Separated First Points Derivative Formulas (20 theorems) -/

private theorem sepFam_allCycleLengthsIn_iff (s : ℕ) (S : Set ℕ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (AllCycleLengthsIn S n σ ∧ FirstPointsInDistinctCycles s n σ) ↔
      SepFam s (fun _ => S) S n σ := by
  constructor
  · rintro ⟨hall, hsep⟩; exact ⟨hsep, fun i _ => hall i, fun i _ => hall i⟩
  · rintro ⟨hsep, hhead, htail⟩
    refine ⟨fun i => ?_, hsep⟩
    by_cases hex : ∃ j : Fin n, (j : ℕ) < s ∧ σ.SameCycle i j
    · obtain ⟨j, hj, hsc⟩ := hex
      have hcard : Finset.univ.filter (σ.SameCycle i) = Finset.univ.filter (σ.SameCycle j) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hsc.symm.trans h, fun h => hsc.trans h⟩
      rw [hcard]; exact hhead j hj
    · push Not at hex
      exact htail i hex

/-- **Derivative formula for permutations with cycle lengths at most $r$ and separated first
points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s$ be natural
numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for
its number of excedances (indices $i$ with $\sigma(i) > i$), and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $F(u)$ be the same series with the inner sum restricted to those
$\sigma$ whose first $s$ points are separated. Then the $s$-th derivative of $F$ with respect to
$u$ is
$$F^{(s)}(u) = \left(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\right)^s A^{r-}(x,u).$$

The paper states $r \ge 2$; the case $r = 1$ also holds (both sides are $\exp(u)$), while for
$r = 0$ and $s = 1$ the identity fails (the left side is $0$, the right side $1$).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 17 (`jis-2025-25.5.7-thm-17`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r s : ℕ) (hr : 1 ≤ r) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ)
          x 1) =
      (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
  classical
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1 =
      permExcedanceCycleEGF (SepFam s (fun _ => {l | l ≤ r}) {l | l ≤ r}) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | l ≤ r} n σ)) x 1
  rw [heq, master_separated_q_iterate_derivative, one_pow, map_one, one_mul, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_Iic x r hr,
    permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]

/-- **Derivative formula for permutations with cycle lengths at most $r$, $k$ cycles and
separated first points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let
$r, s, k$ be natural numbers with $r \ge 1$ and $s \le k$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points included, and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $F(u)$ be the same series with the inner sum restricted to those
$\sigma$ with $c(\sigma) = k$ whose first $s$ points are separated. If $L \in R[[u]]$ has zero
constant term and $\exp(L) = A^{r-}(x,u)$, where $\exp$ of a series with zero constant term is
its substitution into the exponential series, then the $s$-th derivative of $F$ with respect to
$u$ is
$$F^{(s)}(u) = \Big(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\Big)^s \frac{L^{k-s}}{(k-s)!}.$$

The hypothesis $r \ge 1$ is needed: for $r = 0$ and $s = k = 1$ the left side is $0$ and the
right side is $1$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 18 (`jis-2025-25.5.7-thm-18`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 1 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  classical
  have hLeq : L = cycleEGF {l | l ≤ r} x := by
    refine eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _) ?_
    rw [hL, permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]
    have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {l | l ≤ r} x 1
    simpa using h1
  have heq : permExcedanceCycleEGF
      (fun n σ => (IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
        cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun _ => {l | l ≤ r}) {l | l ≤ r} n σ ∧ cycleQuotientCount σ = k)
        x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => and_congr_left fun _ =>
      (and_congr_left fun _ => isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | l ≤ r} n σ)) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_Iic x r hr, master_cycleLengthsIn_cycleCount_eq, hLeq]

/-- **Cycle-weighted derivative formula for permutations with cycle lengths at most $r$ and
separated first points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let
$r, s$ be natural numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$
write $e(\sigma)$ for its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$
for its number of cycles, fixed points included, and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let
$F(u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum over the
permutations $\sigma$ of $\{0, \dots, n-1\}$ with all cycles of at most $r$ elements whose first
$s$ points are separated. If $L \in R[[u]]$ has zero constant term and $\exp(L) = A^{r-}(x,u)$,
where $\exp$ of a series with zero constant term is its substitution into the exponential
series, then the $s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = q^s \left(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\right)^s \exp(qL).$$

The hypothesis $r \ge 1$ is needed: for $r = 0$ and $s = 1$ the left side is $0$ and the right
side is $q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 19 (`jis-2025-25.5.7-thm-19`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ)
          x q) =
      PowerSeries.C (q ^ s) *
        (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF {l | l ≤ r} x := by
    refine eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _) ?_
    rw [hL, permExcedanceCycleEGF_congr (isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]
    have h1 := master_cycleLengthsIn_q_eq_exp (R := R) {l | l ≤ r} x 1
    simpa using h1
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q =
      permExcedanceCycleEGF (SepFam s (fun _ => {l | l ≤ r}) {l | l ≤ r}) x q :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRMinusAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | l ≤ r} n σ)) x q
  rw [heq, master_separated_q_iterate_derivative, Finset.prod_const, Finset.card_range,
    derivative_cycleEGF_Iic x r hr, master_cycleLengthsIn_q_eq_exp, hLeq]

/-- **Derivative formula for $r$-cycle permutations with separated first points.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s$ be natural numbers with $r \ge 2$.
For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances
(indices $i$ with $\sigma(i) > i$), and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call
$\sigma$ an $r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly
$r$ elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$
lie in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(u)$ be the same series
with the inner sum restricted to those $\sigma$ whose first $s$ points are separated. Then the
$s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s A^{(r)}(x,u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 27 (`jis-2025-25.5.7-thm-27`). -/
public theorem rCyclePermEGF_firstPoints_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r s : ℕ) (hr : 2 ≤ r) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1) =
      PowerSeries.C (x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        permExcedanceCycleEGF (IsRCyclePerm r) x 1 := by
  classical
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1 =
      permExcedanceCycleEGF (SepFam s (fun _ => {r}) {r}) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {r} n σ)) x 1
  rw [heq, master_separated_q_iterate_derivative, one_pow, map_one, one_mul, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_singleton x r hr, mul_pow, ← map_pow,
    permExcedanceCycleEGF_congr (isRCyclePerm_iff_allCycleLengthsIn r) x 1]

/-- **Derivative formula for $r$-cycle permutations with $k$ cycles and separated first points.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s, k$ be natural numbers
with $r \ge 2$ and $s \le k$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$
for its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of
cycles, fixed points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call
$\sigma$ an $r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly
$r$ elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$
lie in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(u)$ be the same series
with the inner sum restricted to those $\sigma$ with $c(\sigma) = k$ whose first $s$ points are
separated. If $L \in R[[u]]$ has zero constant term and $\exp(L) = A^{(r)}(x,u)$, where $\exp$ of
a series with zero constant term is its substitution into the exponential series, then the
$s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 28 (`jis-2025-25.5.7-thm-28`). -/
public theorem rCyclePermEGF_firstPoints_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 2 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      PowerSeries.C (x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  classical
  have hLeq : L = cycleEGF {r} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by rw [rCyclePermEGF_eq_exp x r hr, cycleEGF_singleton x r hr]))
  have heq : permExcedanceCycleEGF
      (fun n σ => (IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
        cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun _ => {r}) {r} n σ ∧ cycleQuotientCount σ = k) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => and_congr_left fun _ =>
      (and_congr_left fun _ => isRCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {r} n σ)) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_singleton x r hr, mul_pow, ← map_pow,
    master_cycleLengthsIn_cycleCount_eq, hLeq]

/-- **Cycle-weighted derivative formula for $r$-cycle permutations with separated first points.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let $r, s$ be natural numbers
with $r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its
number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of cycles,
fixed points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call $\sigma$ an
$r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly $r$
elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$ lie
in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$F(u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum over the
$r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$ whose first $s$ points are separated. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A^{(r)}(x,u)$, where $\exp$ of a series
with zero constant term is its substitution into the exponential series, then the $s$-th
derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = q^s x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 29 (`jis-2025-25.5.7-thm-29`). -/
public theorem rCyclePermEGF_firstPoints_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 2 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF {r} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by rw [rCyclePermEGF_eq_exp x r hr, cycleEGF_singleton x r hr]))
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q =
      permExcedanceCycleEGF (SepFam s (fun _ => {r}) {r}) x q :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {r} n σ)) x q
  rw [heq, master_separated_q_iterate_derivative, Finset.prod_const, Finset.card_range,
    derivative_cycleEGF_singleton x r hr, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
    master_cycleLengthsIn_q_eq_exp, hLeq]

/-- **Iterated derivative for cycles longer than $r$ with $s$ points in distinct cycles.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r$, $s$ be natural numbers with
$r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be
the number of points $i$ with $\sigma(i) > i$, let
$A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations of
$\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let $A^r(x,u)$ be the
series $\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$ with the inner sum
over the permutations of $\{0, \dots, n-1\}$ all of whose cycles (fixed points counted as
cycles of length one) have length greater than $r$, and let $[A^r(x,u)]_s$ be the same series
with the inner sum further restricted to the permutations whose points among
$0, \dots, s-1$ lie in pairwise distinct cycles. Then the $s$-th formal derivative in $u$
satisfies
$$\frac{\partial^s}{\partial u^s} [A^r(x,u)]_s =
x^s \left(A(x,u) - \sum_{n=0}^{r-1} \frac{A_n(x)\, u^n}{n!}\right)^s A^r(x,u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 36 (`jis-2025-25.5.7-thm-36`). -/
public theorem rAssociatedPermEGF_firstPoints_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r s : ℕ) (hr : 1 ≤ r) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1) =
      PowerSeries.C (x ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) ^ s *
        permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1 := by
  classical
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x 1 =
      permExcedanceCycleEGF (SepFam s (fun _ => {l | r < l}) {l | r < l}) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | r < l} n σ)) x 1
  rw [heq, master_separated_q_iterate_derivative, one_pow, map_one, one_mul, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_Ioi x r hr, mul_pow, ← map_pow,
    permExcedanceCycleEGF_congr (isRAssociatedCyclePerm_iff_allCycleLengthsIn r) x 1]

/-- **Iterated derivative for $k$ cycles longer than $r$ with $s$ points in distinct cycles.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r$, $s$, $k$ be natural
numbers with $r \ge 1$ and $s \le k$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$\operatorname{exc}(\sigma)$ be the number of points $i$ with $\sigma(i) > i$, let
$A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations of
$\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let $A^r(x,u)$ be the
series $\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$ with the inner sum
over the permutations of $\{0, \dots, n-1\}$ all of whose cycles (fixed points counted as
cycles of length one) have length greater than $r$, and let $[A^r_k(x,u)]_s$ be the same
series with the inner sum further restricted to the permutations that have exactly $k$ cycles
and whose points among $0, \dots, s-1$ lie in pairwise distinct cycles. If $L$ is a formal
power series in $u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then the $s$-th formal
derivative in $u$ satisfies
$$\frac{\partial^s}{\partial u^s} [A^r_k(x,u)]_s =
x^s \left(A(x,u) - \sum_{n=0}^{r-1} \frac{A_n(x)\, u^n}{n!}\right)^s \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 37 (`jis-2025-25.5.7-thm-37`). -/
public theorem rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 1 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      PowerSeries.C (x ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  classical
  have hLeq : L = cycleEGF {l | r < l} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x r]
        congr 1))
  have heq : permExcedanceCycleEGF
      (fun n σ => (IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
        cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun _ => {l | r < l}) {l | r < l} n σ ∧ cycleQuotientCount σ = k)
        x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => and_congr_left fun _ =>
      (and_congr_left fun _ => isRAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | r < l} n σ)) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk, Finset.prod_const,
    Finset.card_range, derivative_cycleEGF_Ioi x r hr, mul_pow, ← map_pow,
    master_cycleLengthsIn_cycleCount_eq, hLeq]

/-- **Iterated derivative of the $q$-analogue for cycles longer than $r$, $s$ points apart.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let $r$, $s$ be natural
numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$\operatorname{exc}(\sigma)$ be the number of points $i$ with $\sigma(i) > i$ and
$\operatorname{cyc}(\sigma)$ its number of cycles (fixed points counted as cycles of length
one), let $A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations
of $\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let $A^r(x,u)$ be the
series $\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$ with the inner sum
over the permutations of $\{0, \dots, n-1\}$ all of whose cycles have length greater than $r$,
and let $[A^r(q,x,u)]_s$ be the series
$\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} q^{\operatorname{cyc}(\sigma)} u^n/n!$
with the inner sum over the permutations of $\{0, \dots, n-1\}$ all of whose cycles have length
greater than $r$ and whose points among $0, \dots, s-1$ lie in pairwise distinct cycles. If $L$
is a formal power series in $u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then the
$s$-th formal derivative in $u$ satisfies
$$\frac{\partial^s}{\partial u^s} [A^r(q,x,u)]_s =
q^s x^s \left(A(x,u) - \sum_{n=0}^{r-1} \frac{A_n(x)\, u^n}{n!}\right)^s \exp(qL).$$

The factor $\exp(qL)$ is the paper's $(A^r(x,u))^q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 38 (`jis-2025-25.5.7-thm-38`). -/
public theorem rAssociatedPermEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF {l | r < l} x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x r]
        congr 1))
  have heq : permExcedanceCycleEGF
      (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q =
      permExcedanceCycleEGF (SepFam s (fun _ => {l | r < l}) {l | r < l}) x q :=
    permExcedanceCycleEGF_congr (fun n σ =>
      (and_congr_left fun _ => isRAssociatedCyclePerm_iff_allCycleLengthsIn r n σ).trans
        (sepFam_allCycleLengthsIn_iff s {l | r < l} n σ)) x q
  rw [heq, master_separated_q_iterate_derivative, Finset.prod_const, Finset.card_range,
    derivative_cycleEGF_Ioi x r hr, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
    master_cycleLengthsIn_q_eq_exp, hLeq]

/-- **Derivative formula for permutations whose first $s$ points lie in distinct cycles.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $s \in \mathbb{N}$. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $A_{[s]}(x,u)$ be the same series
with the inner sum restricted to the $\sigma$ in which no two distinct points less than $s$ lie
in the same cycle. Then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} A_{[s]}(x,u) = \bigl(A(x,u) \exp((x-1)u)\bigr)^s A(x,u),$$
where $\exp(F) = \sum_{m \ge 0} F^m/m!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 45 (`jis-2025-25.5.7-cor-45`). -/
public theorem permEGF_firstPoints_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles s) x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  classical
  have heq : permExcedanceCycleEGF (FirstPointsInDistinctCycles s) x 1 =
      permExcedanceCycleEGF (SepFam s (fun _ => Set.univ) Set.univ) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x 1
  have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
  rw [heq, master_separated_q_iterate_derivative, one_pow, map_one, one_mul, Finset.prod_const,
    Finset.card_range, (derivative_cycleEGF_univ x).2, htrue]

/-- **Derivative formula for permutations with $k$ cycles whose first $s$ points lie in distinct
cycles.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $s \le k$ natural numbers.
For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with
$\sigma(i) > i$ and $c(\sigma)$ the number of cycles of $\sigma$, fixed points included. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $A_{[s],k}(x,u)$ be the same
series with the inner sum restricted to the $\sigma$ with $c(\sigma) = k$ in which no two
distinct points less than $s$ lie in the same cycle. If $L \in R[[u]]$ has zero constant term
and $\exp(L) = A(x,u)$, where $\exp(F) = \sum_{m \ge 0} F^m/m!$, then the $s$-th derivative in
$u$ is
$$\frac{d^s}{du^s} A_{[s],k}(x,u) =
\bigl(A(x,u) \exp((x-1)u)\bigr)^s \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 46 (`jis-2025-25.5.7-cor-46`). -/
public theorem permEGF_firstPoints_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (s k : ℕ) (hk : s ≤ k) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => FirstPointsInDistinctCycles s n σ ∧ cycleQuotientCount σ = k) x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have heq : permExcedanceCycleEGF
      (fun n σ => FirstPointsInDistinctCycles s n σ ∧ cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun _ => Set.univ) Set.univ n σ ∧ cycleQuotientCount σ = k) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk, Finset.prod_const,
    Finset.card_range, (derivative_cycleEGF_univ x).2, master_cycleLengthsIn_cycleCount_eq, hLeq]

/-- **$q$-analogue of the derivative formula for permutations whose first $s$ points lie in
distinct cycles.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$ and
$s \in \mathbb{N}$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the
number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of $\sigma$, fixed points
included. Let $A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$,
the inner sum over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$A_{[s]}(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, the
inner sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ in which no two distinct points
less than $s$ lie in the same cycle. If $L \in R[[u]]$ has zero constant term and
$\exp(L) = A(x,u)$, where $\exp(F) = \sum_{m \ge 0} F^m/m!$, then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} A_{[s]}(q,x,u) = q^s \bigl(A(x,u) \exp((x-1)u)\bigr)^s \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 47 (`jis-2025-25.5.7-cor-47`). -/
public theorem permEGF_firstPoints_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles s) x q) =
      PowerSeries.C (q ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have heq : permExcedanceCycleEGF (FirstPointsInDistinctCycles s) x q =
      permExcedanceCycleEGF (SepFam s (fun _ => Set.univ) Set.univ) x q :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x q
  rw [heq, master_separated_q_iterate_derivative, Finset.prod_const, Finset.card_range,
    (derivative_cycleEGF_univ x).2, master_cycleLengthsIn_q_eq_exp, hLeq]

/-- **Derangements whose first $s$ points lie in distinct cycles.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be
its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of
cycles, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n!$,
summed over all permutations $\sigma$ of $n$ objects, and let $L \in R[[u]]$ have constant term
$0$ and satisfy $\exp L = A(x,u)$. Let
$D_s(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum
over the derangements $\sigma$ of $n$ objects (permutations without fixed points) in which the
first $s$ points (all points, if $n < s$) lie in pairwise distinct cycles. Then the $s$-th
derivative of $D_s$ with respect to $u$ equals $q^s x^s (A(x,u) - 1)^s \exp\big(q\,(L - u)\big)$,
which is the paper's $q^s x^s (A(x,u) - 1)^s (A(x,u) e^{-u})^q$ with the power read through $L$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 51 (`jis-2025-25.5.7-cor-51`). -/
public theorem derangementEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) * (permExcedanceCycleEGF (fun _ _ => True) x 1 - 1) ^ s *
        PowerSeries.subst (PowerSeries.C q * (L - PowerSeries.X)) (PowerSeries.exp R) := by
  have h1 := rAssociatedPermEGF_firstPoints_q_iterate_derivative x q 1 s (le_refl 1)
    (L - PowerSeries.X) (by simp [hL0]) (by
      rw [sub_eq_add_neg, subst_exp_add hL0 (by simp), hL, rAssociatedPermEGF_eq x 1 (le_refl 1)]
      simp)
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  simpa [Finset.range_one, Finset.univ_unique, he] using h1

/-- **Excedance generating function of s-fixed-points permutations.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x \in R$ and $s$ a natural number. Call a permutation $\sigma$ of
$\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$ is less than
$s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$
for the number of $i$ with $\sigma(i) > i$, let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma}
x^{e(\sigma)} u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(x,u)$ be
the same series restricted to the $s$-fixed-points permutations. Then, as formal power series in
$u$ over $R$,
$$\frac{d^s}{du^s} F(x,u) = \left(A(x,u) \exp((x-1)u)\right)^s A(x,u) \exp(-u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 57 (`jis-2025-25.5.7-thm-57`). -/
public theorem fixedPointsPermEGF_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
          x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst (-PowerSeries.X) (PowerSeries.exp R) := by
  classical
  rw [permExcedanceCycleEGF_congr (fixedPointsLessThanS_iff_sepFam s) x 1,
    master_separated_q_iterate_derivative, one_pow, map_one, one_mul, Finset.prod_const,
    Finset.card_range, (derivative_cycleEGF_univ x).2,
    ← permExcedanceCycleEGF_congr (isRAssociatedCyclePerm_iff_allCycleLengthsIn 1) x 1,
    rAssociatedPermEGF_eq x 1 (le_refl 1)]
  simp [mul_assoc]

/-- **Excedance generating function of s-fixed-points permutations with k cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$, and $s \le k$ natural numbers. Call a permutation
$\sigma$ of $\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$
is less than $s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write
$e(\sigma)$ for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles
of $\sigma$, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)}
u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F_k(x,u)$ be the same
series restricted to the $s$-fixed-points permutations with $c(\sigma) = k$. Then for every
formal power series $L$ in $u$ over $R$ with zero constant term and $\exp(L) = A(x,u)$,
$$\frac{d^s}{du^s} F_k(x,u) = \left(A(x,u) \exp((x-1)u)\right)^s \frac{(L - u)^{k-s}}{(k-s)!}.$$

Here $L - u$ is the paper's $\ln(A(x,u) \exp(-u))$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 58 (`jis-2025-25.5.7-thm-58`). -/
public theorem fixedPointsPermEGF_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (s k : ℕ) (hk : s ≤ k) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => ((∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧
            FirstPointsInDistinctCycles s n σ) ∧ cycleQuotientCount σ = k) x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • (L - PowerSeries.X) ^ (k - s)) := by
  classical
  have hLeq : L - PowerSeries.X = cycleEGF {l | 1 < l} x := by
    refine eq_of_subst_exp_eq (by simp [hL0]) (constantCoeff_cycleEGF _ _) ?_
    have h1 : permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ 1 + 1 ≤ n) x 1 =
        cycleEGF {l | 1 < l} x :=
      permExcedanceCycleEGF_congr
        (fun _ _ => by simp only [Set.mem_ofPred_eq]; exact and_congr_right fun _ => by omega) x 1
    rw [sub_eq_add_neg, subst_exp_add hL0 (by simp), hL, ← h1,
      exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x 1, rAssociatedPermEGF_eq x 1 (le_refl 1)]
    simp
  have heq : permExcedanceCycleEGF
      (fun n σ => ((∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧
        FirstPointsInDistinctCycles s n σ) ∧ cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun _ => Set.univ) {l | 1 < l} n σ ∧ cycleQuotientCount σ = k)
        x 1 :=
    permExcedanceCycleEGF_congr (fun n σ =>
      and_congr_left fun _ => fixedPointsLessThanS_iff_sepFam s n σ) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk, Finset.prod_const,
    Finset.card_range, (derivative_cycleEGF_univ x).2, master_cycleLengthsIn_cycleCount_eq, hLeq]

/-- **Cycle-counting excedance generating function of s-fixed-points permutations.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x, q \in R$ and $s$ a natural number. Call a permutation
$\sigma$ of $\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$
is less than $s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write
$e(\sigma)$ for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles
of $\sigma$, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)}
u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$F(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$ over the
$s$-fixed-points permutations $\sigma$ of $\{0, \dots, n-1\}$. Then for every formal power series
$L$ in $u$ over $R$ with zero constant term and $\exp(L) = A(x,u)$,
$$\frac{d^s}{du^s} F(q,x,u) = q^s \left(A(x,u) \exp((x-1)u)\right)^s \exp(qL) \exp(-qu).$$

Here $\exp(qL)$ is the paper's $(A(x,u))^q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 59 (`jis-2025-25.5.7-thm-59`). -/
public theorem fixedPointsPermEGF_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
          x q) =
      PowerSeries.C (q ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) *
        PowerSeries.subst (-(PowerSeries.C q * PowerSeries.X)) (PowerSeries.exp R) := by
  classical
  have hLeq : L - PowerSeries.X = cycleEGF {l | 1 < l} x := by
    refine eq_of_subst_exp_eq (by simp [hL0]) (constantCoeff_cycleEGF _ _) ?_
    have h1 : permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ 1 + 1 ≤ n) x 1 =
        cycleEGF {l | 1 < l} x :=
      permExcedanceCycleEGF_congr
        (fun _ _ => by simp only [Set.mem_ofPred_eq]; exact and_congr_right fun _ => by omega) x 1
    rw [sub_eq_add_neg, subst_exp_add hL0 (by simp), hL, ← h1,
      exp_circularRPlusPermEGF_eq_rAssociatedPermEGF x 1, rAssociatedPermEGF_eq x 1 (le_refl 1)]
    simp
  rw [permExcedanceCycleEGF_congr (fixedPointsLessThanS_iff_sepFam s) x q,
    master_separated_q_iterate_derivative, Finset.prod_const, Finset.card_range,
    (derivative_cycleEGF_univ x).2, master_cycleLengthsIn_q_eq_exp, ← hLeq,
    show PowerSeries.C q * (L - PowerSeries.X) =
      PowerSeries.C q * L + -(PowerSeries.C q * PowerSeries.X) by ring,
    subst_exp_add (by simp [hL0]) (by simp)]
  ring

/-- **Derivative formula for prescribed cycle lengths through the first $s$ points.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$, $s \in \mathbb{N}$ and
$r : \mathbb{N} \to \mathbb{N}$ with $r(i) \ge 2$ for all $i < s$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$, and for $m \ge 0$
let $A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of
$\{0, \dots, m-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F(x,u)$ be the same series with
the inner sum restricted to the $\sigma$ in which no two distinct points less than $s$ lie in
the same cycle and each point $i < s$ lies in a cycle of length $r(i)$. Then the $s$-th
derivative in $u$ is
$$\frac{d^s}{du^s} F(x,u) = x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) A(x,u).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 62 (`jis-2025-25.5.7-thm-62`). -/
public theorem prescribedCyclePermEGF_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) x 1) =
      PowerSeries.C (x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  classical
  have heq : permExcedanceCycleEGF
      (fun n σ => FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
        (Finset.univ.filter (σ.SameCycle i)).card = r i) x 1 =
      permExcedanceCycleEGF (SepFam s (fun i => {r i}) Set.univ) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x 1
  have htrue : permExcedanceCycleEGF (AllCycleLengthsIn Set.univ) x 1 =
      permExcedanceCycleEGF (fun _ _ => True) x 1 :=
    permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
  rw [heq, master_separated_q_iterate_derivative, one_pow, map_one, one_mul, htrue]
  congr 1
  calc
    ∏ i ∈ Finset.range s, PowerSeries.derivative (R := R) (cycleEGF {r i} x)
      = ∏ i ∈ Finset.range s, (PowerSeries.C x *
          (PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1))) :=
        Finset.prod_congr rfl fun i hi =>
          derivative_cycleEGF_singleton x (r i) (hr i (Finset.mem_range.mp hi))
    _ = PowerSeries.C (x ^ s) * ∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]

/-- **Derivative formula for prescribed cycle lengths through the first $s$ points, with $k$
cycles.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, $s \le k$ natural numbers
and $r : \mathbb{N} \to \mathbb{N}$ with $r(i) \ge 2$ for all $i < s$. For a permutation $\sigma$
of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$
the number of cycles of $\sigma$, fixed points included, and for $m \ge 0$ let
$A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of $\{0, \dots, m-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F_k(x,u)$ be the same series with
the inner sum restricted to the $\sigma$ with $c(\sigma) = k$ in which no two distinct points
less than $s$ lie in the same cycle and each point $i < s$ lies in a cycle of length $r(i)$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(G) = \sum_{m \ge 0} G^m/m!$, then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} F_k(x,u) = x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 63 (`jis-2025-25.5.7-thm-63`). -/
public theorem prescribedCyclePermEGF_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (s k : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i)
    (hk : s ≤ k) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧ cycleQuotientCount σ = k)
          x 1) =
      PowerSeries.C (x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have heq : permExcedanceCycleEGF
      (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
        (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧ cycleQuotientCount σ = k) x 1 =
      permExcedanceCycleEGF
        (fun n σ => SepFam s (fun i => {r i}) Set.univ n σ ∧ cycleQuotientCount σ = k) x 1 :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x 1
  rw [heq, master_separated_cycleCount_iterate_derivative s k hk,
    master_cycleLengthsIn_cycleCount_eq, hLeq]
  congr 1
  calc
    ∏ i ∈ Finset.range s, PowerSeries.derivative (R := R) (cycleEGF {r i} x)
      = ∏ i ∈ Finset.range s, (PowerSeries.C x *
          (PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1))) :=
        Finset.prod_congr rfl fun i hi =>
          derivative_cycleEGF_singleton x (r i) (hr i (Finset.mem_range.mp hi))
    _ = PowerSeries.C (x ^ s) * ∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]

/-- **$q$-analogue of the derivative formula for prescribed cycle lengths through the first $s$
points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, $s \in \mathbb{N}$ and
$r : \mathbb{N} \to \mathbb{N}$ with $r(i) \ge 2$ for all $i < s$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$
the number of cycles of $\sigma$, fixed points included, and for $m \ge 0$ let
$A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of $\{0, \dots, m-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$F(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ in which no two distinct points less
than $s$ lie in the same cycle and each point $i < s$ lies in a cycle of length $r(i)$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(G) = \sum_{m \ge 0} G^m/m!$, then the $s$-th derivative in $u$ is
$$\frac{d^s}{du^s} F(q,x,u) = q^s x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 64 (`jis-2025-25.5.7-thm-64`). -/
public theorem prescribedCyclePermEGF_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have hLeq : L = cycleEGF Set.univ x :=
    eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _)
      (hL.trans (by
        rw [← exp_circularPermEGF_eq_permEGF x]
        congr 1
        exact permExcedanceCycleEGF_congr (fun _ _ => by simp) x 1))
  have heq : permExcedanceCycleEGF
      (fun n σ => FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
        (Finset.univ.filter (σ.SameCycle i)).card = r i) x q =
      permExcedanceCycleEGF (SepFam s (fun i => {r i}) Set.univ) x q :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam]) x q
  rw [heq, master_separated_q_iterate_derivative, master_cycleLengthsIn_q_eq_exp, hLeq]
  congr 1
  calc
    PowerSeries.C (q ^ s) *
        ∏ i ∈ Finset.range s, PowerSeries.derivative (R := R) (cycleEGF {r i} x)
      = PowerSeries.C (q ^ s) *
          ∏ i ∈ Finset.range s, (PowerSeries.C x *
            (PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
              ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
              PowerSeries.X ^ (r i - 1))) := by
        congr 1
        exact Finset.prod_congr rfl fun i hi =>
          derivative_cycleEGF_singleton x (r i) (hr i (Finset.mem_range.mp hi))
    _ = PowerSeries.C (q ^ s * x ^ s) * ∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc,
          ← map_pow, ← map_mul]

/-- **$q$-analogue of the derivative formula for prescribed cycle lengths through the first $s$
points, other cycle lengths in a set $\mathcal{R}$.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, $s \in \mathbb{N}$, $r : \mathbb{N} \to \mathbb{N}$ with
$r(i) \ge 2$ for all $i < s$, and $\mathcal{R}$ a finite set of natural numbers, each at least
$2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with
$\sigma(i) > i$ and $c(\sigma)$ the number of cycles of $\sigma$, fixed points included, and for
$m \ge 0$ let $A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of
$\{0, \dots, m-1\}$. Let $B(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)}$,
the inner sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed
points included) have length in $\mathcal{R}$. Let
$F(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ in which no two distinct points less
than $s$ lie in the same cycle, each point $i < s$ lies in a cycle of length $r(i)$, and every
cycle containing no point less than $s$ has length in $\mathcal{R}$. If $L \in R[[u]]$ has zero
constant term and $\exp(L) = B(x,u)$, where $\exp(G) = \sum_{m \ge 0} G^m/m!$, then the $s$-th
derivative in $u$ is
$$\frac{d^s}{du^s} F(q,x,u) = q^s x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 66 (`jis-2025-25.5.7-thm-66`). -/
public theorem prescribedCycleLengthsInEGF_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i)
    (ℛ : Finset ℕ) (hℛ : ∀ m ∈ ℛ, 2 ≤ m) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧
            ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
              (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  classical
  have _ := hℛ
  have hLeq : L = cycleEGF (ℛ : Set ℕ) x := by
    refine eq_of_subst_exp_eq hL0 (constantCoeff_cycleEGF _ _) ?_
    have hcongr : permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x 1 =
        permExcedanceCycleEGF (AllCycleLengthsIn (ℛ : Set ℕ)) x 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp [AllCycleLengthsIn]) x 1
    rw [hL, hcongr]
    have h1 := master_cycleLengthsIn_q_eq_exp (R := R) (ℛ : Set ℕ) x 1
    rw [map_one, one_mul] at h1
    exact h1
  have heq : permExcedanceCycleEGF
      (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
        (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧
        ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
          (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q =
      permExcedanceCycleEGF (SepFam s (fun i => {r i}) (ℛ : Set ℕ)) x q :=
    permExcedanceCycleEGF_congr (fun n σ => by simp [SepFam, and_assoc]) x q
  rw [heq, master_separated_q_iterate_derivative, master_cycleLengthsIn_q_eq_exp, hLeq]
  congr 1
  calc
    PowerSeries.C (q ^ s) *
        ∏ i ∈ Finset.range s, PowerSeries.derivative (R := R) (cycleEGF {r i} x)
      = PowerSeries.C (q ^ s) *
          ∏ i ∈ Finset.range s, (PowerSeries.C x *
            (PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
              ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
              PowerSeries.X ^ (r i - 1))) := by
        congr 1
        exact Finset.prod_congr rfl fun i hi =>
          derivative_cycleEGF_singleton x (r i) (hr i (Finset.mem_range.mp hi))
    _ = PowerSeries.C (q ^ s * x ^ s) * ∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc,
          ← map_pow, ← map_mul]

/-! ### Section E: Involution Coefficient Extractions (Corollaries 40 & 42) -/

/-- **Excedances and cycles of fixed-point-free involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$ and $n \ge 0$. For a permutation $\sigma$ write $e(\sigma)$ for
the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points
included. Summing over the permutations $\sigma$ of $\{0, \dots, 2n-1\}$ all of whose cycles have
length exactly $2$,
$$\sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} = \frac{(2n)!}{2^n\, n!}\, q^n x^n.$$

The paper prints the right-hand side as a sum over $j = 0, \dots, n$ of a summand free of $j$,
which is $n + 1$ times too large (for $n = 1$ the only such involution, $(0\,1)$, has weight
$q x$); the single term is the reading forced by Corollary 41, $\exp(q x u^2/2)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 42 (`jis-2025-25.5.7-cor-42`). -/
public theorem fixedPointFreeInvolution_excedance_cycle_sum {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (n : ℕ) :
    ∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 (2 * n)),
        x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
      (((2 * n).factorial : ℚ) / (2 ^ n * n.factorial)) • (q ^ n * x ^ n) := by
  have hc := congrArg (PowerSeries.coeff (2 * n)) (fixedPointFreeInvolutionEGF_q_eq_exp x q)
  rw [coeff_permExcedanceCycleEGF, coeff_subst_C_mul_X_pow_exp _ 2 (by omega) (2 * n),
    ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left _ (by omega)] at hc
  have hmul := congrArg (((2 * n).factorial : ℚ) • ·) hc
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))),
    one_smul, smul_pow, smul_smul, smul_smul, mul_pow] at hmul
  rw [hmul]
  congr 1
  have h1 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_pow]
  field_simp

/-- **Excedances and cycles of involutions.** Let $R$ be a commutative $\mathbb{Q}$-algebra,
$x, q \in R$ and $n \ge 0$. For a permutation $\sigma$ write $e(\sigma)$ for its number of
excedances (the $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points
included. For each $m$ let
$W(m) = \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, summed over the involutions $\sigma$ of
$\{0, \dots, m-1\}$ (permutations all of whose cycles have length at most $2$). Then
$$W(2n) = \sum_{k=0}^{n} \frac{(2n)!}{2^{n-k} (2k)! (n-k)!} q^{n+k} x^{n-k}$$
and
$$W(2n+1) = \sum_{k=0}^{n} \frac{(2n+1)!}{2^{n-k} (2k+1)! (n-k)!} q^{n+k+1} x^{n-k}.$$

The paper prints the summation index as $j$ while the summands use $k$; the sums are read over
$k$, as forced by Corollary 39: an involution of $2n$ (resp. $2n+1$) points with $n - k$
two-cycles has $2k$ (resp. $2k+1$) fixed points.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`). -/
public theorem involution_excedance_cycle_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n)),
        x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n).factorial : ℚ) / (2 ^ (n - k) * (2 * k).factorial * (n - k).factorial)) •
          (q ^ (n + k) * x ^ (n - k))) ∧
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n + 1)),
        x ^ excedanceCount (2 * n + 1) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n + 1).factorial : ℚ) /
            (2 ^ (n - k) * (2 * k + 1).factorial * (n - k).factorial)) •
          (q ^ (n + k + 1) * x ^ (n - k)) := by
  have hprod : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q =
      PowerSeries.subst (PowerSeries.C q * PowerSeries.X) (PowerSeries.exp R) *
        PowerSeries.subst (PowerSeries.C ((2 : ℚ)⁻¹ • (q * x)) * PowerSeries.X ^ 2)
          (PowerSeries.exp R) := by
    rw [involutionEGF_q_eq_exp, mul_add, subst_exp_add (by simp) (by simp)]
    congr 2
    rw [← mul_assoc, ← map_mul, mul_smul_comm]
  have hgen : ∀ N : ℕ,
      ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 N),
          x ^ excedanceCount N σ * q ^ cycleQuotientCount σ =
        ∑ j ∈ Finset.range (N + 1),
          if 2 ∣ N - j then
            ((N.factorial : ℚ) /
                (2 ^ ((N - j) / 2) * j.factorial * ((N - j) / 2).factorial)) •
              (q ^ (j + (N - j) / 2) * x ^ ((N - j) / 2))
          else 0 := by
    intro N
    have hc := congrArg (PowerSeries.coeff N) hprod
    rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    have hmul := congrArg ((N.factorial : ℚ) • ·) hc
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)),
      one_smul, Finset.smul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := coeff_subst_C_mul_X_pow_exp q 1 (le_refl 1) j
    have h2 := coeff_subst_C_mul_X_pow_exp ((2 : ℚ)⁻¹ • (q * x)) 2 (by omega) (N - j)
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one] at h1
    rw [h1, h2]
    by_cases hdiv : 2 ∣ N - j
    · rw [ite_eq_left hdiv, ite_eq_left hdiv, smul_pow, mul_pow,
        smul_mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, ← mul_assoc (q ^ j), ← pow_add]
      congr 1
      have h2ne : (2 : ℚ) ^ ((N - j) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hjne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hkne : (((N - j) / 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [inv_pow]
      field_simp
    · rw [ite_eq_right hdiv, ite_eq_right hdiv, mul_zero, smul_zero]
  constructor
  · rw [hgen (2 * n), ← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
    · intro j hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      obtain ⟨har, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbr, hb2⟩ := Finset.mem_filter.mp hb
      have := Finset.mem_range.mp har; have := Finset.mem_range.mp hbr
      dsimp only at *
      omega
    · intro k hk
      have hkn := Finset.mem_range.mp hk
      refine ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨n - k, by omega⟩⟩,
        by dsimp only; omega⟩
    · intro j hj
      obtain ⟨hjr, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hj
      have hle := Finset.mem_range.mp hjr
      have hj_eq : 2 * (j / 2) = j := by omega
      have ht_eq : (2 * n - j) / 2 = n - j / 2 := by omega
      have hadd : j + (2 * n - j) / 2 = n + j / 2 := by omega
      rw [hadd, ht_eq, hj_eq]
  · rw [hgen (2 * n + 1), ← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
    · intro j hj
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      obtain ⟨har, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbr, hb2⟩ := Finset.mem_filter.mp hb
      have := Finset.mem_range.mp har; have := Finset.mem_range.mp hbr
      dsimp only at *
      omega
    · intro k hk
      have hkn := Finset.mem_range.mp hk
      refine ⟨2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨n - k, by omega⟩⟩, by dsimp only; omega⟩
    · intro j hj
      obtain ⟨hjr, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hj
      have hle := Finset.mem_range.mp hjr
      have hj_eq : 2 * (j / 2) + 1 = j := by omega
      have ht_eq : (2 * n + 1 - j) / 2 = n - j / 2 := by omega
      have hadd : j + (2 * n + 1 - j) / 2 = n + j / 2 + 1 := by omega
      rw [hadd, ht_eq, hj_eq]

/-! ### Section F: Signed Specializations (Corollaries 48, 49, 52, 54, 55, 60, 61) -/

private theorem subst_exp_nat_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 0) (s : ℕ) :
    PowerSeries.subst (PowerSeries.C (s : R) * f) (PowerSeries.exp R) =
      (PowerSeries.subst f (PowerSeries.exp R)) ^ s := by
  induction s with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (eq_subst_exp_of_derivative_eq (by simp) (by simp) (by simp)).symm
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one, add_mul, one_mul,
      subst_exp_add (by simp [hf]) hf, ih, pow_succ]

private theorem permEGF_inv_rat (r : ℚ) (hr : r ≠ 1) :
    permExcedanceCycleEGF (fun _ _ => True) r 1 *
        (PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) = 1 := by
  rw [permEGF_eq_rat r hr]
  let D : PowerSeries ℚ :=
    PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)
  have hE0 : PowerSeries.constantCoeff (PowerSeries.rescale r (PowerSeries.exp ℚ)) = 1 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  have hD0 : PowerSeries.constantCoeff D = r - 1 := by simp [D, hE0, PowerSeries.constantCoeff_exp]
  have hDD : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by rwa [hD0, sub_ne_zero])
  have hfac : PowerSeries.exp ℚ *
      (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) = D := by
    rw [mul_sub]
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 (r - 1)
    rw [show (1 : ℚ) + (r - 1) = r by ring, PowerSeries.rescale_one, RingHom.id_apply] at h1
    rw [h1]; dsimp only [D]; ring
  have hC : PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr), map_one]
  calc
    PowerSeries.C (r - 1) * PowerSeries.exp ℚ * D⁻¹ *
        (PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)))
      = (PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹)) *
          ((PowerSeries.exp ℚ *
            (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) *
            D⁻¹) := by ring
    _ = 1 * (D * D⁻¹) := by rw [hC, hfac]
    _ = 1 := by rw [hDD, mul_one]

/-- **Signed excedance sum with weight $-s$ over permutations with separated first points.** Let
$R$ be a commutative ring, $x \in R$ and $n, s \ge 0$ integers. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$) and $c(\sigma)$ for
its number of cycles, fixed points included. Summing over the permutations $\sigma$ of
$\{0, \dots, n+s-1\}$ in which the points $0, \dots, s-1$ lie in pairwise distinct cycles,
$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s s^{n+s} (x-1)^n$, with $0^0 = 1$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 48 (`jis-2025-25.5.7-cor-48`). -/
public theorem firstPoints_excedance_cycle_sum_neg {R : Type*} [CommRing R] (x : R)
    (n s : ℕ) :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
        x ^ excedanceCount (n + s) σ * (-(s : R)) ^ cycleQuotientCount σ =
      (-1) ^ s * (s : R) ^ (n + s) * (x - 1) ^ n := by
  let P : ℤ[X] := ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
    Polynomial.X ^ excedanceCount (n + s) σ * (-(s : ℤ[X])) ^ cycleQuotientCount σ
  let Q : ℤ[X] := (-1) ^ s * (s : ℤ[X]) ^ (n + s) * (Polynomial.X - 1) ^ n
  have hPQ : P = Q := by
    refine intPoly_eq_of_eval_rat_ne_one fun r _ => ?_
    let L : PowerSeries ℚ := cycleEGF Set.univ r
    have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
    have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
        permExcedanceCycleEGF (fun _ _ => True) r 1 := by
      have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
        permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
      rw [hC]; exact exp_circularPermEGF_eq_permEGF r
    have hd := permEGF_firstPoints_q_iterate_derivative (R := ℚ) r (-(s : ℚ)) s L hL0 hL
    have hcancel : (permExcedanceCycleEGF (fun _ _ => True) r 1) ^ s *
        PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ) = 1 := by
      rw [← hL, ← subst_exp_nat_mul L hL0 s, map_neg, neg_mul]
      exact subst_exp_mul_subst_exp_neg (by simp [hL0])
    have hexp_pow : (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X)
        (PowerSeries.exp ℚ)) ^ s =
        PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) := by
      rw [← subst_exp_nat_mul _ (by simp) s, ← mul_assoc, ← map_mul, subst_exp_C_mul_X]
    have hsimp : (PowerSeries.derivative (R := ℚ))^[s]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles s) r (-(s : ℚ))) =
        PowerSeries.C ((-(s : ℚ)) ^ s) *
          PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) := by
      rw [hd, mul_pow, hexp_pow]
      calc
        PowerSeries.C ((-(s : ℚ)) ^ s) *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
              PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ)) *
            PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ)
          = PowerSeries.C ((-(s : ℚ)) ^ s) *
              PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) *
              (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
                PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ)) := by ring
        _ = PowerSeries.C ((-(s : ℚ)) ^ s) *
              PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) := by
            rw [hcancel, mul_one]
    have hc := congrArg (PowerSeries.coeff n) hsimp
    rw [coeff_iterate_derivative_permExcedanceCycleEGF, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
    simp only [smul_eq_mul] at hc
    have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hsum := mul_left_cancel₀ hfac (by
      calc
        ((n.factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
            r ^ excedanceCount (n + s) σ * (-(s : ℚ)) ^ cycleQuotientCount σ
          = (-(s : ℚ)) ^ s * (((s : ℚ) * (r - 1)) ^ n * ((n.factorial : ℚ)⁻¹)) := by
            simpa [Algebra.smul_def] using hc
        _ = ((n.factorial : ℚ)⁻¹) * ((-1) ^ s * (s : ℚ) ^ (n + s) * (r - 1) ^ n) := by
            rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add]; ring)
    simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_sub, map_one] using hsum
  have hev := congrArg (Polynomial.aeval x) hPQ
  simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_sub, map_one] using hev

/-- **Signed excedance sum with weight $-(s+1)$ over permutations with separated first points.**
Let $R$ be a commutative ring, $x \in R$ and $n \ge 1$, $s \ge 0$ integers. For a permutation
$\sigma$ write $e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$) and
$c(\sigma)$ for its number of cycles, fixed points included. Summing over the permutations
$\sigma$ of $\{0, \dots, n+s-1\}$ in which the points $0, \dots, s-1$ lie in pairwise distinct
cycles,
$\sum_{\sigma} x^{e(\sigma)} (-(s+1))^{c(\sigma)} = (-1)^s (s+1)^s (x s^n - (s+1)^n) (x-1)^{n-1}$.

The hypothesis $n \ge 1$ makes $(x-1)^{n-1}$ a polynomial.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 49 (`jis-2025-25.5.7-cor-49`). -/
public theorem firstPoints_excedance_cycle_sum_neg_succ {R : Type*} [CommRing R]
    (x : R) (n s : ℕ) (hn : 1 ≤ n) :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
        x ^ excedanceCount (n + s) σ * (-((s : R) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : R) + 1) ^ s * (x * (s : R) ^ n - ((s : R) + 1) ^ n) * (x - 1) ^ (n - 1) := by
  let P : ℤ[X] := ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
    Polynomial.X ^ excedanceCount (n + s) σ * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount σ
  let Q : ℤ[X] := (-1) ^ s * ((s : ℤ[X]) + 1) ^ s *
    (Polynomial.X * (s : ℤ[X]) ^ n - ((s : ℤ[X]) + 1) ^ n) * (Polynomial.X - 1) ^ (n - 1)
  have hPQ : P = Q := by
    refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
    let L : PowerSeries ℚ := cycleEGF Set.univ r
    have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
    have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
        permExcedanceCycleEGF (fun _ _ => True) r 1 := by
      have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
        permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
      rw [hC]; exact exp_circularPermEGF_eq_permEGF r
    have hd := permEGF_firstPoints_q_iterate_derivative (R := ℚ) r (-((s : ℚ) + 1)) s L hL0 hL
    have hAinv : PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
        PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
      have h1 := permEGF_inv_rat r hr
      have h2 := subst_exp_mul_subst_exp_neg hL0
      rw [hL] at h2
      calc
        PowerSeries.subst (-L) (PowerSeries.exp ℚ)
          = PowerSeries.subst (-L) (PowerSeries.exp ℚ) *
              (permExcedanceCycleEGF (fun _ _ => True) r 1 *
                (PowerSeries.C ((r - 1)⁻¹) *
                  (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)))) := by
            rw [h1, mul_one]
        _ = (permExcedanceCycleEGF (fun _ _ => True) r 1 *
              PowerSeries.subst (-L) (PowerSeries.exp ℚ)) *
              (PowerSeries.C ((r - 1)⁻¹) *
                (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) := by ring
        _ = PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
            rw [h2, one_mul]
    have hcancel : (permExcedanceCycleEGF (fun _ _ => True) r 1) ^ s *
        PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ) =
        PowerSeries.subst (-L) (PowerSeries.exp ℚ) := by
      rw [show PowerSeries.C (-((s : ℚ) + 1)) * L = -(PowerSeries.C (s : ℚ) * L) + (-L) by
        rw [neg_add, map_add, map_neg, map_neg, map_one]; ring,
        subst_exp_add (by simp [hL0]) (by simp [hL0]), ← mul_assoc, ← hL,
        ← subst_exp_nat_mul L hL0 s, subst_exp_mul_subst_exp_neg (by simp [hL0]), one_mul]
    have hexp_pow : (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X)
        (PowerSeries.exp ℚ)) ^ s =
        PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) := by
      rw [← subst_exp_nat_mul _ (by simp) s, ← mul_assoc, ← map_mul, subst_exp_C_mul_X]
    have hmul_exp : PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ) =
        PowerSeries.rescale (((s : ℚ) + 1) * (r - 1)) (PowerSeries.exp ℚ) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2; ring
    have hsimp : (PowerSeries.derivative (R := ℚ))^[s]
        (permExcedanceCycleEGF (FirstPointsInDistinctCycles s) r (-((s : ℚ) + 1))) =
        PowerSeries.C ((-((s : ℚ) + 1)) ^ s * (r - 1)⁻¹) *
          (PowerSeries.C r * PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) -
            PowerSeries.rescale (((s : ℚ) + 1) * (r - 1)) (PowerSeries.exp ℚ)) := by
      rw [hd, mul_pow, hexp_pow]
      calc
        PowerSeries.C ((-((s : ℚ) + 1)) ^ s) *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
              PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ)) *
            PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ)
          = PowerSeries.C ((-((s : ℚ) + 1)) ^ s) *
              PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) *
              (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
                PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ)) := by
            ring
        _ = PowerSeries.C ((-((s : ℚ) + 1)) ^ s) * PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r * PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) -
                PowerSeries.rescale ((s : ℚ) * (r - 1)) (PowerSeries.exp ℚ) *
                  PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
            rw [hcancel, hAinv]; ring
        _ = _ := by rw [← map_mul, hmul_exp]
    have hc := congrArg (PowerSeries.coeff n) hsimp
    rw [coeff_iterate_derivative_permExcedanceCycleEGF, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp] at hc
    simp only [smul_eq_mul] at hc
    have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hpow_n : (r - 1) ^ n = (r - 1) ^ (n - 1) * (r - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
    have hsum := mul_left_cancel₀ hfac (by
      calc
        ((n.factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
            r ^ excedanceCount (n + s) σ * (-((s : ℚ) + 1)) ^ cycleQuotientCount σ
          = (-((s : ℚ) + 1)) ^ s * (r - 1)⁻¹ *
              (r * (((s : ℚ) * (r - 1)) ^ n * ((n.factorial : ℚ)⁻¹)) -
                (((s : ℚ) + 1) * (r - 1)) ^ n * ((n.factorial : ℚ)⁻¹)) := by
            simpa [Algebra.smul_def] using hc
        _ = ((n.factorial : ℚ)⁻¹) *
              ((-1) ^ s * ((s : ℚ) + 1) ^ s * (r * (s : ℚ) ^ n - ((s : ℚ) + 1) ^ n) *
                (r - 1) ^ (n - 1)) := by
            rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow, hpow_n]
            have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
            field_simp)
    simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_add, map_sub, map_one] using
      hsum
  have hev := congrArg (Polynomial.aeval x) hPQ
  simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_add, map_sub, map_one] using hev

/-- **Derangements with the first $s$ points in distinct cycles, cycle weight $-s$.** Let
$n, s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included. Summing
over the derangements $\sigma$ of $n + s$ objects (permutations without fixed points) in which
the first $s$ points lie in pairwise distinct cycles, the identity
$(x - 1)^s \sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s (s x)^s
\sum_{i} \binom{n}{i_1, \dots, i_s} \prod_{j=1}^{s} (x^{i_j} - 1)$
holds in $\mathbb{Z}[x]$, where $i = (i_1, \dots, i_s)$ runs over the $s$-tuples of positive
integers with $i_1 + \dots + i_s = n$ and $\binom{n}{i_1, \dots, i_s}$ is the multinomial
coefficient. This is the paper's formula
$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s (s x/(x-1))^s \sum_{i}
\binom{n}{i_1, \dots, i_s} \prod_{j} (x^{i_j} - 1)$ with the denominator cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 52 (`jis-2025-25.5.7-cor-52`). -/
public theorem derangement_firstPoints_excedance_cycle_sum_neg (n s : ℕ) :
    (Polynomial.X - 1 : ℤ[X]) ^ s *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          Polynomial.X ^ excedanceCount (n + s) σ * (-(s : ℤ[X])) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) * Polynomial.X) ^ s *
        ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i => ∀ j, 1 ≤ i j),
          (Nat.multinomial Finset.univ i : ℤ[X]) * ∏ j, (Polynomial.X ^ i j - 1) := by
  refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
  let L : PowerSeries ℚ := cycleEGF Set.univ r
  have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
  have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) r 1 := by
    have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
    rw [hC]; exact exp_circularPermEGF_eq_permEGF r
  have hd := derangementEGF_firstPoints_q_iterate_derivative (R := ℚ) r (-(s : ℚ)) s L hL0 hL
  have hAinv : PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
    have h1 := permEGF_inv_rat r hr
    have h2 := subst_exp_mul_subst_exp_neg hL0
    rw [hL] at h2
    calc
      PowerSeries.subst (-L) (PowerSeries.exp ℚ)
        = (permExcedanceCycleEGF (fun _ _ => True) r 1 *
            PowerSeries.subst (-L) (PowerSeries.exp ℚ)) *
            (PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) := by
          rw [mul_assoc, mul_comm (PowerSeries.subst (-L) _), ← mul_assoc, h1, one_mul]
      _ = _ := by rw [h2, one_mul]
  have heAinv : PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)) := by
    rw [hAinv]
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 (r - 1)
    rw [show (1 : ℚ) + (r - 1) = r by ring, PowerSeries.rescale_one, RingHom.id_apply] at h1
    calc
      PowerSeries.exp ℚ * (PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)))
        = PowerSeries.C ((r - 1)⁻¹) * (PowerSeries.C r * PowerSeries.exp ℚ -
            PowerSeries.exp ℚ * PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by ring
      _ = _ := by rw [h1]
  have hbase : PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
      (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ))) =
      PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ := by
    have hAA : permExcedanceCycleEGF (fun _ _ => True) r 1 *
        PowerSeries.subst (-L) (PowerSeries.exp ℚ) = 1 := by
      rw [← hL]; exact subst_exp_mul_subst_exp_neg hL0
    have hC : PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹) = (1 : PowerSeries ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr), map_one]
    calc
      PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
          (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)))
        = PowerSeries.C (r - 1) * (PowerSeries.exp ℚ *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 *
              PowerSeries.subst (-L) (PowerSeries.exp ℚ)) -
            PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) := by ring
      _ = PowerSeries.C (r - 1) * PowerSeries.exp ℚ -
            (PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹)) *
              (PowerSeries.C r * PowerSeries.exp ℚ -
                PowerSeries.rescale r (PowerSeries.exp ℚ)) := by
          rw [hAA, mul_one, heAinv]; ring
      _ = PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ := by
          rw [hC, one_mul, map_sub, map_one]; ring
  have hpow : PowerSeries.C ((r - 1) ^ s) *
      ((PowerSeries.derivative (R := ℚ))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) r
          (-(s : ℚ)))) =
      PowerSeries.C ((-(s : ℚ)) ^ s * r ^ s) *
        (PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ) ^ s := by
    rw [hd]
    have hsubst : PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * (L - PowerSeries.X))
        (PowerSeries.exp ℚ) =
        (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) ^ s := by
      rw [show PowerSeries.C (-(s : ℚ)) * (L - PowerSeries.X) =
          PowerSeries.C (s : ℚ) * (PowerSeries.X + (-L)) by rw [map_neg]; ring,
        subst_exp_nat_mul _ (by simp [hL0]) s, subst_exp_add (by simp) (by simp [hL0]),
        PowerSeries.X_subst]
    rw [hsubst, map_pow]
    calc
      PowerSeries.C (r - 1) ^ s * (PowerSeries.C ((-(s : ℚ)) ^ s * r ^ s) *
          (permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) ^ s *
          (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) ^ s)
        = PowerSeries.C ((-(s : ℚ)) ^ s * r ^ s) *
            (PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
              (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)))) ^ s := by
          simp only [mul_pow]; ring
      _ = _ := by rw [hbase]
  have hc := congrArg (PowerSeries.coeff n) hpow
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_iterate_derivative_permExcedanceCycleEGF,
    coeff_pow_egf (PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ)
      (fun k => r ^ k - 1) (fun k => by
        rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
          map_natCast, one_div, smul_eq_mul]
        ring) s n] at hc
  simp only [smul_eq_mul] at hc
  have hfilt : ∑ i ∈ Finset.Nat.antidiagonalTuple s n,
        (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1) =
      ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i => ∀ j, 1 ≤ i j),
        (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    simp only [Finset.mem_filter, hi, true_and, not_forall, Nat.not_le, Nat.lt_one_iff] at hnot
    obtain ⟨j, hj0⟩ := hnot
    have hprod0 : ∏ k : Fin s, (r ^ i k - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0, pow_zero, sub_self])
    rw [hprod0, mul_zero]
  rw [hfilt] at hc
  have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hsum := mul_left_cancel₀ hfac (by
    calc
      ((n.factorial : ℚ)⁻¹) * ((r - 1) ^ s * ∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          r ^ excedanceCount (n + s) σ * (-(s : ℚ)) ^ cycleQuotientCount σ)
        = (r - 1) ^ s * (((n.factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm (Fin (n + s)) =>
              IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
            r ^ excedanceCount (n + s) σ * (-(s : ℚ)) ^ cycleQuotientCount σ) := by ring
      _ = (-(s : ℚ)) ^ s * r ^ s * (((n.factorial : ℚ)⁻¹) *
            ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i => ∀ j, 1 ≤ i j),
              (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1)) := hc
      _ = ((n.factorial : ℚ)⁻¹) * ((-1) ^ s * ((s : ℚ) * r) ^ s *
            ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i => ∀ j, 1 ≤ i j),
              (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1)) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring)
  simpa [map_sum, map_prod, map_mul, map_pow, map_neg, map_natCast, map_sub, map_one] using hsum

/-- **Derangements with the first $s$ points in distinct cycles, cycle weight $-(s+1)$.** Let
$n, s \ge 0$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included. Summing
over the derangements $\sigma$ of $n + s$ objects (permutations without fixed points) in which
the first $s$ points lie in pairwise distinct cycles, the identity
$(x - 1)^{s+1} \sum_{\sigma} x^{e(\sigma)} (-s-1)^{c(\sigma)} = (-1)^s (s+1)^s x^s
\sum_{\ell=0}^{n} \binom{n}{\ell} (x - x^\ell) \sum_{i} \binom{n-\ell}{i_1, \dots, i_s}
\prod_{j=1}^{s} (x^{i_j} - 1)$
holds in $\mathbb{Z}[x]$, where for each $\ell$ the tuple $i = (i_1, \dots, i_s)$ runs over the
$s$-tuples of positive integers with $i_1 + \dots + i_s = n - \ell$, and
$\binom{n-\ell}{i_1, \dots, i_s}$ is the multinomial coefficient. This is the corrected form of
the paper's formula, with the denominator $(x-1)^{s+1}$ cleared.

The printed Corollary 54 omits the binomial coefficient $\binom{n}{\ell}$ and is false as
printed: for $s = 1$, $n = 3$ and $x = 2$ the left side is $-4$ and the printed right side is
$-20$. The binomial comes from the paper's own proof, which extracts the coefficient of
$u^n/n!$ from the product of the exponential generating functions
$(\sum_{n \ge 1} (x^n - 1) u^n/n!)^s$ and $\sum_{n \ge 0} (x - x^n)/(x-1)\,u^n/n!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 54 (`jis-2025-25.5.7-cor-54`). -/
public theorem derangement_firstPoints_excedance_cycle_sum_neg_succ (n s : ℕ) :
    (Polynomial.X - 1 : ℤ[X]) ^ (s + 1) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          Polynomial.X ^ excedanceCount (n + s) σ *
            (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s * Polynomial.X ^ s *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℤ[X]) * (Polynomial.X - Polynomial.X ^ l) *
          ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
            (Nat.multinomial Finset.univ i : ℤ[X]) * ∏ j, (Polynomial.X ^ i j - 1) := by
  refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
  let L : PowerSeries ℚ := cycleEGF Set.univ r
  have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
  have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) r 1 := by
    have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
    rw [hC]; exact exp_circularPermEGF_eq_permEGF r
  have hd := derangementEGF_firstPoints_q_iterate_derivative (R := ℚ) r (-((s : ℚ) + 1)) s L hL0 hL
  have hAinv : PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
    have h1 := permEGF_inv_rat r hr
    have h2 := subst_exp_mul_subst_exp_neg hL0
    rw [hL] at h2
    calc
      PowerSeries.subst (-L) (PowerSeries.exp ℚ)
        = (permExcedanceCycleEGF (fun _ _ => True) r 1 *
            PowerSeries.subst (-L) (PowerSeries.exp ℚ)) *
            (PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) := by
          rw [mul_assoc, mul_comm (PowerSeries.subst (-L) _), ← mul_assoc, h1, one_mul]
      _ = _ := by rw [h2, one_mul]
  have heAinv : PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)) := by
    rw [hAinv]
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 (r - 1)
    rw [show (1 : ℚ) + (r - 1) = r by ring, PowerSeries.rescale_one, RingHom.id_apply] at h1
    calc
      PowerSeries.exp ℚ * (PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)))
        = PowerSeries.C ((r - 1)⁻¹) * (PowerSeries.C r * PowerSeries.exp ℚ -
            PowerSeries.exp ℚ * PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by ring
      _ = _ := by rw [h1]
  have hC : PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr), map_one]
  have hbase : PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
      (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ))) =
      PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ := by
    have hAA : permExcedanceCycleEGF (fun _ _ => True) r 1 *
        PowerSeries.subst (-L) (PowerSeries.exp ℚ) = 1 := by
      rw [← hL]; exact subst_exp_mul_subst_exp_neg hL0
    calc
      PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
          (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)))
        = PowerSeries.C (r - 1) * (PowerSeries.exp ℚ *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 *
              PowerSeries.subst (-L) (PowerSeries.exp ℚ)) -
            PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) := by ring
      _ = PowerSeries.C (r - 1) * PowerSeries.exp ℚ -
            (PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹)) *
              (PowerSeries.C r * PowerSeries.exp ℚ -
                PowerSeries.rescale r (PowerSeries.exp ℚ)) := by
          rw [hAA, mul_one, heAinv]; ring
      _ = PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ := by
          rw [hC, one_mul, map_sub, map_one]; ring
  have hbase2 : PowerSeries.C (r - 1) *
      (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) =
      PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ) := by
    rw [heAinv, ← mul_assoc, hC, one_mul]
  have hpow : PowerSeries.C ((r - 1) ^ (s + 1)) *
      ((PowerSeries.derivative (R := ℚ))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) r
          (-((s : ℚ) + 1)))) =
      PowerSeries.C ((-((s : ℚ) + 1)) ^ s * r ^ s) *
        ((PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)) *
          (PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ) ^ s) := by
    rw [hd]
    have hsubst : PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * (L - PowerSeries.X))
        (PowerSeries.exp ℚ) =
        (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) ^ s *
          (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) := by
      rw [show PowerSeries.C (-((s : ℚ) + 1)) * (L - PowerSeries.X) =
          PowerSeries.C (s : ℚ) * (PowerSeries.X + (-L)) + (PowerSeries.X + (-L)) by
            rw [map_neg, map_add, map_one]; ring,
        subst_exp_add (by simp [hL0]) (by simp [hL0]),
        subst_exp_nat_mul _ (by simp [hL0]) s, subst_exp_add (by simp) (by simp [hL0]),
        PowerSeries.X_subst]
    rw [hsubst, pow_succ, map_mul, map_pow]
    calc
      (PowerSeries.C (r - 1) ^ s * PowerSeries.C (r - 1)) *
          (PowerSeries.C ((-((s : ℚ) + 1)) ^ s * r ^ s) *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) ^ s *
            ((PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)) ^ s *
              (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ))))
        = PowerSeries.C ((-((s : ℚ) + 1)) ^ s * r ^ s) *
            ((PowerSeries.C (r - 1) *
                (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ))) *
              (PowerSeries.C (r - 1) * ((permExcedanceCycleEGF (fun _ _ => True) r 1 - 1) *
                (PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ)))) ^ s) := by
          simp only [mul_pow]; ring
      _ = _ := by rw [hbase, hbase2]
  have hc := congrArg (PowerSeries.coeff n) hpow
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_iterate_derivative_permExcedanceCycleEGF,
    coeff_egf_mul
      (PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ))
      ((PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ) ^ s)
      (fun l => r - r ^ l)
      (fun m => ∑ i ∈ Finset.Nat.antidiagonalTuple s m,
        (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1))
      (fun l => by
        rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          map_div₀, map_one, map_natCast, one_div, smul_eq_mul]
        ring)
      (fun m => coeff_pow_egf (PowerSeries.rescale r (PowerSeries.exp ℚ) - PowerSeries.exp ℚ)
        (fun k => r ^ k - 1) (fun k => by
          rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
            map_natCast, one_div, smul_eq_mul]
          ring) s m)
      n] at hc
  simp only [smul_eq_mul] at hc
  have hfilt : ∀ m : ℕ, ∑ i ∈ Finset.Nat.antidiagonalTuple s m,
        (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1) =
      ∑ i ∈ (Finset.Nat.antidiagonalTuple s m).filter (fun i => ∀ j, 1 ≤ i j),
        (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1) := fun m => by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    simp only [Finset.mem_filter, hi, true_and, not_forall, Nat.not_le, Nat.lt_one_iff] at hnot
    obtain ⟨j, hj0⟩ := hnot
    have hprod0 : ∏ k : Fin s, (r ^ i k - 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0, pow_zero, sub_self])
    rw [hprod0, mul_zero]
  simp_rw [hfilt] at hc
  have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hsum := mul_left_cancel₀ hfac (by
    calc
      ((n.factorial : ℚ)⁻¹) * ((r - 1) ^ (s + 1) * ∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin (n + s)) =>
            IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
          r ^ excedanceCount (n + s) σ * (-((s : ℚ) + 1)) ^ cycleQuotientCount σ)
        = (r - 1) ^ (s + 1) * (((n.factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm (Fin (n + s)) =>
              IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
            r ^ excedanceCount (n + s) σ * (-((s : ℚ) + 1)) ^ cycleQuotientCount σ) := by ring
      _ = (-((s : ℚ) + 1)) ^ s * r ^ s * (((n.factorial : ℚ)⁻¹) *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℚ) * ((r - r ^ l) *
              ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
                (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1))) := hc
      _ = ((n.factorial : ℚ)⁻¹) * ((-1) ^ s * ((s : ℚ) + 1) ^ s * r ^ s *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℚ) * (r - r ^ l) *
              ∑ i ∈ (Finset.Nat.antidiagonalTuple s (n - l)).filter (fun i => ∀ j, 1 ≤ i j),
                (Nat.multinomial Finset.univ i : ℚ) * ∏ j : Fin s, (r ^ i j - 1)) := by
          simp_rw [mul_assoc]
          rw [neg_eq_neg_one_mul, mul_pow]; ring)
  simpa [map_sum, map_prod, map_mul, map_pow, map_neg, map_natCast, map_add, map_sub, map_one] using
    hsum

/-- **Derangements weighted by excedances and cycle weight $-2$.** Let $n \ge 1$. For a
permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ its number of cycles. Summing over the derangements $\sigma$ of
$n$ objects (permutations without fixed points), the polynomial
$(x - 1)^2 \sum_{\sigma} x^{e(\sigma)} (-2)^{c(\sigma)}$ equals
$-2x\,\big(-2^{n-1} x - 2^{n-1} x^{n-1} + (x+1)^n\big)$ in $\mathbb{Z}[x]$; that is,
$\sum_{\sigma} x^{e(\sigma)} (-2)^{c(\sigma)} = -2x(-2^{n-1}x - 2^{n-1}x^{n-1} + (x+1)^n)/(x-1)^2$
with the denominator cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 55 (`jis-2025-25.5.7-cor-55`). -/
public theorem derangement_excedance_cycle_sum_neg_two (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X - 1) ^ 2 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
          (Polynomial.X ^ excedanceCount n σ * (-2) ^ σ.cycleType.card : ℤ[X]) =
      -2 * Polynomial.X *
        (-(2 ^ (n - 1)) * Polynomial.X - 2 ^ (n - 1) * Polynomial.X ^ (n - 1) +
          (Polynomial.X + 1) ^ n) := by
  refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
  let L : PowerSeries ℚ := cycleEGF Set.univ r
  have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
  have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) r 1 := by
    have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
    rw [hC]; exact exp_circularPermEGF_eq_permEGF r
  have hD : permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) r (-2 : ℚ) =
      PowerSeries.subst (PowerSeries.C (-2 : ℚ) * (L - PowerSeries.X)) (PowerSeries.exp ℚ) :=
    rAssociatedPermEGF_q_eq_pow r (-2 : ℚ) 1 (L - PowerSeries.X) (by simp [hL0]) (by
      rw [sub_eq_add_neg, subst_exp_add hL0 (by simp), hL, rAssociatedPermEGF_eq r 1 (le_refl 1)]
      simp)
  have hAinv : PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
    have h1 := permEGF_inv_rat r hr
    have h2 := subst_exp_mul_subst_exp_neg hL0
    rw [hL] at h2
    calc
      PowerSeries.subst (-L) (PowerSeries.exp ℚ)
        = (permExcedanceCycleEGF (fun _ _ => True) r 1 *
            PowerSeries.subst (-L) (PowerSeries.exp ℚ)) *
            (PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) := by
          rw [mul_assoc, mul_comm (PowerSeries.subst (-L) _), ← mul_assoc, h1, one_mul]
      _ = _ := by rw [h2, one_mul]
  have heAinv : PowerSeries.exp ℚ * PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)) := by
    rw [hAinv]
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 (r - 1)
    rw [show (1 : ℚ) + (r - 1) = r by ring, PowerSeries.rescale_one, RingHom.id_apply] at h1
    calc
      PowerSeries.exp ℚ * (PowerSeries.C ((r - 1)⁻¹) *
          (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)))
        = PowerSeries.C ((r - 1)⁻¹) * (PowerSeries.C r * PowerSeries.exp ℚ -
            PowerSeries.exp ℚ * PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by ring
      _ = _ := by rw [h1]
  have hC : PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr), map_one]
  have hsq : PowerSeries.C ((r - 1) ^ 2) *
      permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) r (-2 : ℚ) =
      PowerSeries.C (r ^ 2) * PowerSeries.rescale 2 (PowerSeries.exp ℚ) -
        PowerSeries.C (2 * r) * PowerSeries.rescale (r + 1) (PowerSeries.exp ℚ) +
        PowerSeries.rescale (2 * r) (PowerSeries.exp ℚ) := by
    rw [hD, show PowerSeries.C (-2 : ℚ) * (L - PowerSeries.X) =
        PowerSeries.C ((2 : ℕ) : ℚ) * (PowerSeries.X + (-L)) by
          rw [Nat.cast_ofNat, map_neg]; ring,
      subst_exp_nat_mul _ (by simp [hL0]) 2, subst_exp_add (by simp) (by simp [hL0]),
      PowerSeries.X_subst, map_pow, ← mul_pow, heAinv, ← mul_assoc, hC, one_mul]
    have he2 : PowerSeries.exp ℚ * PowerSeries.exp ℚ =
        PowerSeries.rescale 2 (PowerSeries.exp ℚ) := by
      have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 1
      rw [PowerSeries.rescale_one, RingHom.id_apply, show (1 : ℚ) + 1 = 2 by ring] at h1
      exact h1
    have her1 : PowerSeries.exp ℚ * PowerSeries.rescale r (PowerSeries.exp ℚ) =
        PowerSeries.rescale (r + 1) (PowerSeries.exp ℚ) := by
      have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) 1 r
      rw [PowerSeries.rescale_one, RingHom.id_apply, add_comm] at h1
      exact h1
    have he2r : PowerSeries.rescale r (PowerSeries.exp ℚ) *
        PowerSeries.rescale r (PowerSeries.exp ℚ) =
        PowerSeries.rescale (2 * r) (PowerSeries.exp ℚ) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2; ring
    calc
      (PowerSeries.C r * PowerSeries.exp ℚ - PowerSeries.rescale r (PowerSeries.exp ℚ)) ^ 2
        = PowerSeries.C (r ^ 2) * (PowerSeries.exp ℚ * PowerSeries.exp ℚ) -
            PowerSeries.C (2 * r) *
              (PowerSeries.exp ℚ * PowerSeries.rescale r (PowerSeries.exp ℚ)) +
            PowerSeries.rescale r (PowerSeries.exp ℚ) *
              PowerSeries.rescale r (PowerSeries.exp ℚ) := by
          rw [map_pow, map_mul, map_ofNat]; ring
      _ = _ := by rw [he2, her1, he2r]
  have hc := congrArg (PowerSeries.coeff n) hsq
  rw [PowerSeries.coeff_C_mul, coeff_permExcedanceCycleEGF, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast, one_div] at hc
  simp only [smul_eq_mul] at hc
  have hfac : ((n.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hsum := mul_left_cancel₀ hfac (by
    calc
      ((n.factorial : ℚ)⁻¹) * ((r - 1) ^ 2 *
          ∑ σ ∈ Finset.univ.filter (IsRAssociatedCyclePerm 1 n),
            r ^ excedanceCount n σ * (-2 : ℚ) ^ cycleQuotientCount σ)
        = (r - 1) ^ 2 * (((n.factorial : ℚ)⁻¹) *
            ∑ σ ∈ Finset.univ.filter (IsRAssociatedCyclePerm 1 n),
              r ^ excedanceCount n σ * (-2 : ℚ) ^ cycleQuotientCount σ) := by ring
      _ = r ^ 2 * (2 ^ n * ((n.factorial : ℚ)⁻¹)) -
            2 * r * ((r + 1) ^ n * ((n.factorial : ℚ)⁻¹)) +
            (2 * r) ^ n * ((n.factorial : ℚ)⁻¹) := hc
      _ = ((n.factorial : ℚ)⁻¹) *
            (-2 * r * (-(2 ^ (n - 1)) * r - 2 ^ (n - 1) * r ^ (n - 1) + (r + 1) ^ n)) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, mul_pow, pow_succ, pow_succ]
          ring)
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i) =
      Finset.univ.filter (IsRAssociatedCyclePerm 1 n) := by
    ext σ; simp [derangement_iff_isRAssociatedCyclePerm_one]
  have hrew : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
        r ^ excedanceCount n σ * (-2 : ℚ) ^ σ.cycleType.card =
      ∑ σ ∈ Finset.univ.filter (IsRAssociatedCyclePerm 1 n),
        r ^ excedanceCount n σ * (-2 : ℚ) ^ cycleQuotientCount σ := by
    rw [← hfilt]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [derangement_cycleType_card_eq σ (Finset.mem_filter.mp hσ).2]
  simpa [map_sum, map_mul, map_pow, map_neg, map_add, map_sub, map_one, map_ofNat, hrew] using hsum

/-- **Signed excedance–cycle sum over s-fixed-points permutations, cycle weight -s.** Let $R$ be a
commutative ring, $x \in R$, and $s \le n$ natural numbers. Call a permutation $\sigma$ of
$\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$ is less than
$s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$
for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles of $\sigma$,
fixed points included. Then, summing over the $s$-fixed-points permutations of
$\{0, \dots, n-1\}$,
$$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s s^n x^{n-s}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 60 (`jis-2025-25.5.7-cor-60`). -/
public theorem fixedPointsPerm_excedance_cycle_sum_neg {R : Type*} [CommRing R] (x : R)
    (n s : ℕ) (hn : s ≤ n) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
        x ^ excedanceCount n σ * (-(s : R)) ^ cycleQuotientCount σ =
      (-1) ^ s * (s : R) ^ n * x ^ (n - s) := by
  let P : ℤ[X] := ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
    Polynomial.X ^ excedanceCount n σ * (-(s : ℤ[X])) ^ cycleQuotientCount σ
  let Q : ℤ[X] := (-1) ^ s * (s : ℤ[X]) ^ n * Polynomial.X ^ (n - s)
  have hPQ : P = Q := by
    refine intPoly_eq_of_eval_rat_ne_one fun r _ => ?_
    let L : PowerSeries ℚ := cycleEGF Set.univ r
    have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
    have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
        permExcedanceCycleEGF (fun _ _ => True) r 1 := by
      have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
        permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
      rw [hC]; exact exp_circularPermEGF_eq_permEGF r
    have hd := fixedPointsPermEGF_q_iterate_derivative (R := ℚ) r (-(s : ℚ)) s L hL0 hL
    have hcancel : (permExcedanceCycleEGF (fun _ _ => True) r 1) ^ s *
        PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ) = 1 := by
      rw [← hL, ← subst_exp_nat_mul L hL0 s, map_neg, neg_mul]
      exact subst_exp_mul_subst_exp_neg (by simp [hL0])
    have hexp_pow : (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X)
        (PowerSeries.exp ℚ)) ^ s *
        PowerSeries.subst (-(PowerSeries.C (-(s : ℚ)) * PowerSeries.X)) (PowerSeries.exp ℚ) =
        PowerSeries.rescale ((s : ℚ) * r) (PowerSeries.exp ℚ) := by
      rw [← subst_exp_nat_mul _ (by simp) s, ← mul_assoc, ← map_mul, subst_exp_C_mul_X,
        map_neg, neg_mul, neg_neg, subst_exp_C_mul_X, PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2; ring
    have hsimp : (PowerSeries.derivative (R := ℚ))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
          r (-(s : ℚ))) =
        PowerSeries.C ((-(s : ℚ)) ^ s) *
          PowerSeries.rescale ((s : ℚ) * r) (PowerSeries.exp ℚ) := by
      rw [hd, mul_pow]
      calc
        PowerSeries.C ((-(s : ℚ)) ^ s) *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
              PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X) (PowerSeries.exp ℚ) ^ s) *
            PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ) *
            PowerSeries.subst (-(PowerSeries.C (-(s : ℚ)) * PowerSeries.X)) (PowerSeries.exp ℚ)
          = PowerSeries.C ((-(s : ℚ)) ^ s) *
              (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
                PowerSeries.subst (PowerSeries.C (-(s : ℚ)) * L) (PowerSeries.exp ℚ)) *
              (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X) (PowerSeries.exp ℚ) ^ s *
                PowerSeries.subst (-(PowerSeries.C (-(s : ℚ)) * PowerSeries.X))
                  (PowerSeries.exp ℚ)) := by ring
        _ = _ := by rw [hcancel, mul_one, hexp_pow]
    have hc := congrArg (PowerSeries.coeff (n - s)) hsimp
    rw [coeff_iterate_derivative_permExcedanceCycleEGF, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
      one_div, Nat.sub_add_cancel hn] at hc
    simp only [smul_eq_mul] at hc
    have hfac : (((n - s).factorial : ℚ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s)))
    have hspow : (s : ℚ) ^ s * (s : ℚ) ^ (n - s) = (s : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    have hsum := mul_left_cancel₀ hfac (by
      calc
        (((n - s).factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
            r ^ excedanceCount n σ * (-(s : ℚ)) ^ cycleQuotientCount σ
          = (-(s : ℚ)) ^ s * (((s : ℚ) * r) ^ (n - s) * (((n - s).factorial : ℚ)⁻¹)) := hc
        _ = (-1) ^ s * ((s : ℚ) ^ s * (s : ℚ) ^ (n - s)) * r ^ (n - s) *
              (((n - s).factorial : ℚ)⁻¹) := by
            rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
        _ = (((n - s).factorial : ℚ)⁻¹) * ((-1) ^ s * (s : ℚ) ^ n * r ^ (n - s)) := by
            rw [hspow]; ring)
    simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_one] using hsum
  have hev := congrArg (Polynomial.aeval x) hPQ
  simpa [P, Q, map_sum, map_mul, map_pow, map_neg, map_natCast, map_one] using hev

/-- **Signed excedance–cycle sum over s-fixed-points permutations, cycle weight -s-1.** Let
$s \le n$ be natural numbers. Call a permutation $\sigma$ of $\{0, \dots, n-1\}$ an
$s$-fixed-points permutation if every fixed point of $\sigma$ is less than $s$ and any two points
less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$ for the number of $i$
with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles of $\sigma$, fixed points included.
Then, summing over the $s$-fixed-points permutations $\sigma$ of $\{0, \dots, n-1\}$, the sum
$S = \sum_{\sigma} x^{e(\sigma)} (-s-1)^{c(\sigma)}$ in the polynomial ring $\mathbb{Z}[x]$
satisfies
$$(x - 1) S = (-1)^s (s+1)^s \left(x (s x + 1)^{n-s} - (s+1)^{n-s} x^{n-s}\right).$$

This is the paper's formula with the denominator $x - 1$ cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 61 (`jis-2025-25.5.7-cor-61`). -/
public theorem fixedPointsPerm_excedance_cycle_sum_neg_succ (n s : ℕ) (hn : s ≤ n) :
    (Polynomial.X - 1 : ℤ[X]) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
          Polynomial.X ^ excedanceCount n σ * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s *
        (Polynomial.X * ((s : ℤ[X]) * Polynomial.X + 1) ^ (n - s) -
          ((s : ℤ[X]) + 1) ^ (n - s) * Polynomial.X ^ (n - s)) := by
  refine intPoly_eq_of_eval_rat_ne_one fun r hr => ?_
  let L : PowerSeries ℚ := cycleEGF Set.univ r
  have hL0 : PowerSeries.constantCoeff L = 0 := constantCoeff_cycleEGF _ _
  have hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) r 1 := by
    have hC : L = permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) r 1 :=
      permExcedanceCycleEGF_congr (fun _ _ => by simp) r 1
    rw [hC]; exact exp_circularPermEGF_eq_permEGF r
  have hd := fixedPointsPermEGF_q_iterate_derivative (R := ℚ) r (-((s : ℚ) + 1)) s L hL0 hL
  have hAinv : PowerSeries.subst (-L) (PowerSeries.exp ℚ) =
      PowerSeries.C ((r - 1)⁻¹) *
        (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
    have h1 := permEGF_inv_rat r hr
    have h2 := subst_exp_mul_subst_exp_neg hL0
    rw [hL] at h2
    calc
      PowerSeries.subst (-L) (PowerSeries.exp ℚ)
        = (permExcedanceCycleEGF (fun _ _ => True) r 1 *
            PowerSeries.subst (-L) (PowerSeries.exp ℚ)) *
            (PowerSeries.C ((r - 1)⁻¹) *
              (PowerSeries.C r - PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ))) := by
          rw [mul_assoc, mul_comm (PowerSeries.subst (-L) _), ← mul_assoc, h1, one_mul]
      _ = _ := by rw [h2, one_mul]
  have hcancel : (permExcedanceCycleEGF (fun _ _ => True) r 1) ^ s *
      PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ) =
      PowerSeries.subst (-L) (PowerSeries.exp ℚ) := by
    rw [show PowerSeries.C (-((s : ℚ) + 1)) * L = -(PowerSeries.C (s : ℚ) * L) + (-L) by
      rw [neg_add, map_add, map_neg, map_neg, map_one]; ring,
      subst_exp_add (by simp [hL0]) (by simp [hL0]), ← mul_assoc, ← hL,
      ← subst_exp_nat_mul L hL0 s, subst_exp_mul_subst_exp_neg (by simp [hL0]), one_mul]
  have hexp_pow : (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X)
      (PowerSeries.exp ℚ)) ^ s *
      PowerSeries.subst (-(PowerSeries.C (-((s : ℚ) + 1)) * PowerSeries.X)) (PowerSeries.exp ℚ) =
      PowerSeries.rescale ((s : ℚ) * r + 1) (PowerSeries.exp ℚ) := by
    rw [← subst_exp_nat_mul _ (by simp) s, ← mul_assoc, ← map_mul, subst_exp_C_mul_X,
      map_neg, neg_mul, neg_neg, subst_exp_C_mul_X, PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2; ring
  have hC : PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr), map_one]
  have hmul_exp : PowerSeries.rescale ((s : ℚ) * r + 1) (PowerSeries.exp ℚ) *
      PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (((s : ℚ) + 1) * r) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2; ring
  have hsimp : PowerSeries.C (r - 1) * ((PowerSeries.derivative (R := ℚ))^[s]
      (permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
        r (-((s : ℚ) + 1)))) =
      PowerSeries.C ((-((s : ℚ) + 1)) ^ s) *
        (PowerSeries.C r * PowerSeries.rescale ((s : ℚ) * r + 1) (PowerSeries.exp ℚ) -
          PowerSeries.rescale (((s : ℚ) + 1) * r) (PowerSeries.exp ℚ)) := by
    rw [hd, mul_pow]
    calc
      PowerSeries.C (r - 1) * (PowerSeries.C ((-((s : ℚ) + 1)) ^ s) *
          (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
            PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X) (PowerSeries.exp ℚ) ^ s) *
          PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ) *
          PowerSeries.subst (-(PowerSeries.C (-((s : ℚ) + 1)) * PowerSeries.X))
            (PowerSeries.exp ℚ))
        = PowerSeries.C ((-((s : ℚ) + 1)) ^ s) * PowerSeries.C (r - 1) *
            (permExcedanceCycleEGF (fun _ _ => True) r 1 ^ s *
              PowerSeries.subst (PowerSeries.C (-((s : ℚ) + 1)) * L) (PowerSeries.exp ℚ)) *
            (PowerSeries.subst (PowerSeries.C (r - 1) * PowerSeries.X) (PowerSeries.exp ℚ) ^ s *
              PowerSeries.subst (-(PowerSeries.C (-((s : ℚ) + 1)) * PowerSeries.X))
                (PowerSeries.exp ℚ)) := by ring
      _ = PowerSeries.C ((-((s : ℚ) + 1)) ^ s) *
            (PowerSeries.C (r - 1) * PowerSeries.C ((r - 1)⁻¹)) *
            (PowerSeries.C r * PowerSeries.rescale ((s : ℚ) * r + 1) (PowerSeries.exp ℚ) -
              PowerSeries.rescale ((s : ℚ) * r + 1) (PowerSeries.exp ℚ) *
                PowerSeries.rescale (r - 1) (PowerSeries.exp ℚ)) := by
          rw [hcancel, hexp_pow, hAinv]; ring
      _ = _ := by rw [hC, mul_one, hmul_exp]
  have hc := congrArg (PowerSeries.coeff (n - s)) hsimp
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_iterate_derivative_permExcedanceCycleEGF, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast, one_div, Nat.sub_add_cancel hn] at hc
  simp only [smul_eq_mul] at hc
  have hfac : (((n - s).factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s)))
  have hsum := mul_left_cancel₀ hfac (by
    calc
      (((n - s).factorial : ℚ)⁻¹) * ((r - 1) * ∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin n) =>
            (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
          r ^ excedanceCount n σ * (-((s : ℚ) + 1)) ^ cycleQuotientCount σ)
        = (r - 1) * ((((n - s).factorial : ℚ)⁻¹) * ∑ σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm (Fin n) =>
              (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
            r ^ excedanceCount n σ * (-((s : ℚ) + 1)) ^ cycleQuotientCount σ) := by ring
      _ = (-((s : ℚ) + 1)) ^ s *
            (r * (((s : ℚ) * r + 1) ^ (n - s) * (((n - s).factorial : ℚ)⁻¹)) -
              (((s : ℚ) + 1) * r) ^ (n - s) * (((n - s).factorial : ℚ)⁻¹)) := hc
      _ = (((n - s).factorial : ℚ)⁻¹) * ((-1) ^ s * ((s : ℚ) + 1) ^ s *
            (r * ((s : ℚ) * r + 1) ^ (n - s) - ((s : ℚ) + 1) ^ (n - s) * r ^ (n - s))) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring)
  simpa [map_sum, map_mul, map_pow, map_neg, map_natCast, map_add, map_sub, map_one] using hsum

end

end MetaMathlibExt
