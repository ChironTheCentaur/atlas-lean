/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Operator

/-!
# The Exact Mixed-Block Recursion at Every Derivative Order

`Bootstrap3DMixedCasimirPDE` writes the `d = 3` Casimir equation for the mixed blocks
`g^{δ/2, δ/2}` (`δ = Δ_ε - Δ_σ`) as coefficient equations `mixCasEqn` on formal
`(ρ, ρ̄)` series, and derives the radial ratios `c_k / c₀` for `k ≤ 5` and spins `ℓ ≤ 3` by
certificates. A `Λ`-derivative functional needs `c_k` for every `k ≤ Λ`. This module turns the
coefficient equations into an explicit recursion that runs to any order and proves that it
determines every formal block.

## Contents

1. **Section A (`MixedBlockPivot`):** in the equation `mixCasEqn (n + 1) (m - 1)`, the only
   coefficient of level `n` other than `a n (m - 2)` is `a n m`, with the `δ`-independent pivot
   `mixPivot Δ ℓ n m = 2 (ℓ(ℓ + 1) - m(m - 1) - n(2Δ + n - 3))` (`mixTerm_pivot`,
   `mixCasEqn_top`). Linearity: `mixCasEqn_diff`, `mixCasEqn_const_mul`.
2. **Section B (`MixedBlockRecursion`):** the recursion. `mixStep` sets the slot
   `m = 2k - (ℓ + n)` of level `n` to `-mixCasEqn T (n + 1) (m - 1) / mixPivot Δ ℓ n m` (and the
   leading slot `(0, -ℓ)` to `1`); `mixFill` runs the slots of one level, `mixTable` the levels,
   `mixRec Δ ℓ δ n m` reads the result. All recursions are structural on `ℕ`.
   `mixLevelSum` and `mixRpCoeff` are its diagonal coefficients of `g` and of
   `G^{RP} = ((1 - ρ)/(1 + ρ))^{2δ} g`, in the conventions of `levelSum` and `rpCoeff`.
3. **Section C (`MixedBlockUniqueness`):** `MixPivotsNe Δ ℓ K` says no pivot of levels `≤ K`
   vanishes (except the leading one, which is always `0`). Under it,
   * `MixedCasimirFormalBlock.a_eq_mixRec`: `F.a n m = F.a 0 (-ℓ) · mixRec Δ ℓ δ n m` for every
     formal block `F`, every level `n ≤ K` and every `m`;
   * `levelSum_eq_mixLevelSum`, `rpCoeff_eq_mixRpCoeff`, `rpCoeff_ratio_eq`: the diagonal
     coefficients, so every radial ratio `c_k / c₀` with `k ≤ K` is the recursion's value.
4. **Section D (`MixedBlockPivots`):** `mixPivot_level_zero_ne` (level `0` never resonates), and
   `mixPivotsNe_of_large`: `MixPivotsNe Δ ℓ K` for every `K` once
   `Δ > ℓ(ℓ + 1)/2 + 9/8`, so the uniqueness theorem has unconditional instances at every spin.

## How this is used

A certificate at derivative order `Λ` (packet P46-C) needs `c₀, …, c_Λ` of every block. With
this module those are `F.a 0 (-ℓ) · mixRpCoeff Δ ℓ δ k`: one recursion, no closed form per order,
no named ratio hypothesis per spin; the only side condition is `MixPivotsNe Δ ℓ Λ`, an explicit
finite list of excluded `Δ` per spin (the resonances of `Bootstrap3DMixedCasimirPDE` are among
them).

## Provenance and scope

The recursion is the equations themselves; nothing is fitted. A Python mirror of `mixStep`
(packet P46-B work folder, `num/mixrec.py`) reproduces the closed forms `rpB1` … `rpB5` of
`Bootstrap3DMixedRadialRecursion(Lambda5)` exactly at random rational points, and agrees with an
independent float evaluation of the blocks (radial recursion with all three pole families,
Casimir-PDE checked) to `10⁻¹²` relative at `Λ = 11`. Existence of a formal solution (the
equations at the top edge `m = ℓ + n + 1` of each level, which the recursion does not use) is not
proved here: as in `Bootstrap3DMixedCasimirPDE`, the block hypotheses carry a formal Casimir
series. That series' convergence is not formalised, nor is conformal invariance of the lattice
`ℤ³` Ising model.

The numerical half of P46-B (which `Λ` closes the P46-A island box) is reported in the PR and the
work folder, not here.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The pivot -/

section MixedBlockPivot

/-- The coefficient of `a n m` in `mixCasEqn (n + 1) (m - 1)`:
`2 (ℓ(ℓ + 1) - m(m - 1) - n(2Δ + n - 3))`. It does not depend on `δ`. -/
def mixPivot (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ :=
  2 * ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m - 1) - (n : ℝ) * (2 * Δ + n - 3))

/-- The top term of the equation is the pivot times the coefficient. -/
theorem mixTerm_pivot (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    mixTerm Δ ℓ δ a n m 2 0 0 0 8 4 = mixPivot Δ ℓ n m * a n m := by
  simp only [mixTerm, mixCoef, mixMu, mixNu, mixPivot, casimir3d]
  ring

/-- `mixCasEqn` is linear: differences. -/
theorem mixCasEqn_diff (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a b : ℤ → ℤ → ℝ) (N M : ℤ) :
    mixCasEqn Δ ℓ δ (fun n m => a n m - b n m) N M =
      mixCasEqn Δ ℓ δ a N M - mixCasEqn Δ ℓ δ b N M := by
  simp only [mixCasEqn, mixTerm]
  ring

/-- `mixCasEqn` is linear: scalar multiples. -/
theorem mixCasEqn_const_mul (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (c : ℝ) (a : ℤ → ℤ → ℝ) (N M : ℤ) :
    mixCasEqn Δ ℓ δ (fun n m => c * a n m) N M = c * mixCasEqn Δ ℓ δ a N M := by
  simp only [mixCasEqn, mixTerm]
  ring

/-- **Triangularity.** If `e` vanishes on every level below `n` and at `(n, m - 2)`, the
equation `mixCasEqn (n + 1) (m - 1)` reduces to its pivot term. -/
theorem mixCasEqn_top (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (hlow : ∀ n' m' : ℤ, n' < n → e n' m' = 0) (hprev : e n (m - 2) = 0) :
    mixCasEqn Δ ℓ δ e (n + 1) (m - 1) = mixPivot Δ ℓ n m * e n m := by
  have h0 := hlow (n + 1 - 2) (m - 1 + 2) (by omega)
  have h1 := hlow (n + 1 - 3) (m - 1 + 3) (by omega)
  have h2 := hlow (n + 1 - 4) (m - 1 + 4) (by omega)
  have h3 := hlow (n + 1 - 2) (m - 1) (by omega)
  have h4 := hlow (n + 1 - 3) m (by omega)
  have h5 := hlow (n + 1 - 4) (m - 1 + 2) (by omega)
  have h6 := hlow (n + 1 - 5) (m - 1 + 3) (by omega)
  have h7 := hlow (n + 1 - 6) (m - 1 + 4) (by omega)
  have h8 := hlow (n + 1 - 2) (m - 1 - 2) (by omega)
  have h9 := hlow (n + 1 - 3) (m - 2) (by omega)
  have h10 := hlow (n + 1 - 4) (m - 1) (by omega)
  have h11 := hlow (n + 1 - 5) m (by omega)
  have h12 := hlow (n + 1 - 6) (m - 1 + 2) (by omega)
  have h13 := hlow (n + 1 - 7) (m - 1 + 3) (by omega)
  have h14 := hlow (n + 1 - 3) (m - 1 - 3) (by omega)
  have h15 := hlow (n + 1 - 4) (m - 1 - 2) (by omega)
  have h16 := hlow (n + 1 - 5) (m - 2) (by omega)
  have h17 := hlow (n + 1 - 6) (m - 1) (by omega)
  have h18 := hlow (n + 1 - 7) m (by omega)
  have h19 := hlow (n + 1 - 8) (m - 1 + 2) (by omega)
  have h20 := hlow (n + 1 - 4) (m - 1 - 4) (by omega)
  have h21 := hlow (n + 1 - 5) (m - 1 - 3) (by omega)
  have h22 := hlow (n + 1 - 6) (m - 1 - 2) (by omega)
  have h23 := hlow (n + 1 - 7) (m - 2) (by omega)
  have h24 := hlow (n + 1 - 8) (m - 1) (by omega)
  have h25 := hlow (n + 1 - 9) m (by omega)
  have h26 := hlow (n + 1 - 6) (m - 1 - 4) (by omega)
  have h27 := hlow (n + 1 - 7) (m - 1 - 3) (by omega)
  have h28 := hlow (n + 1 - 8) (m - 1 - 2) (by omega)
  have h29 := hlow (n + 1 - 9) (m - 2) (by omega)
  have ht1 : n + 1 - 1 = n := by ring
  have ht2 : m - 1 + 1 = m := by ring
  have ht3 : m - 1 - 1 = m - 2 := by ring
  simp only [mixCasEqn, ht1, ht2, ht3, mixTerm_pivot]
  simp only [mixTerm, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hprev, mul_zero, add_zero]

end MixedBlockPivot

/-! ## B. The recursion -/

section MixedBlockRecursion

/-- The `k`-th slot of level `n`: `m = 2k - (ℓ + n)`, `k = 0, …, ℓ + n`. -/
def mixSlot (ℓ : ℕ) (n : ℤ) (k : ℕ) : ℤ := 2 * (k : ℤ) - ((ℓ : ℤ) + n)

/-- One step: set slot `k` of level `n` from the equation `mixCasEqn (n + 1) (slot - 1)`; the
leading slot `(0, -ℓ)` is set to `1`. -/
def mixStep (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (k : ℕ) : ℤ → ℤ → ℝ :=
  fun n' m' =>
    if n' = n ∧ m' = mixSlot ℓ n k then
      (if n = 0 ∧ k = 0 then 1
        else -mixCasEqn Δ ℓ δ T (n + 1) (mixSlot ℓ n k - 1) / mixPivot Δ ℓ n (mixSlot ℓ n k))
    else T n' m'

/-- Fill slots `0, …, j - 1` of level `n`, starting from the table `T`. -/
def mixFill (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => mixStep Δ ℓ δ (mixFill Δ ℓ δ T n j) n j

/-- The table with levels `0, …, n` filled. -/
def mixTable (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => mixFill Δ ℓ δ (fun _ _ => 0) 0 (ℓ + 1)
  | n + 1 => mixFill Δ ℓ δ (mixTable Δ ℓ δ n) ((n + 1 : ℕ) : ℤ) (ℓ + (n + 1) + 1)

/-- **The mixed-block recursion.** Coefficient of `ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` of the
formal block normalised by `a 0 (-ℓ) = 1`. -/
def mixRec (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n m : ℤ) : ℝ := mixTable Δ ℓ δ n.toNat n m

/-- Diagonal coefficient of `ρ^{Δ + n}` of the recursion (the `levelSum` of `mixRec`). -/
def mixLevelSum (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + n + 1), mixRec Δ ℓ δ n (2 * (k : ℤ) - ((ℓ : ℤ) + n))

/-- Diagonal radial coefficient `c_k` of `G^{RP}` from the recursion (the `rpCoeff` of
`mixRec`). -/
def mixRpCoeff (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), rpPref δ (k - i) * mixLevelSum Δ ℓ δ i

end MixedBlockRecursion

/-! ## C. Every formal block is the recursion -/

section MixedBlockUniqueness

/-- No pivot of levels `0, …, K` vanishes, except the leading one `(0, -ℓ)` (which is `0` for
every `Δ`, see `mixPivot_lead`). -/
def MixPivotsNe (Δ : ℝ) (ℓ : ℕ) (K : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ K → ∀ k : ℕ, k ≤ ℓ + n → ¬ (n = 0 ∧ k = 0) →
    mixPivot Δ ℓ n (mixSlot ℓ n k) ≠ 0

/-- The leading pivot vanishes: the equations do not fix the normalisation. -/
theorem mixPivot_lead (Δ : ℝ) (ℓ : ℕ) : mixPivot Δ ℓ 0 (mixSlot ℓ 0 0) = 0 := by
  simp only [mixPivot, mixSlot]
  push_cast
  ring

theorem mixSlot_inj {ℓ : ℕ} {n : ℤ} {k k' : ℕ} (h : mixSlot ℓ n k = mixSlot ℓ n k') : k = k' := by
  simp only [mixSlot] at h
  omega

/-- A point of the spin-`ℓ` support at level `n ≥ 0` is a slot. -/
theorem exists_slot_of_supp {ℓ : ℕ} {n m : ℤ}
    (h : 0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m + ℓ) % 2 = 0) :
    ∃ k : ℕ, (k : ℤ) ≤ (ℓ : ℤ) + n ∧ m = mixSlot ℓ n k := by
  refine ⟨((m + ℓ + n) / 2).toNat, ?_, ?_⟩ <;> (try simp only [mixSlot]) <;> omega

variable {Δ δ : ℝ} {ℓ : ℕ}

/-- The invariant of the proof: `T` agrees with `F.a / F.a 0 (-ℓ)` on every level below `n` and on
the first `j` slots of level `n`, and is `0` everywhere after. -/
def MixInv (F : MixedCasimirFormalBlock Δ ℓ δ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ) : Prop :=
  (∀ n' m', n' < n → F.a n' m' = F.a 0 (-(ℓ : ℤ)) * T n' m') ∧
    (∀ k < j, F.a n (mixSlot ℓ n k) = F.a 0 (-(ℓ : ℤ)) * T n (mixSlot ℓ n k)) ∧
    (∀ m', T n m' ≠ 0 → ∃ k < j, m' = mixSlot ℓ n k) ∧
    (∀ n' m', n < n' → T n' m' = 0)

theorem mixInv_start (F : MixedCasimirFormalBlock Δ ℓ δ) : MixInv F (fun _ _ => 0) 0 0 := by
  refine ⟨fun n' m' hn => ?_, fun k hk => absurd hk (Nat.not_lt_zero _), fun m' h => absurd rfl h,
    fun _ _ _ => rfl⟩
  rw [F.a_eq_zero (by omega), mul_zero]

/-- One slot. -/
theorem mixInv_step (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ} {j : ℕ}
    (hn : 0 ≤ n) (hI : MixInv F T n j)
    (hp : ¬ (n = 0 ∧ j = 0) → mixPivot Δ ℓ n (mixSlot ℓ n j) ≠ 0) :
    MixInv F (mixStep Δ ℓ δ T n j) n (j + 1) := by
  obtain ⟨hlow, hdone, hzero, hhigh⟩ := hI
  set c := F.a 0 (-(ℓ : ℤ)) with hc
  set m := mixSlot ℓ n j with hm
  have hTm : T n m = 0 := by
    by_contra h
    obtain ⟨k, hk, hkm⟩ := hzero m h
    exact absurd (mixSlot_inj (hm ▸ hkm.symm)) (by omega)
  refine ⟨fun n' m' hn' => ?_, fun k hk => ?_, fun m' h => ?_, fun n' m' hn' => ?_⟩
  · simp only [mixStep, show n' ≠ n by omega, false_and, ite_false]
    exact hlow n' m' hn'
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have hne : mixSlot ℓ n k ≠ m := fun h => absurd (mixSlot_inj h) (by omega)
      simp only [mixStep, true_and, hne, ite_false, ← hm]
      exact hdone k hk
    · simp only [mixStep, ← hm, and_self, ite_true]
      by_cases h0 : n = 0 ∧ k = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp only [and_self, ite_true, mul_one, hm, mixSlot]
        congr 1
        push_cast
        ring
      · simp only [h0, ite_false]
        have hpiv := hp h0
        -- the difference e = F.a - c T vanishes below (n, m)
        set e : ℤ → ℤ → ℝ := fun a b => F.a a b - c * T a b with he
        have helow : ∀ n' m' : ℤ, n' < n → e n' m' = 0 := fun n' m' h => by
          simp only [he, hlow n' m' h, sub_self]
        have heprev : e n (m - 2) = 0 := by
          simp only [he]
          by_cases hk0 : k = 0
          · subst hk0
            have hT : T n (m - 2) = 0 := by
              by_contra h
              obtain ⟨k', hk', -⟩ := hzero _ h
              exact absurd hk' (Nat.not_lt_zero _)
            rw [hT, mul_zero, sub_zero]
            exact F.a_eq_zero (by simp only [hm, mixSlot]; omega)
          · have hs : m - 2 = mixSlot ℓ n (k - 1) := by
              simp only [hm, mixSlot]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
            rw [hs, hdone (k - 1) (by omega), sub_self]
        have htop := mixCasEqn_top Δ ℓ δ e n m helow heprev
        rw [show e = fun a b => F.a a b - c * T a b from rfl, mixCasEqn_diff,
          mixCasEqn_const_mul, F.eqn, zero_sub] at htop
        simp only [hTm, mul_zero, sub_zero] at htop
        field_simp
        linarith
  · by_cases h' : m' = m
    · exact ⟨j, Nat.lt_succ_self j, h'⟩
    · have : T n m' ≠ 0 := by
        simpa only [mixStep, true_and, ← hm, h', ite_false] using h
      obtain ⟨k, hk, hk'⟩ := hzero m' this
      exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
  · simp only [mixStep, show n' ≠ n by omega, false_and, ite_false]
    exact hhigh n' m' hn'

theorem mixInv_fill (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ}
    (hn : 0 ≤ n) (hI : MixInv F T n 0)
    (hp : ∀ k : ℕ, k ≤ ℓ + n.toNat → ¬ (n = 0 ∧ k = 0) → mixPivot Δ ℓ n (mixSlot ℓ n k) ≠ 0) :
    ∀ j : ℕ, j ≤ ℓ + n.toNat + 1 → MixInv F (mixFill Δ ℓ δ T n j) n j := by
  intro j
  induction j with
  | zero => intro _; exact hI
  | succ j ih =>
    intro hj
    exact mixInv_step F hn (ih (by omega)) (hp j (by omega))

/-- A full level passes to the next one. -/
theorem mixInv_next (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ} (hn : 0 ≤ n)
    (hI : MixInv F T n (ℓ + n.toNat + 1)) : MixInv F T (n + 1) 0 := by
  obtain ⟨hlow, hdone, hzero, hhigh⟩ := hI
  refine ⟨fun n' m' hn' => ?_, fun k hk => absurd hk (Nat.not_lt_zero _), fun m' h => ?_,
    fun n' m' hn' => hhigh n' m' (by omega)⟩
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hn') with h | rfl
    · exact hlow n' m' h
    · by_cases hs : 0 ≤ n' ∧ -((ℓ : ℤ) + n') ≤ m' ∧ m' ≤ (ℓ : ℤ) + n' ∧ (n' + m' + ℓ) % 2 = 0
      · obtain ⟨k, hk, rfl⟩ := exists_slot_of_supp hs
        exact hdone k (by omega)
      · have hT : T n' m' = 0 := by
          by_contra h
          obtain ⟨k, hk, rfl⟩ := hzero m' h
          exact hs ⟨hn, by simp only [mixSlot]; omega, by simp only [mixSlot]; omega,
            by simp only [mixSlot]; omega⟩
        rw [F.a_eq_zero hs, hT, mul_zero]
  · exact absurd (hhigh (n + 1) m' (by omega)) h

theorem mixInv_table (F : MixedCasimirFormalBlock Δ ℓ δ) {K : ℕ} (hp : MixPivotsNe Δ ℓ K) :
    ∀ n : ℕ, n ≤ K → MixInv F (mixTable Δ ℓ δ n) n (ℓ + n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    have := mixInv_fill F le_rfl (mixInv_start F)
      (fun k hk h0 => hp 0 (Nat.zero_le _) k (by simpa using hk) (by simpa using h0))
      (ℓ + 1) (by simp)
    simpa [mixTable] using this
  | succ n ih =>
    intro hn
    have hih : MixInv F (mixTable Δ ℓ δ n) (n : ℤ) (ℓ + (n : ℤ).toNat + 1) := by
      rw [Int.toNat_natCast]; exact ih (by omega)
    have hnext : MixInv F (mixTable Δ ℓ δ n) ((n + 1 : ℕ) : ℤ) 0 := by
      have := mixInv_next F (by omega) hih
      simpa using this
    have := mixInv_fill F (by omega) hnext
      (fun k hk h0 => hp (n + 1) hn k (by simpa using hk) (by omega))
      (ℓ + (n + 1) + 1) (by simp)
    exact this

/-- **Every formal block is the recursion.** Off the pivot zeros of levels `≤ K`, the
coefficients of a formal mixed Casimir block on levels `≤ K` are its leading coefficient times
`mixRec`. -/
theorem MixedCasimirFormalBlock.a_eq_mixRec (F : MixedCasimirFormalBlock Δ ℓ δ) {K : ℕ}
    (hp : MixPivotsNe Δ ℓ K) {n : ℤ} (hn : n ≤ K) (m : ℤ) :
    F.a n m = F.a 0 (-(ℓ : ℤ)) * mixRec Δ ℓ δ n m := by
  rcases lt_or_ge n 0 with h | h
  · rw [F.a_eq_zero (by omega)]
    obtain ⟨-, -, -, hhigh⟩ := mixInv_table F hp 0 (Nat.zero_le _)
    simp only [mixRec, show n.toNat = 0 by omega]
    obtain ⟨hlow, -, -, -⟩ := mixInv_table F hp 0 (Nat.zero_le _)
    have := hlow n m (by simpa using h)
    rw [F.a_eq_zero (by omega)] at this
    rcases eq_or_ne (F.a 0 (-(ℓ : ℤ))) 0 with hc | hc
    · rw [hc, zero_mul]
    · have h2 : mixTable Δ ℓ δ 0 n m = 0 := by
        rcases mul_eq_zero.mp this.symm with h3 | h3
        · exact absurd h3 hc
        · simpa using h3
      simp [h2]
  · obtain ⟨hlow, hdone, hzero, -⟩ := mixInv_table F hp n.toNat (by omega)
    have hnn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg h
    rw [hnn] at hlow hdone hzero
    simp only [mixRec]
    by_cases hs : 0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m + ℓ) % 2 = 0
    · obtain ⟨k, hk, rfl⟩ := exists_slot_of_supp hs
      exact hdone k (by omega)
    · have hT : mixTable Δ ℓ δ n.toNat n m = 0 := by
        by_contra hT
        obtain ⟨k, hk, rfl⟩ := hzero m hT
        exact hs ⟨h, by simp only [mixSlot]; omega, by simp only [mixSlot]; omega,
          by simp only [mixSlot]; omega⟩
      rw [F.a_eq_zero hs, hT, mul_zero]

theorem MixedCasimirFormalBlock.levelSum_eq_mixLevelSum (F : MixedCasimirFormalBlock Δ ℓ δ)
    {K : ℕ} (hp : MixPivotsNe Δ ℓ K) {n : ℕ} (hn : n ≤ K) :
    F.levelSum n = F.a 0 (-(ℓ : ℤ)) * mixLevelSum Δ ℓ δ n := by
  simp only [MixedCasimirFormalBlock.levelSum, mixLevelSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact F.a_eq_mixRec hp (by exact_mod_cast hn) _

/-- **The radial coefficients of `G^{RP}` to order `K`** are the recursion's, times `c₀`. -/
theorem MixedCasimirFormalBlock.rpCoeff_eq_mixRpCoeff (F : MixedCasimirFormalBlock Δ ℓ δ)
    {K : ℕ} (hp : MixPivotsNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) :
    F.rpCoeff k = F.a 0 (-(ℓ : ℤ)) * mixRpCoeff Δ ℓ δ k := by
  simp only [MixedCasimirFormalBlock.rpCoeff, mixRpCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [F.levelSum_eq_mixLevelSum hp (by simp at hi; omega)]
  ring

/-- **Ratio form.** For `k ≤ K`, `c_k · ĉ₀ = c₀ · ĉ_k`, with `ĉ` the recursion's coefficients:
the radial ratios of every formal block up to order `K` are fixed by the recursion. -/
theorem MixedCasimirFormalBlock.rpCoeff_ratio_eq (F : MixedCasimirFormalBlock Δ ℓ δ)
    {K : ℕ} (hp : MixPivotsNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) :
    F.rpCoeff k * mixRpCoeff Δ ℓ δ 0 = F.rpCoeff 0 * mixRpCoeff Δ ℓ δ k := by
  rw [F.rpCoeff_eq_mixRpCoeff hp hk, F.rpCoeff_eq_mixRpCoeff hp (Nat.zero_le K)]
  ring

end MixedBlockUniqueness

/-! ## D. Where the pivots vanish -/

section MixedBlockPivots

/-- Level `0` never resonates: off the leading slot, `ℓ(ℓ + 1) - m(m - 1) > 0`. -/
theorem mixPivot_level_zero_ne (Δ : ℝ) {ℓ k : ℕ} (hk : k ≤ ℓ) (hk0 : k ≠ 0) :
    mixPivot Δ ℓ 0 (mixSlot ℓ 0 k) ≠ 0 := by
  simp only [mixPivot, mixSlot]
  push_cast
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have h2 : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
  nlinarith

/-- **No resonance at large `Δ`.** For `Δ > ℓ(ℓ + 1)/2 + 9/8` every pivot of every level is
nonzero, so `MixPivotsNe Δ ℓ K` holds for all `K`. -/
theorem mixPivotsNe_of_large {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) * (ℓ + 1) / 2 + 9 / 8 < Δ) (K : ℕ) :
    MixPivotsNe Δ ℓ K := by
  intro n _ k hk h0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mixPivot_level_zero_ne Δ (by simpa using hk) (by omega)
  · simp only [mixPivot, mixSlot]
    push_cast
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : ∀ x : ℝ, -1 / 4 ≤ x * (x - 1) := fun x => by nlinarith [sq_nonneg (2 * x - 1)]
    have := hm (2 * (k : ℝ) - (ℓ + n))
    have hℓ : (0 : ℝ) ≤ ℓ := by positivity
    have hℓℓ : (0 : ℝ) ≤ ℓ * (ℓ + 1) := mul_nonneg hℓ (by linarith)
    have hX : (0 : ℝ) ≤ 2 * Δ + n - 3 := by linarith
    have hnX := mul_nonneg (sub_nonneg.mpr hn1) hX
    intro h
    nlinarith

end MixedBlockPivots

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
