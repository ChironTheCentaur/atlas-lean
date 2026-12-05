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

1. **Section A (`MixedBlockPivot`):** on level `n` the equation `mixCasEqn (n + 1) (m - 1)` has
   exactly two unknowns (`mixCasEqn_level`): `a n m` with the left pivot
   `mixPivot Δ ℓ n m = 2 (ℓ(ℓ + 1) - m(m - 1) - n(2Δ + n - 3))` and `a n (m - 2)` with the right
   pivot `mixPivotRight Δ ℓ n (m - 2)`, `mixPivotRight Δ ℓ n m = -2 (ℓ(ℓ + 1) - m(m + 1) -
   n(2Δ + n - 3))` (`mixCasEqn_top`, `mixCasEqn_topRight`). Both are `δ`-independent, and
   `mixPivot` at `m = -j` and `mixPivotRight` at `m = j` are `±2 (C₂(Δ, ℓ) - C₂(Δ + n, j))`
   (`mixPivot_eq_casimir`, `mixPivotRight_eq_casimir`). Linearity: `mixCasEqn_diff`,
   `mixCasEqn_const_mul`.
2. **Section B (`MixedBlockRecursion`):** the recursion. `mixStep` sets the slot
   `m = 2k - (ℓ + n)` of level `n` from its left equation (and the leading slot `(0, -ℓ)` to `1`),
   `mixStepRight` from its right equation; `mixFillLeft` / `mixFillRight` sweep a level from either
   end. Level `0` is swept from the left (`mixTable 0`); every level `n ≥ 1` two-sided
   (`mixFillSym`): slots with `m ≤ 0` from the left, slots with `m > 0` from the right, so each
   division is by `±2 (C₂(Δ, ℓ) - C₂(Δ + n, |m|))`. `mixRec Δ ℓ δ n m` reads the table. All
   recursions are structural on `ℕ`. `mixLevelSum` and `mixRpCoeff` are its diagonal
   coefficients of `g` and of `G^{RP} = ((1 - ρ)/(1 + ρ))^{2δ} g`, in the conventions of
   `levelSum` and `rpCoeff`.
3. **Section C (`MixedBlockUniqueness`):** `MixPivotsSymNe Δ ℓ K` says no pivot the two-sided sweep
   of levels `1, …, K` divides by vanishes (level `0` never does). Under it,
   * `MixedCasimirFormalBlock.a_eq_mixRec`: `F.a n m = F.a 0 (-ℓ) · mixRec Δ ℓ δ n m` for every
     formal block `F`, every level `n ≤ K` and every `m`;
   * `levelSum_eq_mixLevelSum`, `rpCoeff_eq_mixRpCoeff`, `rpCoeff_ratio_eq`: the diagonal
     coefficients, so every radial ratio `c_k / c₀` with `k ≤ K` is the recursion's value.
4. **Section D (`MixedBlockPivots`):**
   * `mixPivotsSymNe_iff`: `MixPivotsSymNe Δ ℓ K ↔ ¬ mixedResonantK Δ ℓ K`, i.e. the sweep fails
     exactly at a Casimir degeneracy `C₂(Δ + n, j) = C₂(Δ, ℓ)`, `1 ≤ n ≤ K`, `j ≤ ℓ + n`,
     `j ≡ ℓ + n (mod 2)`;
   * `mixPivotsSymNe_of_le_two`: no degeneracy for `ℓ ≤ 2` strictly above unitarity, at every
     order; `mixPivotsSymNe_of_large`: none for `Δ > ℓ(ℓ + 1)/2 + 1`, at every spin and order;
   * `one_le_mixRpCoeff_zero`: `1 ≤ mixRpCoeff Δ ℓ δ 0` (it equals `4^ℓ / C(2ℓ, ℓ)`), so
     `rpCoeff_div_eq` gives `c_k = c₀ · (mixRpCoeff k / mixRpCoeff 0)`.

## Why two-sided

The first version (PR #110 at `f99f73402`) swept every level from the left. For `m > 0` the left
pivot compares `C₂(Δ, ℓ)` with `C₂(Δ + n, m - 1)`, which is not a Casimir degeneracy of the
block, so the sweep divided by `0` at ordinary points: `(ℓ, Δ) = (0, 1), (2, 4), (3, 6), (4, 8),
(4, 11)` all fail at level `1`. The two-sided sweep is defined at all five (and at every point
with `ℓ ≤ 2` above unitarity), and an exact-rational mirror (P46-B2 work folder) checks that its
table satisfies every equation of levels `≤ 13` there, including the ones it does not use.

## How this is used

A certificate at derivative order `Λ` (packet P46-C) needs `c₀, …, c_Λ` of every block. With
this module those are `F.a 0 (-ℓ) · mixRpCoeff Δ ℓ δ k`: one recursion, no closed form per order,
no named ratio hypothesis per spin; the only side condition is `MixPivotsSymNe Δ ℓ Λ`, i.e. no
Casimir degeneracy at levels `≤ Λ`.

## Provenance and scope

The recursion is the equations themselves; nothing is fitted. A Python mirror of `mixStep`
(packet P46-B work folder, `num/mixrec.py`) reproduces the closed forms `rpB1` … `rpB5` of
`Bootstrap3DMixedRadialRecursion(Lambda5)` exactly at random rational points, and agrees with an
independent float evaluation of the blocks (radial recursion with all three pole families,
Casimir-PDE checked) to `10⁻¹²` relative at `Λ = 11`. Existence of a formal solution (the
equations the sweep does not use: at level `1` the top edge `M = ℓ + 1`, at levels `N ≥ 2` the
middle equation `M ∈ {0, 1}`) is not proved here: as in `Bootstrap3DMixedCasimirPDE`, the block
hypotheses carry a formal Casimir series. That series' convergence is not formalised, nor is
conformal invariance of the lattice `ℤ³` Ising model.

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

/-- The coefficient of `a n m` in `mixCasEqn (n + 1) (m + 1)` (its fifth term):
`-2 (ℓ(ℓ + 1) - m(m + 1) - n(2Δ + n - 3))`. It does not depend on `δ`. For `m > 0` it is
`-2 (C₂(Δ, ℓ) - C₂(Δ + n, m))` (`mixPivotRight_eq_casimir`), so it vanishes only at a genuine
Casimir degeneracy, while `mixPivot` at `m > 0` compares with spin `m - 1`. -/
def mixPivotRight (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ :=
  -2 * ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m + 1) - (n : ℝ) * (2 * Δ + n - 3))

/-- The fifth term of the equation is the right pivot times the coefficient. -/
theorem mixTerm_pivotRight (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    mixTerm Δ ℓ δ a n m (-2) 0 0 0 (-4) (-8) = mixPivotRight Δ ℓ n m * a n m := by
  simp only [mixTerm, mixCoef, mixMu, mixNu, mixPivotRight, casimir3d]
  ring

/-- `mixPivot` at `m = -j ≤ 0` is `2 (C₂(Δ, ℓ) - C₂(Δ + n, j))`. -/
theorem mixPivot_eq_casimir (Δ : ℝ) (ℓ n j : ℕ) :
    mixPivot Δ ℓ n (-(j : ℤ)) = 2 * (casimir3d Δ ℓ - casimir3d (Δ + n) j) := by
  simp only [mixPivot, casimir3d]
  push_cast
  ring

/-- `mixPivotRight` at `m = j ≥ 0` is `-2 (C₂(Δ, ℓ) - C₂(Δ + n, j))`. -/
theorem mixPivotRight_eq_casimir (Δ : ℝ) (ℓ n j : ℕ) :
    mixPivotRight Δ ℓ n (j : ℤ) = -2 * (casimir3d Δ ℓ - casimir3d (Δ + n) j) := by
  simp only [mixPivotRight, casimir3d]
  push_cast
  ring

/-- **The two level-`n` terms.** If `e` vanishes on every level below `n`, the equation
`mixCasEqn (n + 1) (m - 1)` has exactly two terms: `a n m` with the left pivot and `a n (m - 2)`
with the right pivot. -/
theorem mixCasEqn_level (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (hlow : ∀ n' m' : ℤ, n' < n → e n' m' = 0) :
    mixCasEqn Δ ℓ δ e (n + 1) (m - 1) =
      mixPivot Δ ℓ n m * e n m + mixPivotRight Δ ℓ n (m - 2) * e n (m - 2) := by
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
  simp only [mixCasEqn, ht1, ht2, ht3, mixTerm_pivot, mixTerm_pivotRight]
  simp only [mixTerm, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, mul_zero, add_zero]

/-- **Triangularity (left).** If `e` vanishes on every level below `n` and at `(n, m - 2)`, the
equation `mixCasEqn (n + 1) (m - 1)` reduces to its left pivot term. -/
theorem mixCasEqn_top (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (hlow : ∀ n' m' : ℤ, n' < n → e n' m' = 0) (hprev : e n (m - 2) = 0) :
    mixCasEqn Δ ℓ δ e (n + 1) (m - 1) = mixPivot Δ ℓ n m * e n m := by
  rw [mixCasEqn_level Δ ℓ δ e n m hlow, hprev, mul_zero, add_zero]

/-- **Triangularity (right).** If `e` vanishes on every level below `n` and at `(n, m + 2)`, the
equation `mixCasEqn (n + 1) (m + 1)` reduces to its right pivot term. -/
theorem mixCasEqn_topRight (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (hlow : ∀ n' m' : ℤ, n' < n → e n' m' = 0) (hnext : e n (m + 2) = 0) :
    mixCasEqn Δ ℓ δ e (n + 1) (m + 1) = mixPivotRight Δ ℓ n m * e n m := by
  have h := mixCasEqn_level Δ ℓ δ e n (m + 2) hlow
  rw [show m + 2 - 1 = m + 1 by ring, show m + 2 - 2 = m by ring, hnext, mul_zero, zero_add] at h
  exact h

/-- Level `0` never resonates: off the leading slot, `ℓ(ℓ + 1) - m(m - 1) > 0`. -/
theorem mixPivot_level_zero_pos (Δ : ℝ) {ℓ k : ℕ} (hk : k ≤ ℓ) (hk0 : k ≠ 0) :
    0 < mixPivot Δ ℓ 0 (2 * (k : ℤ) - ((ℓ : ℤ) + 0)) := by
  simp only [mixPivot]
  push_cast
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have h2 : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
  nlinarith

/-- At level `0` the right pivot of every slot but the last is negative:
`ℓ(ℓ + 1) - m(m + 1) = (ℓ - m)(ℓ + m + 1) > 0` for `-ℓ ≤ m < ℓ`. -/
theorem mixPivotRight_level_zero_neg (Δ : ℝ) {ℓ k : ℕ} (hk : k < ℓ) :
    mixPivotRight Δ ℓ 0 (2 * (k : ℤ) - ((ℓ : ℤ) + 0)) < 0 := by
  simp only [mixPivotRight]
  push_cast
  have h2 : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * ℓ - 2 * k) (by linarith : (0 : ℝ) < 2 * k + 1)]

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

/-- Fill slots `0, …, j - 1` of level `n` from the left (each from its left equation),
starting from the table `T`. -/
def mixFillLeft (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => mixStep Δ ℓ δ (mixFillLeft Δ ℓ δ T n j) n j

/-- One right step: set slot `k` of level `n` from the equation `mixCasEqn (n + 1) (slot + 1)`,
whose only level-`n` unknowns are `a n slot` (right pivot) and `a n (slot + 2)`. -/
def mixStepRight (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (k : ℕ) : ℤ → ℤ → ℝ :=
  fun n' m' =>
    if n' = n ∧ m' = mixSlot ℓ n k then
      -mixCasEqn Δ ℓ δ T (n + 1) (mixSlot ℓ n k + 1) / mixPivotRight Δ ℓ n (mixSlot ℓ n k)
    else T n' m'

/-- Fill the top `r` slots `ℓ + n, ℓ + n - 1, …` of level `n` from the right. -/
def mixFillRight (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | r + 1 => mixStepRight Δ ℓ δ (mixFillRight Δ ℓ δ T n r) n (ℓ + n.toNat - r)

/-- **The two-sided sweep of a level `n ≥ 1`.** The slots with `m ≤ 0`
(`k = 0, …, (ℓ + n)/2`) are filled from the left, the slots with `m > 0`
(`(ℓ + n + 1)/2` of them) from the right. Each side uses its own pivot, which at `m ≤ 0`
(left) and `m > 0` (right) is `±2 (C₂(Δ, ℓ) - C₂(Δ + n, |m|))`. Level `0` is swept from the left
only (`mixTable`), because there the right pivot of the top slot `m = ℓ` is `0`. -/
def mixFillSym (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) : ℤ → ℤ → ℝ :=
  mixFillRight Δ ℓ δ (mixFillLeft Δ ℓ δ T n ((ℓ + n.toNat) / 2 + 1)) n ((ℓ + n.toNat + 1) / 2)

/-- The table with levels `0, …, n` filled: level `0` from the left, levels `≥ 1` two-sided. -/
def mixTable (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 (ℓ + 1)
  | n + 1 => mixFillSym Δ ℓ δ (mixTable Δ ℓ δ n) ((n + 1 : ℕ) : ℤ)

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

/-- The pivot actually used for slot `m` of a level `n ≥ 1`: the left pivot for `m ≤ 0`, the right
pivot for `m > 0`. -/
def mixPivotSym (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ :=
  if m ≤ 0 then mixPivot Δ ℓ n m else mixPivotRight Δ ℓ n m

theorem mixPivotSym_of_nonpos {Δ : ℝ} {ℓ : ℕ} {n m : ℤ} (h : m ≤ 0) :
    mixPivotSym Δ ℓ n m = mixPivot Δ ℓ n m := by
  simp [mixPivotSym, h]

theorem mixPivotSym_of_pos {Δ : ℝ} {ℓ : ℕ} {n m : ℤ} (h : ¬ m ≤ 0) :
    mixPivotSym Δ ℓ n m = mixPivotRight Δ ℓ n m := by
  simp [mixPivotSym, h]

/-- No pivot of the two-sided sweep of levels `1, …, K` vanishes. (Level `0` never resonates,
`mixPivot_level_zero_pos`, so it needs no condition.) -/
def MixPivotsSymNe (Δ : ℝ) (ℓ : ℕ) (K : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ K → ∀ k : ℕ, k ≤ ℓ + n → mixPivotSym Δ ℓ n (mixSlot ℓ n k) ≠ 0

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
    (hn : 0 ≤ n) (hI : MixInv F T n 0) {J : ℕ}
    (hp : ∀ k : ℕ, k < J → ¬ (n = 0 ∧ k = 0) → mixPivot Δ ℓ n (mixSlot ℓ n k) ≠ 0) :
    ∀ j : ℕ, j ≤ J → MixInv F (mixFillLeft Δ ℓ δ T n j) n j := by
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

/-- The invariant of the two-sided sweep: as `MixInv`, but with the filled slots of level `n` any
set `D` of slot indices. -/
def MixInvD (F : MixedCasimirFormalBlock Δ ℓ δ) (T : ℤ → ℤ → ℝ) (n : ℤ) (D : ℕ → Prop) : Prop :=
  (∀ n' m', n' < n → F.a n' m' = F.a 0 (-(ℓ : ℤ)) * T n' m') ∧
    (∀ k, D k → F.a n (mixSlot ℓ n k) = F.a 0 (-(ℓ : ℤ)) * T n (mixSlot ℓ n k)) ∧
    (∀ m', T n m' ≠ 0 → ∃ k, D k ∧ m' = mixSlot ℓ n k) ∧
    (∀ n' m', n < n' → T n' m' = 0)

theorem mixInvD_congr (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ}
    {D D' : ℕ → Prop} (h : ∀ k, D k ↔ D' k) (hI : MixInvD F T n D) : MixInvD F T n D' := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, fun k hk => h2 k ((h k).2 hk), fun m' hm => ?_, h4⟩
  obtain ⟨k, hk, hk'⟩ := h3 m' hm
  exact ⟨k, (h k).1 hk, hk'⟩

theorem mixInvD_of_mixInv (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ} {j : ℕ}
    (hI : MixInv F T n j) : MixInvD F T n (fun k => k < j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, h2, fun m' hm => ?_, h4⟩
  obtain ⟨k, hk, hk'⟩ := h3 m' hm
  exact ⟨k, hk, hk'⟩

theorem mixInv_of_mixInvD (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ} {j : ℕ}
    (hI : MixInvD F T n (fun k => k < j)) : MixInv F T n j := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, h2, fun m' hm => ?_, h4⟩
  obtain ⟨k, hk, hk'⟩ := h3 m' hm
  exact ⟨k, hk, hk'⟩

/-- One right slot. -/
theorem mixInvD_stepRight (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ}
    {D : ℕ → Prop} {k : ℕ} (hn : 0 ≤ n) (hI : MixInvD F T n D) (hk : ¬ D k)
    (hnext : (k = ℓ + n.toNat ∧ ¬ D (k + 1)) ∨ D (k + 1))
    (hp : mixPivotRight Δ ℓ n (mixSlot ℓ n k) ≠ 0) :
    MixInvD F (mixStepRight Δ ℓ δ T n k) n (fun k' => D k' ∨ k' = k) := by
  obtain ⟨hlow, hdone, hzero, hhigh⟩ := hI
  have hnn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  set c := F.a 0 (-(ℓ : ℤ)) with hc
  set m := mixSlot ℓ n k with hm
  have hTm : T n m = 0 := by
    by_contra h
    obtain ⟨k', hk', hkm⟩ := hzero m h
    have := mixSlot_inj (hm.symm.trans hkm)
    subst this
    exact hk hk'
  refine ⟨fun n' m' hn' => ?_, fun k' hk' => ?_, fun m' h => ?_, fun n' m' hn' => ?_⟩
  · simp only [mixStepRight, show n' ≠ n by omega, false_and, ite_false]
    exact hlow n' m' hn'
  · rcases hk' with hk' | hkk
    · have hne : mixSlot ℓ n k' ≠ m := by
        intro h
        have := mixSlot_inj (h.trans hm)
        subst this
        exact hk hk'
      simp only [mixStepRight, true_and, hne, ite_false, ← hm]
      exact hdone k' hk'
    · rw [hkk]
      simp only [mixStepRight, ← hm, and_self, ite_true]
      set e : ℤ → ℤ → ℝ := fun a b => F.a a b - c * T a b with he
      have helow : ∀ n' m' : ℤ, n' < n → e n' m' = 0 := fun n' m' h => by
        simp only [he, hlow n' m' h, sub_self]
      have henext : e n (m + 2) = 0 := by
        simp only [he]
        rcases hnext with ⟨hkL, hnD⟩ | hD
        · have hs : ¬ (0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m + 2 ∧ m + 2 ≤ (ℓ : ℤ) + n ∧
              (n + (m + 2) + ℓ) % 2 = 0) := by
            simp only [hm, mixSlot]
            omega
          have hT : T n (m + 2) = 0 := by
            by_contra h
            obtain ⟨k', hk', hkm'⟩ := hzero _ h
            have hk1 : k' = k + 1 := by
              simp only [hm, mixSlot] at hkm'
              omega
            subst hk1
            exact hnD hk'
          rw [hT, mul_zero, sub_zero]
          exact F.a_eq_zero hs
        · have hs : m + 2 = mixSlot ℓ n (k + 1) := by
            simp only [hm, mixSlot]
            push_cast
            ring
          rw [hs, hdone (k + 1) hD, sub_self]
      have htop := mixCasEqn_topRight Δ ℓ δ e n m helow henext
      rw [show e = fun a b => F.a a b - c * T a b from rfl, mixCasEqn_diff,
        mixCasEqn_const_mul, F.eqn, zero_sub] at htop
      simp only [hTm, mul_zero, sub_zero] at htop
      field_simp
      linarith
  · by_cases h' : m' = m
    · exact ⟨k, Or.inr rfl, h'⟩
    · have : T n m' ≠ 0 := by
        simpa only [mixStepRight, true_and, ← hm, h', ite_false] using h
      obtain ⟨k', hk', hk''⟩ := hzero m' this
      exact ⟨k', Or.inl hk', hk''⟩
  · simp only [mixStepRight, show n' ≠ n by omega, false_and, ite_false]
    exact hhigh n' m' hn'

/-- The right sweep: after `r` right steps, the left slots `< jL` and the top `r` slots are
filled. -/
theorem mixInvD_fillRight (F : MixedCasimirFormalBlock Δ ℓ δ) {T : ℤ → ℤ → ℝ} {n : ℤ}
    (hn : 0 ≤ n) {jL R : ℕ} (hI : MixInvD F T n (fun k => k < jL))
    (hR : R + jL ≤ ℓ + n.toNat + 1)
    (hp : ∀ r : ℕ, r < R → mixPivotRight Δ ℓ n (mixSlot ℓ n (ℓ + n.toNat - r)) ≠ 0) :
    ∀ r : ℕ, r ≤ R → MixInvD F (mixFillRight Δ ℓ δ T n r) n
      (fun k => k < jL ∨ (ℓ + n.toNat + 1 - r ≤ k ∧ k ≤ ℓ + n.toNat)) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact mixInvD_congr F (fun k => by omega) hI
  | succ r ih =>
    intro hr
    have hs := mixInvD_stepRight F (k := ℓ + n.toNat - r) hn (ih (by omega)) (by omega)
      (by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · left; omega
        · right; omega)
      (hp r (by omega))
    exact mixInvD_congr F (fun k => by omega) hs

theorem mixInv_table (F : MixedCasimirFormalBlock Δ ℓ δ) {K : ℕ} (hp : MixPivotsSymNe Δ ℓ K) :
    ∀ n : ℕ, n ≤ K → MixInv F (mixTable Δ ℓ δ n) n (ℓ + n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    have := mixInv_fill F le_rfl (mixInv_start F) (J := ℓ + 1)
      (fun k hk h0 => (mixPivot_level_zero_pos Δ (ℓ := ℓ) (k := k) (by omega)
        (fun h => h0 ⟨rfl, h⟩)).ne') (ℓ + 1) le_rfl
    simpa [mixTable] using this
  | succ n ih =>
    intro hn
    have hih : MixInv F (mixTable Δ ℓ δ n) (n : ℤ) (ℓ + (n : ℤ).toNat + 1) := by
      rw [Int.toNat_natCast]; exact ih (by omega)
    have hnext : MixInv F (mixTable Δ ℓ δ n) ((n + 1 : ℕ) : ℤ) 0 := by
      have := mixInv_next F (by omega) hih
      simpa using this
    have hL := mixInv_fill F (by omega) hnext (J := (ℓ + (n + 1)) / 2 + 1)
      (fun k hk _ => by
        have h := hp (n + 1) (by omega) hn k (by omega)
        have hm : mixSlot ℓ ((n + 1 : ℕ) : ℤ) k ≤ 0 := by
          simp only [mixSlot]
          omega
        rwa [mixPivotSym_of_nonpos hm] at h)
      ((ℓ + (n + 1)) / 2 + 1) le_rfl
    have hR := mixInvD_fillRight F (n := ((n + 1 : ℕ) : ℤ)) (by omega) (mixInvD_of_mixInv F hL)
      (R := (ℓ + (n + 1) + 1) / 2) (by rw [Int.toNat_natCast]; omega)
      (fun r hr => by
        rw [Int.toNat_natCast]
        have h := hp (n + 1) (by omega) hn (ℓ + (n + 1) - r) (by omega)
        have hm : ¬ mixSlot ℓ ((n + 1 : ℕ) : ℤ) (ℓ + (n + 1) - r) ≤ 0 := by
          simp only [mixSlot]
          omega
        rwa [mixPivotSym_of_pos hm] at h)
      ((ℓ + (n + 1) + 1) / 2) le_rfl
    have hfull := mixInv_of_mixInvD F (j := ℓ + (n + 1) + 1)
      (mixInvD_congr F (fun k => by rw [Int.toNat_natCast]; omega) hR)
    simpa [mixTable, mixFillSym, Int.toNat_natCast] using hfull

/-- **Every formal block is the recursion.** Off the pivot zeros of levels `≤ K`, the
coefficients of a formal mixed Casimir block on levels `≤ K` are its leading coefficient times
`mixRec`. -/
theorem MixedCasimirFormalBlock.a_eq_mixRec (F : MixedCasimirFormalBlock Δ ℓ δ) {K : ℕ}
    (hp : MixPivotsSymNe Δ ℓ K) {n : ℤ} (hn : n ≤ K) (m : ℤ) :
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
    {K : ℕ} (hp : MixPivotsSymNe Δ ℓ K) {n : ℕ} (hn : n ≤ K) :
    F.levelSum n = F.a 0 (-(ℓ : ℤ)) * mixLevelSum Δ ℓ δ n := by
  simp only [MixedCasimirFormalBlock.levelSum, mixLevelSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact F.a_eq_mixRec hp (by exact_mod_cast hn) _

/-- **The radial coefficients of `G^{RP}` to order `K`** are the recursion's, times `c₀`. -/
theorem MixedCasimirFormalBlock.rpCoeff_eq_mixRpCoeff (F : MixedCasimirFormalBlock Δ ℓ δ)
    {K : ℕ} (hp : MixPivotsSymNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) :
    F.rpCoeff k = F.a 0 (-(ℓ : ℤ)) * mixRpCoeff Δ ℓ δ k := by
  simp only [MixedCasimirFormalBlock.rpCoeff, mixRpCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [F.levelSum_eq_mixLevelSum hp (by simp at hi; omega)]
  ring

/-- **Ratio form.** For `k ≤ K`, `c_k · ĉ₀ = c₀ · ĉ_k`, with `ĉ` the recursion's coefficients:
the radial ratios of every formal block up to order `K` are fixed by the recursion. -/
theorem MixedCasimirFormalBlock.rpCoeff_ratio_eq (F : MixedCasimirFormalBlock Δ ℓ δ)
    {K : ℕ} (hp : MixPivotsSymNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) :
    F.rpCoeff k * mixRpCoeff Δ ℓ δ 0 = F.rpCoeff 0 * mixRpCoeff Δ ℓ δ k := by
  rw [F.rpCoeff_eq_mixRpCoeff hp hk, F.rpCoeff_eq_mixRpCoeff hp (Nat.zero_le K)]
  ring

end MixedBlockUniqueness

/-! ## D. Where the pivots vanish -/

section MixedBlockPivots

/-- A Casimir degeneracy at some level `1 ≤ n ≤ K`: a spin `j ≤ ℓ + n` with `j ≡ ℓ + n (mod 2)`
and `C₂(Δ + n, j) = C₂(Δ, ℓ)`. These are the only points where the two-sided sweep divides by
`0`. -/
def mixedResonantK (Δ : ℝ) (ℓ : ℕ) (K : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ K ∧ ∃ j : ℕ, j ≤ ℓ + n ∧ (ℓ + n + j) % 2 = 0 ∧
    casimir3d (Δ + n) j = casimir3d Δ ℓ

/-- **The pivots of the two-sided sweep vanish exactly at Casimir degeneracies.** -/
theorem mixPivotsSymNe_iff {Δ : ℝ} {ℓ : ℕ} {K : ℕ} :
    MixPivotsSymNe Δ ℓ K ↔ ¬ mixedResonantK Δ ℓ K := by
  constructor
  · rintro hp ⟨n, hn1, hnK, j, hj, hpar, hcas⟩
    have h := hp n hn1 hnK ((ℓ + n - j) / 2) (by omega)
    have hs : mixSlot ℓ n ((ℓ + n - j) / 2) = -(j : ℤ) := by
      simp only [mixSlot]
      omega
    rw [hs, mixPivotSym_of_nonpos (by omega), mixPivot_eq_casimir, hcas, sub_self, mul_zero] at h
    exact h rfl
  · intro hres n hn1 hnK k hk h
    apply hres
    by_cases hm : mixSlot ℓ n k ≤ 0
    · set j := (-(mixSlot ℓ n k)).toNat with hjdef
      have hj : (j : ℤ) = -(mixSlot ℓ n k) := Int.toNat_of_nonneg (by omega)
      have hs : mixSlot ℓ n k = -(j : ℤ) := by omega
      rw [mixPivotSym_of_nonpos hm, hs, mixPivot_eq_casimir] at h
      refine ⟨n, hn1, hnK, j, ?_, ?_, by linarith⟩
      · simp only [mixSlot] at hj
        omega
      · simp only [mixSlot] at hj
        omega
    · set j := (mixSlot ℓ n k).toNat with hjdef
      have hj : (j : ℤ) = mixSlot ℓ n k := Int.toNat_of_nonneg (by omega)
      rw [mixPivotSym_of_pos hm, ← hj, mixPivotRight_eq_casimir] at h
      refine ⟨n, hn1, hnK, j, ?_, ?_, by linarith⟩
      · simp only [mixSlot] at hj
        omega
      · simp only [mixSlot] at hj
        omega

/-- **No resonance at large `Δ`.** For `Δ > ℓ(ℓ + 1)/2 + 1` the two-sided sweep never divides by
`0`, at every order. -/
theorem mixPivotsSymNe_of_large {Δ : ℝ} {ℓ : ℕ} (hΔ : (ℓ : ℝ) * (ℓ + 1) / 2 + 1 < Δ) (K : ℕ) :
    MixPivotsSymNe Δ ℓ K := by
  rw [mixPivotsSymNe_iff]
  rintro ⟨n, hn1, -, j, -, -, hcas⟩
  simp only [casimir3d] at hcas
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hℓ : (0 : ℝ) ≤ ℓ := by positivity
  have hj : (0 : ℝ) ≤ j := by positivity
  have hX : (0 : ℝ) ≤ 2 * Δ + n - 3 := by nlinarith
  nlinarith [mul_nonneg hℓ hℓ, mul_nonneg hj hj, mul_nonneg (sub_nonneg.mpr hn) hX]

/-- **Spins `ℓ ≤ 2` never resonate above unitarity** (strict bound, as `hunit` of
`MixedOddBlockData`), at every order. This covers `(ℓ, Δ) = (0, 1)` and `(2, 4)`, where the
left-only sweep of the first version divided by `0`. -/
theorem mixPivotsSymNe_of_le_two {Δ : ℝ} {ℓ : ℕ} (hℓ : ℓ ≤ 2)
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)) (K : ℕ) :
    MixPivotsSymNe Δ ℓ K := by
  rw [mixPivotsSymNe_iff]
  rintro ⟨n, hn1, -, j, -, hpar, hcas⟩
  simp only [casimir3d] at hcas
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hj : (0 : ℝ) ≤ j := by positivity
  rcases hunit with ⟨rfl, hΔ⟩ | ⟨hℓ1, hΔ⟩
  · push_cast at hcas
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by omega
      subst h1
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      push_cast at hcas
      nlinarith
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 2)]
  · rcases (show ℓ = 1 ∨ ℓ = 2 by omega) with rfl | rfl
    · push_cast at hcas hΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ 2 * Δ - 4)]
    · push_cast at hcas hΔ
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · have h1 : n = 1 := by omega
        subst h1
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        push_cast at hcas
        nlinarith
      · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ 2 * Δ - 6)]

/-- The level-`0` sweep from `a 0 (-ℓ) = 1`: it only writes slots of level `0`, the leading
entry is `1`, and every entry is `≥ 0` (each step multiplies by
`-mixPivotRight / mixPivot > 0`). -/
theorem mixFillLeft_level_zero (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ∀ j : ℕ, j ≤ ℓ + 1 →
    (∀ n' m', mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 j n' m' ≠ 0 →
      n' = 0 ∧ ∃ k < j, m' = mixSlot ℓ 0 k) ∧
    (∀ k < j, 0 ≤ mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 j 0 (mixSlot ℓ 0 k)) ∧
    (0 < j → mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 j 0 (mixSlot ℓ 0 0) = 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ _ h => absurd rfl h, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun h => absurd h (lt_irrefl 0)⟩
  | succ j ih =>
    intro hj
    obtain ⟨hsupp, hnn, hone⟩ := ih (by omega)
    set T := mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 j with hT
    have hstep : mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 (j + 1) = mixStep Δ ℓ δ T 0 j := rfl
    -- the value written at slot `j`
    have hval : 0 ≤ mixStep Δ ℓ δ T 0 j 0 (mixSlot ℓ 0 j) := by
      simp only [mixStep, and_self, ite_true, true_and]
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        have hlow : ∀ n' m' : ℤ, n' < 0 → T n' m' = 0 := fun n' m' h => by
          by_contra hne
          exact absurd (hsupp n' m' hne).1 (by omega)
        have hlev := mixCasEqn_level Δ ℓ δ T 0 (mixSlot ℓ 0 j) hlow
        have hTj : T 0 (mixSlot ℓ 0 j) = 0 := by
          by_contra hne
          obtain ⟨-, k, hk, hkm⟩ := hsupp _ _ hne
          exact absurd (mixSlot_inj hkm) (by omega)
        have hprev : mixSlot ℓ 0 j - 2 = mixSlot ℓ 0 (j - 1) := by
          simp only [mixSlot]
          push_cast [Nat.cast_sub (by omega : 1 ≤ j)]
          ring
        rw [hlev, hTj, mul_zero, zero_add, hprev]
        have hpl := mixPivot_level_zero_pos Δ (ℓ := ℓ) (k := j) (by omega) hj0
        have hpr := mixPivotRight_level_zero_neg Δ (ℓ := ℓ) (k := j - 1) (by omega)
        have hprev0 := hnn (j - 1) (by omega)
        simp only [mixSlot] at hpl hpr hprev0 ⊢
        apply div_nonneg _ hpl.le
        nlinarith [mul_nonneg (neg_nonneg.mpr hpr.le) hprev0]
    refine ⟨fun n' m' h => ?_, fun k hk => ?_, fun _ => ?_⟩
    · rw [hstep] at h
      by_cases h' : n' = 0 ∧ m' = mixSlot ℓ 0 j
      · exact ⟨h'.1, j, Nat.lt_succ_self j, h'.2⟩
      · have : T n' m' ≠ 0 := by simpa only [mixStep, h', ite_false] using h
        obtain ⟨h1, k, hk, hk'⟩ := hsupp n' m' this
        exact ⟨h1, k, Nat.lt_succ_of_lt hk, hk'⟩
    · rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hne : mixSlot ℓ 0 k ≠ mixSlot ℓ 0 j := fun h => absurd (mixSlot_inj h) (by omega)
        simp only [mixStep, true_and, hne, ite_false]
        exact hnn k hk
      · exact hval
    · rw [hstep]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [mixStep]
      · have hne : mixSlot ℓ 0 0 ≠ mixSlot ℓ 0 j := fun h => absurd (mixSlot_inj h) (by omega)
        simp only [mixStep, true_and, hne, ite_false]
        exact hone hj0

/-- **`c₀` of the recursion is at least `1`.** The leading coefficient of `G^{RP}` is the level-`0`
diagonal sum `∑_k a 0 (2k - ℓ)`, whose first term is `1` and whose other terms are `≥ 0`. (Its
exact value is `4^ℓ / C(2ℓ, ℓ)`; not needed.) So the ratio form `rpCoeff_ratio_eq` can be divided
by `mixRpCoeff Δ ℓ δ 0`. -/
theorem one_le_mixRpCoeff_zero (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : 1 ≤ mixRpCoeff Δ ℓ δ 0 := by
  obtain ⟨-, hnn, hone⟩ := mixFillLeft_level_zero Δ ℓ δ (ℓ + 1) le_rfl
  have hsum : mixRpCoeff Δ ℓ δ 0 = ∑ k ∈ Finset.range (ℓ + 1),
      mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 (ℓ + 1) 0 (mixSlot ℓ 0 k) := by
    simp [mixRpCoeff, mixLevelSum, mixRec, mixTable, rpPref_zero, mixSlot]
  rw [hsum, Finset.sum_range_succ']
  have h0 := hone (by omega)
  have hrest : 0 ≤ ∑ k ∈ Finset.range ℓ,
      mixFillLeft Δ ℓ δ (fun _ _ => 0) 0 (ℓ + 1) 0 (mixSlot ℓ 0 (k + 1)) :=
    Finset.sum_nonneg fun k hk => hnn (k + 1) (by simp only [Finset.mem_range] at hk; omega)
  linarith

/-- With `c₀ ≥ 1`, the radial ratios of every formal block are the recursion's ratios. -/
theorem MixedCasimirFormalBlock.rpCoeff_div_eq {Δ δ : ℝ} {ℓ : ℕ}
    (F : MixedCasimirFormalBlock Δ ℓ δ) {K : ℕ} (hp : MixPivotsSymNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) :
    F.rpCoeff k = F.rpCoeff 0 * (mixRpCoeff Δ ℓ δ k / mixRpCoeff Δ ℓ δ 0) := by
  have h0 : mixRpCoeff Δ ℓ δ 0 ≠ 0 := (lt_of_lt_of_le one_pos (one_le_mixRpCoeff_zero Δ ℓ δ)).ne'
  have h := F.rpCoeff_ratio_eq hp hk
  field_simp
  linarith

end MixedBlockPivots

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
