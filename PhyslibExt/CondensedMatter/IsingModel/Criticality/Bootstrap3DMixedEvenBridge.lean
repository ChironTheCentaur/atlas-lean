/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Operator

/-!
# The `ℤ₂`-even bridge: equal-external blocks as mixed blocks, and their even-level recursion

`Bootstrap3DMixedCasimirPDE` writes the `d = 3` Casimir equation for `g^{δ/2, δ/2}` as the
32-term coefficient equations `mixCasEqn`; `Bootstrap3DCasimirPDE` writes the equal-external
equation (`δ = 0`) as the 8-term `casEqn`. This module relates the two at `δ = 0` and gives the
equal-external blocks a recursion to every order that stays valid at the unitarity bound.

1. **Section A (`EvenBridgeIdentity`).** `mixCasEqn_zero_eq_casEqn`: at `δ = 0`,
   `mixCasEqn N M = casEqn N M + casEqn (N - 1) (M - 1) + casEqn (N - 1) (M + 1) +
   casEqn (N - 2) M`.
   The mixed equations are cleared by `(r - 1)(r + 1)⁴(s - 1)(s + 1)⁴`, the equal-external ones by
   `(r - 1)(r + 1)³(s - 1)(s + 1)³`; the extra factor `(1 + r)(1 + s) = 1 + r + s + rs` is the
   four shifts. `CasimirFormalBlock.toMixedZero (hℓ : Even ℓ)`: every formal equal-external block
   of even spin is a formal mixed block with `δ = 0`. The parity hypothesis is needed: the
   equal-external support is `n + m` even, the mixed one `n + m + ℓ` even. Its diagonal
   coefficients: `levelSum` is unchanged and `rpCoeff k = levelSum k`, because the prefactor
   `((1 - ρ)/(1 + ρ))^{2δ}` is `1` at `δ = 0` (`rpPref_zero_succ`).
2. **Section B (`EvenRecursion`).** `casEqn (N, m)` involves levels `N - 1, N - 3, N - 5, N - 7`
   only, so even levels never see odd ones. In `casEqn (n + 1) (m ∓ 1)` the top-level coefficients
   are `a n m` and `a n (m ∓ 2)`, with pivots `eqPivotL` (left, Term 1) and `eqPivotR` (right,
   Term 2). `eqRec` fills level `0` from `a 0 (-ℓ) = 1` left to right, and every even level
   `n ≥ 2` two-sided: slots `m ≤ 0` from the left, slots `m > 0` from the right. Odd levels are
   never filled.
3. **Section C (`EvenUniqueness`).** `EqPivotsSymNe Δ ℓ K`: no `eqRes Δ ℓ n j` vanishes for even
   `2 ≤ n ≤ K` and even `j ≤ ℓ + n`, where `eqRes Δ ℓ n j = ℓ(ℓ + 1) - j(j + 1) - n(2Δ + n - 3)`
   is `casimir3d Δ ℓ - casimir3d (Δ + n) j`. Under it, for even `ℓ`,
   `CasimirFormalBlock.a_eq_eqRec`: `F.a n m = F.a 0 (-ℓ) · eqRec Δ ℓ n m` for every even
   `n ≤ K` and every `m`; hence `levelSum_eq_eqLevelSum` and, through the bridge,
   `toMixedZero_rpCoeff_eq`.
4. **Section D (`EvenPivots`).** `eqPivotsSymNe_iff`: `EqPivotsSymNe ↔ ¬ eqResonantK` (the
   explicit resonance list is the fallback hypothesis). `eqPivotsSymNe_of_large`: every `K` once
   `Δ > (ℓ(ℓ + 1) + 2)/4`. `eqPivotsSymNe_unitarity`: **at the unitarity bound `Δ = ℓ + 1`, for
   every even `ℓ ≤ 30` and every `K`**; in particular `eqPivotsSymNe_stress` for the stress
   tensor `(Δ, ℓ) = (3, 2)`. Sharpness: `eqResonantK_unitarity_32` (`ℓ = 32`, level `12`) and
   `eqResonantK_unitarity_34` (`ℓ = 34`, already at level `10`). Why odd levels are excluded:
   `eqPivotL_conserved` (the level-`1` pivot at `m = 1 - ℓ` vanishes at `Δ = ℓ + 1`: the
   conserved-current null state).

## Provenance and scope

The recursion is the equations themselves. An exact-rational mirror (packet P46-C2a work folder,
`rec.py`) checks that the table it builds satisfies every equation `casEqn N m` with odd `N`,
including the ones the recursion does not use, at `(Δ, ℓ) = (17/7, 0), (3, 2), (5, 4),
(31/10, 2), (7, 6), (41/7, 4), (33, 32)` up to level `10`, and that `levelSum 2 / levelSum 0`
equals the closed form `casB2c` there. Existence of a formal solution is not proved here; the
block hypotheses carry one, as in `Bootstrap3DCasimirPDE`. Nothing is claimed about odd levels.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. The four-term identity and the bridge -/

section EvenBridgeIdentity

set_option maxRecDepth 20000 in
/-- **The four-term identity.** At `δ = 0` the mixed Casimir equation is the sum of four shifted
equal-external equations: the extra factor `(1 + r)(1 + s)` of the mixed denominator. -/
theorem mixCasEqn_zero_eq_casEqn (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (N M : ℤ) :
    mixCasEqn Δ ℓ 0 a N M = casEqn Δ ℓ a N M + casEqn Δ ℓ a (N - 1) (M - 1) +
      casEqn Δ ℓ a (N - 1) (M + 1) + casEqn Δ ℓ a (N - 2) M := by
  unfold mixCasEqn casEqn
  unfold mixTerm casTerm mixCoef mixMu mixNu
  push_cast
  ring_nf

/-- Taylor coefficients of `((1 - ρ)/(1 + ρ))^{2δ}` at `δ = 0`: all vanish beyond the constant. -/
theorem rpPref_zero_succ (k : ℕ) : rpPref 0 (k + 1) = 0 := by
  have h : ∀ k : ℕ, rpPref 0 (k + 1) = 0 ∧ rpPref 0 (k + 2) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simp [rpPref], by simp [rpPref]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 2 = (k + 1) + 2 by ring, rpPref, ih.1]
      simp
  exact (h k).1

/-- **The bridge.** A formal equal-external Casimir block of even spin is a formal mixed block
with `δ = 0`, with the same coefficients. -/
def CasimirFormalBlock.toMixedZero {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) : MixedCasimirFormalBlock Δ ℓ 0 where
  a := F.a
  support n m h := by
    obtain ⟨h1, h2, h3, h4⟩ := F.support n m h
    have h5 : (ℓ : ℤ) % 2 = 0 := by
      have := Nat.even_iff.mp hℓ
      omega
    exact ⟨h1, h2, h3, by omega⟩
  eqn N M := by
    rw [mixCasEqn_zero_eq_casEqn, F.eqn, F.eqn, F.eqn, F.eqn]
    ring

@[simp] theorem CasimirFormalBlock.toMixedZero_a {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) : (F.toMixedZero hℓ).a = F.a := rfl

theorem CasimirFormalBlock.toMixedZero_levelSum {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) (n : ℕ) : (F.toMixedZero hℓ).levelSum n = F.levelSum n := rfl

/-- At `δ = 0` the radial coefficient of `G^{RP}` is the level sum. -/
theorem CasimirFormalBlock.toMixedZero_rpCoeff {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) (k : ℕ) : (F.toMixedZero hℓ).rpCoeff k = F.levelSum k := by
  simp only [MixedCasimirFormalBlock.rpCoeff, Finset.sum_range_succ, Nat.sub_self, rpPref_zero,
    one_mul, CasimirFormalBlock.toMixedZero_levelSum]
  rw [Finset.sum_eq_zero, zero_add]
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
  rw [hj, rpPref_zero_succ, zero_mul]

end EvenBridgeIdentity

/-! ## B. The even-level recursion -/

section EvenRecursion

/-- Left pivot: the coefficient of `a n m` in `casEqn (n + 1) (m - 1)` (Term 1 of `casEqn`). -/
def eqPivotL (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ :=
  2 * ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m - 1) - (n : ℝ) * (2 * Δ + n - 3))

/-- Right pivot: the coefficient of `a n m` in `casEqn (n + 1) (m + 1)` (Term 2 of `casEqn`). -/
def eqPivotR (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ :=
  -2 * ((ℓ : ℝ) * (ℓ + 1) - (m : ℝ) * (m + 1) - (n : ℝ) * (2 * Δ + n - 3))

theorem casTerm_pivotL (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    casTerm Δ ℓ 2 4 2 a n m = eqPivotL Δ ℓ n m * a n m := by
  simp only [casTerm, eqPivotL, casimir3d]
  ring

theorem casTerm_pivotR (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (n m : ℤ) :
    casTerm Δ ℓ (-2) 2 4 a n m = eqPivotR Δ ℓ n m * a n m := by
  simp only [casTerm, eqPivotR, casimir3d]
  ring

/-- `casEqn` is linear. -/
theorem eqCasEqn_sub_mul (Δ : ℝ) (ℓ : ℕ) (a T : ℤ → ℤ → ℝ) (c : ℝ) (N m : ℤ) :
    casEqn Δ ℓ (fun n m => a n m - c * T n m) N m =
      casEqn Δ ℓ a N m - c * casEqn Δ ℓ T N m := by
  simp only [casEqn, casTerm]
  ring

/-- **Left triangularity.** If `e` vanishes on levels `n - 2, n - 4, n - 6` and at `(n, m - 2)`,
then `casEqn (n + 1) (m - 1)` is its left pivot term. -/
theorem casEqn_topL (Δ : ℝ) (ℓ : ℕ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (h2 : ∀ m', e (n - 2) m' = 0) (h4 : ∀ m', e (n - 4) m' = 0) (h6 : ∀ m', e (n - 6) m' = 0)
    (hprev : e n (m - 2) = 0) :
    casEqn Δ ℓ e (n + 1) (m - 1) = eqPivotL Δ ℓ n m * e n m := by
  have i1 : n + 1 - 1 = n := by ring
  have i2 : m - 1 + 1 = m := by ring
  have i3 : m - 1 - 1 = m - 2 := by ring
  have i4 : n + 1 - 3 = n - 2 := by ring
  have i5 : n + 1 - 5 = n - 4 := by ring
  have i6 : n + 1 - 7 = n - 6 := by ring
  simp only [casEqn, i1, i2, i3, i4, i5, i6, casTerm_pivotL]
  simp only [casTerm, h2, h4, h6, hprev, mul_zero, add_zero]

/-- **Right triangularity.** If `e` vanishes on levels `n - 2, n - 4, n - 6` and at `(n, m + 2)`,
then `casEqn (n + 1) (m + 1)` is its right pivot term. -/
theorem casEqn_topR (Δ : ℝ) (ℓ : ℕ) (e : ℤ → ℤ → ℝ) (n m : ℤ)
    (h2 : ∀ m', e (n - 2) m' = 0) (h4 : ∀ m', e (n - 4) m' = 0) (h6 : ∀ m', e (n - 6) m' = 0)
    (hprev : e n (m + 2) = 0) :
    casEqn Δ ℓ e (n + 1) (m + 1) = eqPivotR Δ ℓ n m * e n m := by
  have i1 : n + 1 - 1 = n := by ring
  have i2 : m + 1 + 1 = m + 2 := by ring
  have i3 : m + 1 - 1 = m := by ring
  have i4 : n + 1 - 3 = n - 2 := by ring
  have i5 : n + 1 - 5 = n - 4 := by ring
  have i6 : n + 1 - 7 = n - 6 := by ring
  simp only [casEqn, i1, i2, i3, i4, i5, i6, casTerm_pivotR]
  simp only [casTerm, h2, h4, h6, hprev, mul_zero, add_zero, zero_add]

/-- Left slot `k` of level `n`: `m = 2k - (ℓ + n)`. -/
def eqSlot (ℓ : ℕ) (n : ℤ) (k : ℕ) : ℤ := 2 * (k : ℤ) - ((ℓ : ℤ) + n)

/-- Right slot `r` of level `n`: `m = ℓ + n - 2r`. -/
def eqSlotR (ℓ : ℕ) (n : ℤ) (r : ℕ) : ℤ := (ℓ : ℤ) + n - 2 * (r : ℤ)

/-- Overwrite one entry of a table. -/
def eqSet (T : ℤ → ℤ → ℝ) (n m : ℤ) (v : ℝ) : ℤ → ℤ → ℝ :=
  fun n' m' => if n' = n ∧ m' = m then v else T n' m'

/-- Left step: set `(n, m)` from `casEqn (n + 1) (m - 1)`. -/
def eqStepL (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n m : ℤ) : ℤ → ℤ → ℝ :=
  eqSet T n m (-casEqn Δ ℓ T (n + 1) (m - 1) / eqPivotL Δ ℓ n m)

/-- Right step: set `(n, m)` from `casEqn (n + 1) (m + 1)`. -/
def eqStepR (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n m : ℤ) : ℤ → ℤ → ℝ :=
  eqSet T n m (-casEqn Δ ℓ T (n + 1) (m + 1) / eqPivotR Δ ℓ n m)

/-- Left fill: slots `s, …, s + j - 1` of level `n`, in that order. -/
def eqFillL (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) (s : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => eqStepL Δ ℓ (eqFillL Δ ℓ T n s j) n (eqSlot ℓ n (s + j))

/-- Right fill: right slots `0, …, j - 1` of level `n` (`m = ℓ + n, ℓ + n - 2, …`). -/
def eqFillR (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => eqStepR Δ ℓ (eqFillR Δ ℓ T n j) n (eqSlotR ℓ n j)

/-- One even level `n ≥ 2`, two-sided: `m ≤ 0` from the left, then `m > 0` from the right. -/
def eqLevel (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℕ) : ℤ → ℤ → ℝ :=
  eqFillR Δ ℓ (eqFillL Δ ℓ T n 0 ((ℓ + n) / 2 + 1)) n ((ℓ + n) / 2)

/-- The table with levels `0, 2, …, 2p` filled (level `0` from `a 0 (-ℓ) = 1`, left only). -/
def eqTable (Δ : ℝ) (ℓ : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0 => eqFillL Δ ℓ (eqSet (fun _ _ => 0) 0 (-(ℓ : ℤ)) 1) 0 1 ℓ
  | p + 1 => eqLevel Δ ℓ (eqTable Δ ℓ p) (2 * (p + 1))

/-- **The even-level recursion.** For even `n`, the coefficient of
`ρ^{(Δ + n + m)/2} ρ̄^{(Δ + n - m)/2}` of the block normalised by `a 0 (-ℓ) = 1`. -/
def eqRec (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) : ℝ := eqTable Δ ℓ (n.toNat / 2) n m

/-- Diagonal coefficient of `ρ^{Δ + n}` of the recursion. -/
def eqLevelSum (Δ : ℝ) (ℓ : ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + n + 1), eqRec Δ ℓ n (2 * (k : ℤ) - ((ℓ : ℤ) + n))

end EvenRecursion

/-! ## C. Every even level of a formal block is the recursion -/

section EvenUniqueness

/-- `casimir3d Δ ℓ - casimir3d (Δ + n) j`: the pivots of level `n` are `± 2 eqRes Δ ℓ n |m|`. -/
def eqRes (Δ : ℝ) (ℓ : ℕ) (n j : ℕ) : ℝ :=
  (ℓ : ℝ) * (ℓ + 1) - (j : ℝ) * (j + 1) - (n : ℝ) * (2 * Δ + n - 3)

/-- No two-sided pivot of an even level `2 ≤ n ≤ K` vanishes. -/
def EqPivotsSymNe (Δ : ℝ) (ℓ : ℕ) (K : ℕ) : Prop :=
  ∀ n j : ℕ, 0 < n → n ≤ K → Even n → j ≤ ℓ + n → Even j → eqRes Δ ℓ n j ≠ 0

/-- The even-level resonances up to level `K` (the fallback hypothesis). -/
def eqResonantK (Δ : ℝ) (ℓ : ℕ) (K : ℕ) : Prop :=
  ∃ n j : ℕ, 0 < n ∧ n ≤ K ∧ Even n ∧ j ≤ ℓ + n ∧ Even j ∧ eqRes Δ ℓ n j = 0

variable {Δ : ℝ} {ℓ : ℕ}

/-- Spin-`ℓ` support of level `n` (even `ℓ`): `|m| ≤ ℓ + n`, `n + m` even. -/
def eqSupp (ℓ : ℕ) (n m : ℤ) : Prop := -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m) % 2 = 0

/-- The invariant: `T` agrees with `F.a / F.a 0 (-ℓ)` on the levels below `n` of the parity of `n`
and on the filled set `S` of level `n`, vanishes elsewhere on level `n` and above it. -/
def EqInv (F : CasimirFormalBlock Δ ℓ) (T : ℤ → ℤ → ℝ) (n : ℤ) (S : ℤ → Prop) : Prop :=
  (∀ n' m', n' < n → (n - n') % 2 = 0 → F.a n' m' = F.a 0 (-(ℓ : ℤ)) * T n' m') ∧
    (∀ m', S m' → F.a n m' = F.a 0 (-(ℓ : ℤ)) * T n m') ∧
    (∀ m', T n m' ≠ 0 → S m') ∧
    (∀ n' m', n < n' → T n' m' = 0)

theorem eqInv_congr {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S S' : ℤ → Prop}
    (hI : EqInv F T n S) (h : ∀ x, S x ↔ S' x) : EqInv F T n S' := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  exact ⟨h1, fun m hm => h2 m ((h m).mpr hm), fun m hm => (h m).mp (h3 m hm), h4⟩

/-- Setting one unfilled entry to the right value keeps the invariant. -/
theorem eqInv_set {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop} {m : ℤ}
    {v : ℝ} (hI : EqInv F T n S) (hv : F.a n m = F.a 0 (-(ℓ : ℤ)) * v) :
    EqInv F (eqSet T n m v) n (fun x => x = m ∨ S x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨fun n' m' hn' hp => ?_, fun x hx => ?_, fun x hx => ?_, fun n' m' hn' => ?_⟩
  · simp only [eqSet, show n' ≠ n by omega, false_and, ite_false]
    exact h1 n' m' hn' hp
  · by_cases hxm : x = m
    · subst hxm; simp only [eqSet, and_self, ite_true]; exact hv
    · simp only [eqSet, true_and, hxm, ite_false]
      exact h2 x (hx.resolve_left hxm)
  · by_cases hxm : x = m
    · exact Or.inl hxm
    · simp only [eqSet, true_and, hxm, ite_false] at hx
      exact Or.inr (h3 x hx)
  · simp only [eqSet, show n' ≠ n by omega, false_and, ite_false]
    exact h4 n' m' hn'

/-- The three lower levels of the same parity agree. -/
theorem eqInv_low {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop}
    (hI : EqInv F T n S) (d : ℤ) (hd : 0 < d) (hd2 : d % 2 = 0) (m' : ℤ) :
    F.a (n - d) m' - F.a 0 (-(ℓ : ℤ)) * T (n - d) m' = 0 := by
  rw [hI.1 (n - d) m' (by omega) (by omega), sub_self]

/-- Value of a left step. -/
theorem eqInv_valL {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop} {m : ℤ}
    (hI : EqInv F T n S) (hTm : T n m = 0)
    (hprev : F.a n (m - 2) = F.a 0 (-(ℓ : ℤ)) * T n (m - 2)) (hp : eqPivotL Δ ℓ n m ≠ 0) :
    F.a n m = F.a 0 (-(ℓ : ℤ)) * (-casEqn Δ ℓ T (n + 1) (m - 1) / eqPivotL Δ ℓ n m) := by
  set c := F.a 0 (-(ℓ : ℤ))
  have htop := casEqn_topL Δ ℓ (fun a b => F.a a b - c * T a b) n m
    (eqInv_low hI 2 (by norm_num) (by norm_num)) (eqInv_low hI 4 (by norm_num) (by norm_num))
    (eqInv_low hI 6 (by norm_num) (by norm_num)) (by simp only [hprev, sub_self])
  rw [eqCasEqn_sub_mul, F.eqn, hTm, mul_zero, sub_zero] at htop
  field_simp
  linarith

/-- Value of a right step. -/
theorem eqInv_valR {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop} {m : ℤ}
    (hI : EqInv F T n S) (hTm : T n m = 0)
    (hprev : F.a n (m + 2) = F.a 0 (-(ℓ : ℤ)) * T n (m + 2)) (hp : eqPivotR Δ ℓ n m ≠ 0) :
    F.a n m = F.a 0 (-(ℓ : ℤ)) * (-casEqn Δ ℓ T (n + 1) (m + 1) / eqPivotR Δ ℓ n m) := by
  set c := F.a 0 (-(ℓ : ℤ))
  have htop := casEqn_topR Δ ℓ (fun a b => F.a a b - c * T a b) n m
    (eqInv_low hI 2 (by norm_num) (by norm_num)) (eqInv_low hI 4 (by norm_num) (by norm_num))
    (eqInv_low hI 6 (by norm_num) (by norm_num)) (by simp only [hprev, sub_self])
  rw [eqCasEqn_sub_mul, F.eqn, hTm, mul_zero, sub_zero] at htop
  field_simp
  linarith

/-- An unfilled entry of level `n` is `0`. -/
theorem eqInv_zero {F : CasimirFormalBlock Δ ℓ} {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop} {m : ℤ}
    (hI : EqInv F T n S) (hm : ¬ S m) : T n m = 0 := by
  by_contra h
  exact hm (hI.2.2.1 m h)

/-- **Left fill.** -/
theorem eqInv_fillL (F : CasimirFormalBlock Δ ℓ) {T : ℤ → ℤ → ℝ} {n : ℤ} {S0 : ℤ → Prop}
    (s : ℕ) (hI : EqInv F T n S0) (hS0 : ∀ x, S0 x → x < eqSlot ℓ n s)
    (hprev0 : F.a n (eqSlot ℓ n s - 2) = F.a 0 (-(ℓ : ℤ)) * T n (eqSlot ℓ n s - 2)) :
    ∀ j : ℕ, (∀ k < j, eqPivotL Δ ℓ n (eqSlot ℓ n (s + k)) ≠ 0) →
      EqInv F (eqFillL Δ ℓ T n s j) n (fun x => S0 x ∨ ∃ k < j, x = eqSlot ℓ n (s + k)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine eqInv_congr hI fun x => ⟨Or.inl, fun h => ?_⟩
    rcases h with h | ⟨k, hk, -⟩
    · exact h
    · exact absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    intro hp
    have hIj := ih fun k hk => hp k (by omega)
    set m := eqSlot ℓ n (s + j) with hm
    have hTm : eqFillL Δ ℓ T n s j n m = 0 := by
      refine eqInv_zero hIj ?_
      rintro (h | ⟨k, hk, hkm⟩)
      · have := hS0 m h; simp only [hm, eqSlot] at this; omega
      · simp only [hm, eqSlot] at hkm; omega
    have hprev : F.a n (m - 2) = F.a 0 (-(ℓ : ℤ)) * eqFillL Δ ℓ T n s j n (m - 2) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa [eqFillL, hm] using hprev0
      · have hs : m - 2 = eqSlot ℓ n (s + (j - 1)) := by
          simp only [hm, eqSlot]; push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
        rw [hs]
        exact hIj.2.1 _ (Or.inr ⟨j - 1, by omega, rfl⟩)
    have hv := eqInv_valL hIj hTm hprev (hp j (Nat.lt_succ_self j))
    have hset := eqInv_set hIj hv
    refine eqInv_congr hset fun x => ⟨?_, ?_⟩
    · rintro (rfl | h | ⟨k, hk, rfl⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inl rfl

/-- **Right fill.** -/
theorem eqInv_fillR (F : CasimirFormalBlock Δ ℓ) {T : ℤ → ℤ → ℝ} {n : ℤ} {S0 : ℤ → Prop}
    (hI : EqInv F T n S0) (hS0 : ∀ x, S0 x → x ≤ 0) :
    ∀ j : ℕ, 2 * (j : ℤ) ≤ (ℓ : ℤ) + n → (∀ r < j, eqPivotR Δ ℓ n (eqSlotR ℓ n r) ≠ 0) →
      EqInv F (eqFillR Δ ℓ T n j) n (fun x => S0 x ∨ ∃ r < j, x = eqSlotR ℓ n r) := by
  intro j
  induction j with
  | zero =>
    intro _ _
    refine eqInv_congr hI fun x => ⟨Or.inl, fun h => ?_⟩
    rcases h with h | ⟨k, hk, -⟩
    · exact h
    · exact absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    intro hj hp
    have hIj := ih (by push_cast at hj; omega) fun r hr => hp r (by omega)
    set m := eqSlotR ℓ n j with hm
    have hTm : eqFillR Δ ℓ T n j n m = 0 := by
      refine eqInv_zero hIj ?_
      push_cast at hj
      rintro (h | ⟨r, hr, hrm⟩)
      · have := hS0 m h; simp only [hm, eqSlotR] at this; omega
      · simp only [hm, eqSlotR] at hrm; omega
    have hprev : F.a n (m + 2) = F.a 0 (-(ℓ : ℤ)) * eqFillR Δ ℓ T n j n (m + 2) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have hT : eqFillR Δ ℓ T n 0 n (m + 2) = 0 := by
          refine eqInv_zero hIj ?_
          rintro (h | ⟨r, hr, -⟩)
          · have := hS0 _ h; simp only [hm, eqSlotR] at this; omega
          · exact absurd hr (Nat.not_lt_zero _)
        rw [hT, mul_zero]
        exact F.a_eq_zero (by simp only [hm, eqSlotR]; omega)
      · have hs : m + 2 = eqSlotR ℓ n (j - 1) := by
          simp only [hm, eqSlotR]; push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
        rw [hs]
        exact hIj.2.1 _ (Or.inr ⟨j - 1, by omega, rfl⟩)
    have hv := eqInv_valR hIj hTm hprev (hp j (Nat.lt_succ_self j))
    have hset := eqInv_set hIj hv
    refine eqInv_congr hset fun x => ⟨?_, ?_⟩
    · rintro (rfl | h | ⟨k, hk, rfl⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inl rfl

/-- A completely filled level passes to the next level of the same parity. -/
theorem eqInv_next (F : CasimirFormalBlock Δ ℓ) {T : ℤ → ℤ → ℝ} {n : ℤ} {S : ℤ → Prop}
    (hn : 0 ≤ n) (hI : EqInv F T n S) (hS : ∀ x, S x ↔ eqSupp ℓ n x) :
    EqInv F T (n + 2) (fun _ => False) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨fun n' m' hn' hp => ?_, fun _ h => h.elim, fun m' h => ?_,
    fun n' m' hn' => h4 n' m' (by omega)⟩
  · rcases lt_or_ge n' n with h | h
    · exact h1 n' m' h (by omega)
    · have hnn : n' = n := by omega
      subst hnn
      by_cases hs : eqSupp ℓ n' m'
      · exact h2 m' ((hS m').mpr hs)
      · have hT : T n' m' = 0 := by
          by_contra hT
          exact hs ((hS m').mp (h3 m' hT))
        rw [hT, mul_zero]
        exact F.a_eq_zero fun ⟨_, ha, hb, hc⟩ => hs ⟨ha, hb, hc⟩
  · exact h (h4 _ _ (by omega))

/-- Level `0`: filled from `a 0 (-ℓ) = 1`, left to right; no pivot vanishes. -/
theorem eqInv_level0 (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ) :
    EqInv F (eqTable Δ ℓ 0) 0 (eqSupp ℓ 0) := by
  have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
  set T0 := eqSet (fun _ _ => 0) 0 (-(ℓ : ℤ)) 1 with hT0
  have hI0 : EqInv F T0 0 (fun x => x = -(ℓ : ℤ)) := by
    refine ⟨fun n' m' hn' _ => ?_, fun x hx => ?_, fun x hx => ?_, fun n' m' hn' => ?_⟩
    · simp only [hT0, eqSet, show n' ≠ 0 by omega, false_and, ite_false, mul_zero]
      exact F.a_eq_zero (by omega)
    · subst hx; simp [hT0, eqSet]
    · by_contra h
      exact hx (by simp [hT0, eqSet, h])
    · simp only [hT0, eqSet, show n' ≠ 0 by omega, false_and, ite_false]
  have hfill := eqInv_fillL F 1 hI0 (fun x hx => by subst hx; simp only [eqSlot]; omega)
    (by
      have : eqSlot ℓ 0 1 - 2 = -(ℓ : ℤ) := by simp only [eqSlot]; ring
      rw [this]; simp [hT0, eqSet])
    ℓ (fun k hk => by
      simp only [eqPivotL, eqSlot]
      push_cast
      have h1 : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hk
      have h0 : (0 : ℝ) ≤ k := by positivity
      nlinarith)
  refine eqInv_congr hfill fun x => ⟨?_, ?_⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · simp only [eqSupp]; omega
    · simp only [eqSupp, eqSlot]; omega
  · rintro ⟨ha, hb, hc⟩
    by_cases hx : x = -(ℓ : ℤ)
    · exact Or.inl hx
    · refine Or.inr ⟨((x + ℓ) / 2 - 1).toNat, by omega, ?_⟩
      simp only [eqSlot]; omega

/-- From `EqPivotsSymNe`: the left pivots of an even level. -/
theorem eqPivotL_ne_of {K : ℕ} (hℓ : Even ℓ) (hp : EqPivotsSymNe Δ ℓ K) {n : ℕ} (hn : 0 < n)
    (hnK : n ≤ K) (hne : Even n) {k : ℕ} (hk : k ≤ (ℓ + n) / 2) :
    eqPivotL Δ ℓ n (eqSlot ℓ n k) ≠ 0 := by
  have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hne
  have h := hp n (ℓ + n - 2 * k) hn hnK hne (by omega) (Nat.even_iff.mpr (by omega))
  have hs : eqSlot ℓ n k = -(((ℓ + n - 2 * k : ℕ) : ℤ)) := by
    simp only [eqSlot]; push_cast [Nat.cast_sub (by omega : 2 * k ≤ ℓ + n)]; ring
  rw [hs]
  intro h0
  apply h
  simp only [eqPivotL, eqRes] at h0 ⊢
  push_cast at h0 ⊢
  linear_combination h0 / 2

/-- From `EqPivotsSymNe`: the right pivots of an even level. -/
theorem eqPivotR_ne_of {K : ℕ} (hℓ : Even ℓ) (hp : EqPivotsSymNe Δ ℓ K) {n : ℕ} (hn : 0 < n)
    (hnK : n ≤ K) (hne : Even n) {r : ℕ} (hr : r < (ℓ + n) / 2) :
    eqPivotR Δ ℓ n (eqSlotR ℓ n r) ≠ 0 := by
  have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hne
  have h := hp n (ℓ + n - 2 * r) hn hnK hne (by omega) (Nat.even_iff.mpr (by omega))
  have hs : eqSlotR ℓ n r = (((ℓ + n - 2 * r : ℕ) : ℤ)) := by
    simp only [eqSlotR]; push_cast [Nat.cast_sub (by omega : 2 * r ≤ ℓ + n)]; ring
  rw [hs]
  intro h0
  apply h
  simp only [eqPivotR, eqRes] at h0 ⊢
  push_cast at h0 ⊢
  linear_combination -h0 / 2

/-- One even level `n ≥ 2`, two-sided. -/
theorem eqInv_level (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ) {K : ℕ}
    (hp : EqPivotsSymNe Δ ℓ K) {T : ℤ → ℤ → ℝ} {n : ℕ} (hn : 0 < n) (hnK : n ≤ K)
    (hne : Even n) (hI : EqInv F T n (fun _ => False)) :
    EqInv F (eqLevel Δ ℓ T n) n (eqSupp ℓ n) := by
  have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hne
  have hL := eqInv_fillL F 0 hI (fun _ h => h.elim)
    (by
      have hT : T n (eqSlot ℓ n 0 - 2) = 0 := eqInv_zero hI id
      rw [hT, mul_zero]
      exact F.a_eq_zero (by simp only [eqSlot]; omega))
    ((ℓ + n) / 2 + 1)
    (fun k hk => by simpa using eqPivotL_ne_of hℓ hp hn hnK hne (k := k) (by omega))
  have hR := eqInv_fillR F hL
    (by
      rintro x (h | ⟨k, hk, rfl⟩)
      · exact h.elim
      · simp only [eqSlot]; omega)
    ((ℓ + n) / 2) (by omega) (fun r hr => eqPivotR_ne_of hℓ hp hn hnK hne hr)
  refine eqInv_congr hR fun x => ⟨?_, ?_⟩
  · rintro ((h | ⟨k, hk, rfl⟩) | ⟨r, hr, rfl⟩)
    · exact h.elim
    · simp only [eqSupp, eqSlot]; omega
    · simp only [eqSupp, eqSlotR]; omega
  · rintro ⟨ha, hb, hc⟩
    by_cases hx : x ≤ 0
    · exact Or.inl (Or.inr ⟨((x + ℓ + n) / 2).toNat, by omega, by simp only [eqSlot]; omega⟩)
    · exact Or.inr ⟨((ℓ + n - x) / 2).toNat, by omega, by simp only [eqSlotR]; omega⟩

/-- The table invariant at every even level `≤ K`. -/
theorem eqInv_table (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ) {K : ℕ}
    (hp : EqPivotsSymNe Δ ℓ K) :
    ∀ p : ℕ, 2 * p ≤ K → EqInv F (eqTable Δ ℓ p) ((2 * p : ℕ) : ℤ) (eqSupp ℓ (2 * p : ℕ)) := by
  intro p
  induction p with
  | zero => intro _; simpa using eqInv_level0 F hℓ
  | succ p ih =>
    intro hpK
    have h1 := eqInv_next F (by positivity) (ih (by omega)) (fun _ => Iff.rfl)
    have h2 : EqInv F (eqTable Δ ℓ p) ((2 * (p + 1) : ℕ) : ℤ) (fun _ => False) := by
      have : ((2 * p : ℕ) : ℤ) + 2 = ((2 * (p + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [← this]; exact h1
    exact eqInv_level F hℓ hp (by omega) hpK ⟨p + 1, by ring⟩ h2

/-- **Every even level of a formal block is the recursion.** For even `ℓ`, off the even-level
resonances up to `K`, every coefficient of every even level `n ≤ K` of a formal equal-external
Casimir block is its leading coefficient times `eqRec`. -/
theorem CasimirFormalBlock.a_eq_eqRec (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ) {K : ℕ}
    (hp : EqPivotsSymNe Δ ℓ K) {n : ℕ} (hn : n ≤ K) (hne : Even n) (m : ℤ) :
    F.a n m = F.a 0 (-(ℓ : ℤ)) * eqRec Δ ℓ n m := by
  obtain ⟨p, rfl⟩ := hne
  have hI := eqInv_table F hℓ hp p (by omega)
  have hp2 : ((p + p : ℕ) : ℤ).toNat / 2 = p := by rw [Int.toNat_natCast]; omega
  have hpp : ((2 * p : ℕ) : ℤ) = ((p + p : ℕ) : ℤ) := by push_cast; ring
  rw [hpp] at hI
  simp only [eqRec, hp2]
  by_cases hs : eqSupp ℓ (p + p : ℕ) m
  · exact hI.2.1 m hs
  · have hT : eqTable Δ ℓ p ((p + p : ℕ) : ℤ) m = 0 := eqInv_zero hI hs
    rw [hT, mul_zero]
    exact F.a_eq_zero fun ⟨_, ha, hb, hc⟩ => hs ⟨ha, hb, hc⟩

/-- The even level sums are the recursion's. -/
theorem CasimirFormalBlock.levelSum_eq_eqLevelSum (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ)
    {K : ℕ} (hp : EqPivotsSymNe Δ ℓ K) {n : ℕ} (hn : n ≤ K) (hne : Even n) :
    F.levelSum n = F.a 0 (-(ℓ : ℤ)) * eqLevelSum Δ ℓ n := by
  simp only [CasimirFormalBlock.levelSum, eqLevelSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => F.a_eq_eqRec hℓ hp hn hne _

/-- **Through the bridge.** The even-order radial coefficients of the `ℤ₂`-even mixed block are
the recursion's. -/
theorem CasimirFormalBlock.toMixedZero_rpCoeff_eq (F : CasimirFormalBlock Δ ℓ) (hℓ : Even ℓ)
    {K : ℕ} (hp : EqPivotsSymNe Δ ℓ K) {k : ℕ} (hk : k ≤ K) (hke : Even k) :
    (F.toMixedZero hℓ).rpCoeff k = (F.toMixedZero hℓ).a 0 (-(ℓ : ℤ)) * eqLevelSum Δ ℓ k := by
  rw [F.toMixedZero_rpCoeff, F.levelSum_eq_eqLevelSum hℓ hp hk hke, F.toMixedZero_a]

end EvenUniqueness

/-! ## D. Where the even-level pivots vanish -/

section EvenPivots

/-- The resonance list is the fallback: `EqPivotsSymNe` is exactly its absence. -/
theorem eqPivotsSymNe_iff (Δ : ℝ) (ℓ K : ℕ) : EqPivotsSymNe Δ ℓ K ↔ ¬ eqResonantK Δ ℓ K := by
  constructor
  · rintro h ⟨n, j, h1, h2, h3, h4, h5, h6⟩
    exact h n j h1 h2 h3 h4 h5 h6
  · intro h n j h1 h2 h3 h4 h5 h6
    exact h ⟨n, j, h1, h2, h3, h4, h5, h6⟩

/-- **No resonance at large `Δ`.** -/
theorem eqPivotsSymNe_of_large {Δ : ℝ} {ℓ : ℕ}
    (hΔ : ((ℓ : ℝ) * (ℓ + 1) + 2) / 4 < Δ) (K : ℕ) : EqPivotsSymNe Δ ℓ K := by
  intro n j hn _ hne _ _
  have hn2 : 2 ≤ n := by obtain ⟨p, rfl⟩ := hne; omega
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hj : (0 : ℝ) ≤ (j : ℝ) * (j + 1) := by positivity
  have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) * (ℓ + 1) := by positivity
  have hX := mul_nonneg (sub_nonneg.mpr hn2') (by nlinarith : (0 : ℝ) ≤ 2 * Δ + n - 1)
  simp only [eqRes]
  nlinarith

/-- The decision core: no `(a, p, b)` with `a, p, b < 16`, `p ≥ 1` solves the unitarity-bound
resonance equation (with `ℓ = 2a`, `n = 2p`, `j = 2b`). -/
theorem unitarity_res_core :
    ∀ a < 16, ∀ p < 16, ∀ b < 16, 0 < p →
      (b + b) * (b + b + 1) + (p + p) * (2 * (a + a) + (p + p)) ≠
        (a + a) * (a + a + 1) + (p + p) := by
  decide +kernel

/-- **At the unitarity bound `Δ = ℓ + 1`, no even level resonates, for every even `ℓ ≤ 30` and
every `K`.** (The odd levels do: `eqPivotL_conserved`.) -/
theorem eqPivotsSymNe_unitarity {ℓ : ℕ} (hℓ : Even ℓ) (h30 : ℓ ≤ 30) (K : ℕ) :
    EqPivotsSymNe ((ℓ : ℝ) + 1) ℓ K := by
  intro n j hn _ hne _ hje h
  simp only [eqRes] at h
  have hN : j * (j + 1) + n * (2 * ℓ + n) = ℓ * (ℓ + 1) + n := by
    have : ((j * (j + 1) + n * (2 * ℓ + n) : ℕ) : ℝ) = ((ℓ * (ℓ + 1) + n : ℕ) : ℝ) := by
      push_cast
      linear_combination (-1 : ℝ) * h
    exact_mod_cast this
  obtain ⟨a, rfl⟩ := hℓ
  obtain ⟨p, rfl⟩ := hne
  obtain ⟨b, rfl⟩ := hje
  have ha : a < 16 := by omega
  have hp0 : 0 < p := by omega
  have hp : p < 16 := by nlinarith
  have hb : b < 16 := by nlinarith
  exact unitarity_res_core a ha p hp b hb hp0 hN

/-- **The stress tensor** `(Δ, ℓ) = (3, 2)`: the even-level recursion holds at every order. -/
theorem eqPivotsSymNe_stress (K : ℕ) : EqPivotsSymNe 3 2 K := by
  have h := eqPivotsSymNe_unitarity (ℓ := 2) ⟨1, rfl⟩ (by norm_num) K
  norm_num at h
  exact h

/-- Sharpness of the bound `ℓ ≤ 30`: at `ℓ = 32`, `Δ = 33` level `12` resonates (`j = 12`). -/
theorem eqResonantK_unitarity_32 : eqResonantK 33 32 12 :=
  ⟨12, 12, by norm_num, le_rfl, ⟨6, rfl⟩, by norm_num, ⟨6, rfl⟩, by norm_num [eqRes]⟩

/-- At `ℓ = 34`, `Δ = 35` level `10` already resonates (`j = 20`). -/
theorem eqResonantK_unitarity_34 : eqResonantK 35 34 10 :=
  ⟨10, 20, by norm_num, le_rfl, ⟨5, rfl⟩, by norm_num, ⟨10, rfl⟩, by norm_num [eqRes]⟩

/-- Why odd levels are left out: at the unitarity bound the level-`1` left pivot at
`m = 1 - ℓ` vanishes (the conserved-current null state), for every `ℓ`. -/
theorem eqPivotL_conserved (ℓ : ℕ) : eqPivotL ((ℓ : ℝ) + 1) ℓ 1 (1 - (ℓ : ℤ)) = 0 := by
  simp only [eqPivotL]
  push_cast
  ring

end EvenPivots

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
