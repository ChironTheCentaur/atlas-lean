/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedBlocksHighLambda
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedEvenBridge

/-!
# Arbitrary-`Λ` Mixed-Correlator 3D Ising Bootstrap Core (`P46-C2b-1`)

This module lifts the 3D `σ`/`ε` mixed-correlator crossing framework from fixed `Λ = 3, 5` to
arbitrary odd derivative order `L` (in particular `L = 15`, `5 × 36 = 180` components), wired
directly to the arbitrary-order Casimir block recursions of `Bootstrap3DMixedBlocksHighLambda`
(`#110`) and `Bootstrap3DMixedEvenBridge` (`#178`).

## Main contents
1. **Arbitrary-order radial jet (`radialLogDerivRec`, `radialPowDerivRec`):**
   Proves `iteratedDeriv k (radialPow p) 0 = radialPowDerivRec k p * radialPow p 0` for all
   `k : ℕ`, lifting `iteratedDeriv_radialPow_zero` beyond `k < 8`.
2. **Arbitrary-order 2D Casimir transverse recurrence (`casimirTransverseTaylor`):**
   Exact linear recursion for the Taylor coefficients `c n m = ∂_x^m ∂_y^{2n} g(0,0) / (m! (2n)!)`
   in all three channels (`eq`, `pm`, `rp`), matching `p46c1_phase_a.py` (`fill_transverse_casimir`)
   and proved identical to `pmTransverse02`/`pmTransverse12` and `rpTransverse02`/`rpTransverse12`
   of `Bootstrap3DMixedCorrelator` and `casimir3d_G2`/`casimir3d_G4` of `Bootstrap3DHighOrder`.
3. **Arbitrary-`Λ` 5-channel crossing vectors (`MixedVecL`, `mixedIdentityVecL`, `oddTermVecL`,
   `evenTermVecL`):**
   Uses the canonical `(n, m)` derivative basis `derivKeysOdd L` / `derivKeysEven L` matching the
   SDPB `z.txt` layout at every odd `L` (`3, 6, 10, ..., 36` components per channel at
   `L = 3, 5, 7, ..., 15`), and proves exact consistency with `Bootstrap3DMixedCorrelator`.
4. **Arbitrary-`Λ` exclusion principle & high-order radial truncation reduction:**
   `MixedEvenBlockDataL` (backed by `CasimirFormalBlock` and `eqLevelSum`) and
   `MixedOddBlockDataL` (backed by `MixedCasimirFormalBlock` and `mixRpCoeff`), finite-truncation
   positivity reductions `pair_nonneg_of_trunc` for any order `K`, `MixedCorrelator3DSolutionL`,
   and the rectangle-exclusion predicate `isingMixedL` ready for `#169` (`isingIslandSysPDE`).
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Arbitrary-Order Diagonal Radial Jet `∂_x^k (ρ(1/2 + x)^p)|_{x=0}` -/

section ArbitraryOrderRadialJet

/-- Exact linear recurrence for `L^{(k)}(0)` where `L(x) = d/dx log ρ(1/2 + x)`. -/
def radialLogDerivRec : ℕ → ℝ
  | 0 => 2 * Real.sqrt 2
  | 1 => -(2 * Real.sqrt 2)
  | n + 2 =>
      -radialLogDerivRec (n + 1) +
        (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ)) * radialLogDerivRec n

/-- For every `k : ℕ`, `iteratedDeriv k radialLogFactor 0 = radialLogDerivRec k`. -/
theorem iteratedDeriv_radialLogFactor_eq_rec (k : ℕ) :
    iteratedDeriv k radialLogFactor 0 = radialLogDerivRec k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simpa [radialLogDerivRec] using iteratedDeriv_radialLogFactor_zero_eq.1
    | 1 =>
      simpa [radialLogDerivRec] using iteratedDeriv_radialLogFactor_zero_eq.2.1
    | n + 2 =>
      rw [iteratedDeriv_radialLogFactor_rec n, ih (n + 1) (by omega), ih n (by omega),
        radialLogDerivRec]

/-- Exact Leibniz recurrence for the normalized radial derivatives
`r_p^{(k)}(0) / r_p(0)` for every order `k : ℕ`. -/
def radialPowDerivRec : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, p =>
      p * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * radialLogDerivRec j * radialPowDerivRec (n - j) p

/-- **Arbitrary-order exact radial derivatives:** for every `p : ℝ` and every `k : ℕ`,
`∂_x^k (ρ(1/2 + x)^p)|_{x=0} = radialPowDerivRec k p · ρ(1/2)^p`. -/
theorem iteratedDeriv_radialPow_eq_rec (p : ℝ) (k : ℕ) :
    iteratedDeriv k (radialPow p) 0 = radialPowDerivRec k p * radialPow p 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp [radialPowDerivRec]
    | n + 1 =>
      rw [iteratedDeriv_radialPow_succ p n, radialPowDerivRec]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j radialLogFactor 0 *
            iteratedDeriv (n - j) (radialPow p) 0 =
          ((n.choose j : ℝ) * radialLogDerivRec j * radialPowDerivRec (n - j) p) *
            radialPow p 0 := by
        intro j hj
        have hlt : n - j < n + 1 := by
          simp only [Finset.mem_range] at hj
          omega
        rw [iteratedDeriv_radialLogFactor_eq_rec j, ih (n - j) hlt]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      ring

/-- Exact Taylor coefficient `[x^k] (ρ(1/2 + x) / ρ(1/2))^p = r_p^{(k)}(0) / (k! r_p(0))`. -/
def radialPowTaylorRec (k : ℕ) (p : ℝ) : ℝ :=
  radialPowDerivRec k p / (k.factorial : ℝ)

/-- Consistency with `Bootstrap3DHighOrder.radialPowDerivCoeff` for `k < 8`. -/
theorem radialPowDerivRec_eq_coeff (k : Fin 8) (p : ℝ) :
    radialPowDerivRec k p = radialPowDerivCoeff k p := by
  have h1 := iteratedDeriv_radialPow_eq_rec p k
  have h2 := iteratedDeriv_radialPow_zero p k
  have hpos : radialPow p 0 ≠ 0 := (radialPow_zero_pos p).ne'
  exact mul_right_cancel₀ hpos (h1.symm.trans h2)

end ArbitraryOrderRadialJet

/-! ## B. Arbitrary-Order 2D Casimir Transverse Recurrence & 2D Taylor Algebra -/

section ArbitraryOrderTransverseCasimir

/-- Falling factorial `a (a - 1) ⋯ (a - k + 1)` in `ℝ`. -/
def descPochReal (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => descPochReal a k * (a - (k : ℝ))

/-- Exact 2D Taylor coefficient `[x^m y^{2n}] ((1 - 2x)^2 - 4y^2)^a` of `(4v)^a`. -/
def vPowTaylor (a : ℝ) (n m : ℕ) : ℝ :=
  (-4 : ℝ) ^ n * (descPochReal a n / (n.factorial : ℝ)) *
    ((-2 : ℝ) ^ m * (descPochReal (2 * a - 2 * (n : ℝ)) m / (m.factorial : ℝ)))

/-- 1D Cauchy product of Taylor coefficient sequences. -/
def mul1DTaylor (f g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), f j * g (m - j)

/-- 2D Cauchy product of `y`-even Taylor coefficient tables `c n m = [x^m y^{2n}]`. -/
def mul2DTaylor (A B : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (m + 1),
    A n1 m1 * B (n - n1) (m - m1)

theorem mul1DTaylor_add_right (f g₁ g₂ : ℕ → ℝ) (m : ℕ) :
    mul1DTaylor f (fun k => g₁ k + g₂ k) m = mul1DTaylor f g₁ m + mul1DTaylor f g₂ m := by
  simp only [mul1DTaylor, mul_add, Finset.sum_add_distrib]

theorem mul1DTaylor_smul_right (f g : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    mul1DTaylor f (fun k => c * g k) m = c * mul1DTaylor f g m := by
  simp only [mul1DTaylor, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul2DTaylor_add_right (A B₁ B₂ : ℕ → ℕ → ℝ) (n m : ℕ) :
    mul2DTaylor A (fun i j => B₁ i j + B₂ i j) n m =
      mul2DTaylor A B₁ n m + mul2DTaylor A B₂ n m := by
  simp only [mul2DTaylor, mul_add, Finset.sum_add_distrib]

theorem mul2DTaylor_smul_right (A B : ℕ → ℕ → ℝ) (c : ℝ) (n m : ℕ) :
    mul2DTaylor A (fun i j => c * B i j) n m = c * mul2DTaylor A B n m := by
  simp only [mul2DTaylor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Safe shifted lookup `if d ≤ m then f (m - d + k) else 0`. -/
def shiftLookup (f : ℕ → ℝ) (m d k : ℕ) : ℝ :=
  if d ≤ m then f (m - d + k) else 0

theorem shiftLookup_add (f g : ℕ → ℝ) (m d k : ℕ) :
    shiftLookup (fun i => f i + g i) m d k = shiftLookup f m d k + shiftLookup g m d k := by
  unfold shiftLookup; split_ifs <;> ring

theorem shiftLookup_smul (f : ℕ → ℝ) (c : ℝ) (m d k : ℕ) :
    shiftLookup (fun i => c * f i) m d k = c * shiftLookup f m d k := by
  unfold shiftLookup; split_ifs <;> ring

/-- Weighted shifted lookup `(m - d + 1) * (m - d + 2) * f (m - d + 2)` when `d ≤ m`. -/
def shiftLookupD2 (f : ℕ → ℝ) (m d : ℕ) : ℝ :=
  if d ≤ m then (((m - d + 2 : ℕ) * (m - d + 1) : ℕ) : ℝ) * f (m - d + 2) else 0

/-- Weighted shifted lookup `(m - d + 1) * f (m - d + 1)` when `d ≤ m`. -/
def shiftLookupD1 (f : ℕ → ℝ) (m d : ℕ) : ℝ :=
  if d ≤ m then ((m - d + 1 : ℕ) : ℝ) * f (m - d + 1) else 0

theorem shiftLookupD2_add (f g : ℕ → ℝ) (m d : ℕ) :
    shiftLookupD2 (fun i => f i + g i) m d = shiftLookupD2 f m d + shiftLookupD2 g m d := by
  unfold shiftLookupD2; split_ifs <;> ring

theorem shiftLookupD2_smul (f : ℕ → ℝ) (c : ℝ) (m d : ℕ) :
    shiftLookupD2 (fun i => c * f i) m d = c * shiftLookupD2 f m d := by
  unfold shiftLookupD2; split_ifs <;> ring

theorem shiftLookupD1_add (f g : ℕ → ℝ) (m d : ℕ) :
    shiftLookupD1 (fun i => f i + g i) m d = shiftLookupD1 f m d + shiftLookupD1 g m d := by
  unfold shiftLookupD1; split_ifs <;> ring

theorem shiftLookupD1_smul (f : ℕ → ℝ) (c : ℝ) (m d : ℕ) :
    shiftLookupD1 (fun i => c * f i) m d = c * shiftLookupD1 f m d := by
  unfold shiftLookupD1; split_ifs <;> ring

/-- Previous-row forcing term for row `nTarget = q1 + 1` of the 2D `SO(4, 1)` Casimir PDE
transverse recurrence, given row `q1` (`row1`) and row `q1 - 1` (`row2`, taken as `0` when
`q1 = 0`). Matches `fill_transverse_casimir` in `p46c1_phase_a.py` identically. -/
def casimirRowRHS (C2 S P : ℝ) (q1 : ℕ) (row1 row2 : ℕ → ℝ) (m : ℕ) : ℝ :=
  let sp1 : ℝ := S + 1
  let yy1 : ℝ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℝ)
  let twoq1 : ℝ := ((2 * q1 : ℕ) : ℝ)
  let twoq2 : ℝ := ((2 * (q1 - 1) : ℕ) : ℝ)
  -- A0 = [1/8, 1/4, -1/2, -1] applied to 2 * d_x^2 row1
  (1 / 4 : ℝ) * shiftLookupD2 row1 m 0 + (1 / 2 : ℝ) * shiftLookupD2 row1 m 1 -
    shiftLookupD2 row1 m 2 - 2 * shiftLookupD2 row1 m 3 +
  -- A1 = [-1/2, -3] applied to 2 * d_x^2 row2
  (-shiftLookupD2 row2 m 0 - 6 * shiftLookupD2 row2 m 1) +
  -- A1 applied to 2 * yy1 * row1
  yy1 * (-shiftLookup row1 m 0 0 - 6 * shiftLookup row1 m 1 0) +
  -- B0 = [1/4, -1, -3] applied to 4 * (2 q1) * d_x row1
  twoq1 * (shiftLookupD1 row1 m 0 - 4 * shiftLookupD1 row1 m 1 -
    12 * shiftLookupD1 row1 m 2) +
  -- U1 = [1/2, 1] applied to -8 * (S + 1) * (2 q1) * row1
  (-8 * sp1 * twoq1) * ((1 / 2 : ℝ) * shiftLookup row1 m 0 0 + shiftLookup row1 m 1 0) +
  -- OMU = [1/2, -1] applied to -2 * (2 q1) * row1
  (-2 * twoq1) * ((1 / 2 : ℝ) * shiftLookup row1 m 0 0 - shiftLookup row1 m 1 0) +
  -- -4 * (m + 1) * (2 * (q1 - 1)) * row2 (m + 1)
  (-4 * twoq2 * ((m + 1 : ℕ) : ℝ)) * row2 (m + 1) +
  -- U2 = [1/4, 1, 1] applied to (-4 (S + 1) - 2) * d_x row1
  (-4 * sp1 - 2) * ((1 / 4 : ℝ) * shiftLookupD1 row1 m 0 + shiftLookupD1 row1 m 1 +
    shiftLookupD1 row1 m 2) +
  -- (-4 (S + 1) + 2) * (m + 1) * row2 (m + 1)
  (-4 * sp1 + 2) * ((m + 1 : ℕ) : ℝ) * row2 (m + 1) +
  -- CP = [2 P + C2, 4 P] applied to -2 * row1
  (-2) * ((2 * P + C2) * shiftLookup row1 m 0 0 + (4 * P) * shiftLookup row1 m 1 0)

theorem casimirRowRHS_add (C2 S P : ℝ) (q1 : ℕ) (r1 r1' r2 r2' : ℕ → ℝ) (m : ℕ) :
    casimirRowRHS C2 S P q1 (fun i => r1 i + r1' i) (fun i => r2 i + r2' i) m =
      casimirRowRHS C2 S P q1 r1 r2 m + casimirRowRHS C2 S P q1 r1' r2' m := by
  simp only [casimirRowRHS, shiftLookup_add, shiftLookupD1_add, shiftLookupD2_add]
  ring

theorem casimirRowRHS_smul (C2 S P : ℝ) (q1 : ℕ) (c : ℝ) (r1 r2 : ℕ → ℝ) (m : ℕ) :
    casimirRowRHS C2 S P q1 (fun i => c * r1 i) (fun i => c * r2 i) m =
      c * casimirRowRHS C2 S P q1 r1 r2 m := by
  simp only [casimirRowRHS, shiftLookup_smul, shiftLookupD1_smul, shiftLookupD2_smul]
  ring

/-- Solves `(1 + 2x - 4x^2 - 8x^3) c(x) = f(x)` for Taylor coefficients `c m`:
`c m = f m - 2 c (m - 1) + 4 c (m - 2) + 8 c (m - 3)`. -/
def casimirSolveRow (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | 1 => f 1 - 2 * casimirSolveRow f 0
  | 2 => f 2 - 2 * casimirSolveRow f 1 + 4 * casimirSolveRow f 0
  | k + 3 =>
      f (k + 3) - 2 * casimirSolveRow f (k + 2) + 4 * casimirSolveRow f (k + 1) +
        8 * casimirSolveRow f k

theorem casimirSolveRow_add (f g : ℕ → ℝ) (m : ℕ) :
    casimirSolveRow (fun i => f i + g i) m = casimirSolveRow f m + casimirSolveRow g m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [casimirSolveRow]
    | 1 => simp only [casimirSolveRow]; ring
    | 2 => simp only [casimirSolveRow]; ring
    | k + 3 =>
      simp only [casimirSolveRow, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      ring

theorem casimirSolveRow_smul (f : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    casimirSolveRow (fun i => c * f i) m = c * casimirSolveRow f m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [casimirSolveRow]
    | 1 => simp only [casimirSolveRow]; ring
    | 2 => simp only [casimirSolveRow]; ring
    | k + 3 =>
      simp only [casimirSolveRow, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Consecutive row pair `(row n, row (n - 1))` of the 2D Casimir transverse Taylor table. -/
def casimirTransversePair (C2 S P : ℝ) (diag : ℕ → ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (diag, fun _ => 0)
  | q1 + 1 =>
      let prev := casimirTransversePair C2 S P diag q1
      let piv : ℝ := (((q1 + 1 : ℕ) : ℝ)) ^ 2
      let nextRow := casimirSolveRow (fun m => -casimirRowRHS C2 S P q1 prev.1 prev.2 m / piv)
      (nextRow, prev.1)

/-- Arbitrary-order 2D Casimir PDE transverse Taylor table `c n m = [x^m y^{2n}] g(x, y)`
reconstructed from diagonal Taylor coefficients `diag m = [x^m] g(x, 0)`. -/
def casimirTransverseTaylor (C2 S P : ℝ) (diag : ℕ → ℝ) (n m : ℕ) : ℝ :=
  (casimirTransversePair C2 S P diag n).1 m

@[simp]
theorem casimirTransverseTaylor_zero (C2 S P : ℝ) (diag : ℕ → ℝ) (m : ℕ) :
    casimirTransverseTaylor C2 S P diag 0 m = diag m := rfl

theorem casimirTransversePair_add (C2 S P : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    (∀ m, (casimirTransversePair C2 S P (fun i => f i + g i) n).1 m =
      (casimirTransversePair C2 S P f n).1 m + (casimirTransversePair C2 S P g n).1 m) ∧
    (∀ m, (casimirTransversePair C2 S P (fun i => f i + g i) n).2 m =
      (casimirTransversePair C2 S P f n).2 m + (casimirTransversePair C2 S P g n).2 m) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => by simp [casimirTransversePair]⟩
  | succ q1 ih =>
    refine ⟨fun m => ?_, ih.1⟩
    simp only [casimirTransversePair]
    have h1 : (casimirTransversePair C2 S P (fun i => f i + g i) q1).1 =
        fun i => (casimirTransversePair C2 S P f q1).1 i +
          (casimirTransversePair C2 S P g q1).1 i := funext ih.1
    have h2 : (casimirTransversePair C2 S P (fun i => f i + g i) q1).2 =
        fun i => (casimirTransversePair C2 S P f q1).2 i +
          (casimirTransversePair C2 S P g q1).2 i := funext ih.2
    rw [h1, h2]
    have hrhs : (fun k => -casimirRowRHS C2 S P q1
        (fun i => (casimirTransversePair C2 S P f q1).1 i +
          (casimirTransversePair C2 S P g q1).1 i)
        (fun i => (casimirTransversePair C2 S P f q1).2 i +
          (casimirTransversePair C2 S P g q1).2 i) k / (((q1 + 1 : ℕ) : ℝ) ^ 2)) =
        fun k => (-casimirRowRHS C2 S P q1 (casimirTransversePair C2 S P f q1).1
            (casimirTransversePair C2 S P f q1).2 k / (((q1 + 1 : ℕ) : ℝ) ^ 2)) +
          (-casimirRowRHS C2 S P q1 (casimirTransversePair C2 S P g q1).1
            (casimirTransversePair C2 S P g q1).2 k / (((q1 + 1 : ℕ) : ℝ) ^ 2)) := by
      ext k; rw [casimirRowRHS_add]; ring
    rw [hrhs, casimirSolveRow_add]

theorem casimirTransversePair_smul (C2 S P : ℝ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∀ m, (casimirTransversePair C2 S P (fun i => c * f i) n).1 m =
      c * (casimirTransversePair C2 S P f n).1 m) ∧
    (∀ m, (casimirTransversePair C2 S P (fun i => c * f i) n).2 m =
      c * (casimirTransversePair C2 S P f n).2 m) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => by simp [casimirTransversePair]⟩
  | succ q1 ih =>
    refine ⟨fun m => ?_, ih.1⟩
    simp only [casimirTransversePair]
    have h1 : (casimirTransversePair C2 S P (fun i => c * f i) q1).1 =
        fun i => c * (casimirTransversePair C2 S P f q1).1 i := funext ih.1
    have h2 : (casimirTransversePair C2 S P (fun i => c * f i) q1).2 =
        fun i => c * (casimirTransversePair C2 S P f q1).2 i := funext ih.2
    rw [h1, h2]
    have hrhs : (fun k => -casimirRowRHS C2 S P q1
        (fun i => c * (casimirTransversePair C2 S P f q1).1 i)
        (fun i => c * (casimirTransversePair C2 S P f q1).2 i) k / (((q1 + 1 : ℕ) : ℝ) ^ 2)) =
        fun k => c * (-casimirRowRHS C2 S P q1 (casimirTransversePair C2 S P f q1).1
            (casimirTransversePair C2 S P f q1).2 k / (((q1 + 1 : ℕ) : ℝ) ^ 2)) := by
      ext k; rw [casimirRowRHS_smul]; ring
    rw [hrhs, casimirSolveRow_smul]

/-- **Linearity of the arbitrary-order 2D Casimir transverse operator.** -/
theorem casimirTransverseTaylor_add (C2 S P : ℝ) (f g : ℕ → ℝ) (n m : ℕ) :
    casimirTransverseTaylor C2 S P (fun i => f i + g i) n m =
      casimirTransverseTaylor C2 S P f n m + casimirTransverseTaylor C2 S P g n m :=
  (casimirTransversePair_add C2 S P f g n).1 m

theorem casimirTransverseTaylor_smul (C2 S P : ℝ) (c : ℝ) (f : ℕ → ℝ) (n m : ℕ) :
    casimirTransverseTaylor C2 S P (fun i => c * f i) n m =
      c * casimirTransverseTaylor C2 S P f n m :=
  (casimirTransversePair_smul C2 S P c f n).1 m

/-- Equal-external (`δ = 0`) 2D block Taylor table from diagonal Taylor series. -/
def eqBlockTaylor (C2 : ℝ) (diag : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  casimirTransverseTaylor C2 0 0 diag

/-- Unequal-external `g^{pm}` (`⟨σεσε⟩`) 2D block Taylor table from diagonal Taylor series. -/
def pmBlockTaylor (C2 δ : ℝ) (diag : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  casimirTransverseTaylor C2 0 (-(δ ^ 2) / 4) diag

/-- Unequal-external reflection-positive `G^{RP}` 2D block Taylor table from diagonal Taylor series
of `G^{RP}(x, 0)`, obtained by stripping `(1 - 2x)^δ`, solving the `g^{dd}` Casimir PDE
(`S = δ, P = δ²/4`), and multiplying back by `(4v)^{δ/2}`. -/
def rpBlockTaylor (C2 δ : ℝ) (diag : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  mul2DTaylor (vPowTaylor (δ / 2))
    (casimirTransverseTaylor C2 δ (δ ^ 2 / 4) (mul1DTaylor (vPowTaylor (-(δ / 2)) 0) diag))

theorem eqBlockTaylor_eq_pmBlockTaylor_zero (C2 : ℝ) (diag : ℕ → ℝ) :
    eqBlockTaylor C2 diag = pmBlockTaylor C2 0 diag := by
  ext n m
  simp [eqBlockTaylor, pmBlockTaylor]

/-- Normalized crossing derivative `∂_x^m ∂_y^{2n} ((4v)^a G(x, y))|_{(0,0)}`. -/
def crossingDeriv (a : ℝ) (G : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  (m.factorial : ℝ) * ((2 * n).factorial : ℝ) * mul2DTaylor (vPowTaylor a) G n m

theorem crossingDeriv_add (a : ℝ) (G₁ G₂ : ℕ → ℕ → ℝ) (n m : ℕ) :
    crossingDeriv a (fun i j => G₁ i j + G₂ i j) n m =
      crossingDeriv a G₁ n m + crossingDeriv a G₂ n m := by
  simp only [crossingDeriv, mul2DTaylor_add_right]; ring

theorem crossingDeriv_smul (a c : ℝ) (G : ℕ → ℕ → ℝ) (n m : ℕ) :
    crossingDeriv a (fun i j => c * G i j) n m = c * crossingDeriv a G n m := by
  simp only [crossingDeriv, mul2DTaylor_smul_right]; ring

/-- Diagonal Taylor sequence of a `Fin 8` derivative jet `g k = ∂_x^k G(0, 0)`. -/
def diagTaylorOfJet8 (g : Fin 8 → ℝ) (m : ℕ) : ℝ :=
  if h : m < 8 then g ⟨m, h⟩ / (m.factorial : ℝ) else 0

/-- **Exact `g^{pm}` consistency with `Bootstrap3DMixedCorrelator`:** `pmBlockTaylor` reproduces
`pmTransverse02` and `pmTransverse12` identically. -/
theorem pmBlockTaylor_eq_pmTransverse (C δ : ℝ) (g : Fin 8 → ℝ) :
    (2 : ℝ) * pmBlockTaylor C δ (diagTaylorOfJet8 g) 1 0 =
      pmTransverse02 C δ (g 0) (g 1) (g 2) ∧
    (2 : ℝ) * pmBlockTaylor C δ (diagTaylorOfJet8 g) 1 1 =
      pmTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  refine ⟨?_, ?_⟩ <;>
    simp [pmBlockTaylor, casimirTransverseTaylor, casimirTransversePair, casimirSolveRow,
      casimirRowRHS, shiftLookup, shiftLookupD1, shiftLookupD2, diagTaylorOfJet8,
      pmTransverse02, pmTransverse12, Nat.factorial] <;>
    ring

/-- **Exact `G^{RP}` consistency with `Bootstrap3DMixedCorrelator`:** `rpBlockTaylor` reproduces
`rpTransverse02` and `rpTransverse12` identically. -/
theorem rpBlockTaylor_eq_rpTransverse (C δ : ℝ) (g : Fin 8 → ℝ) :
    (2 : ℝ) * rpBlockTaylor C δ (diagTaylorOfJet8 g) 1 0 =
      rpTransverse02 C δ (g 0) (g 1) (g 2) ∧
    (2 : ℝ) * rpBlockTaylor C δ (diagTaylorOfJet8 g) 1 1 =
      rpTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  refine ⟨?_, ?_⟩ <;>
    simp [rpBlockTaylor, mul2DTaylor, mul1DTaylor, vPowTaylor, descPochReal,
      casimirTransverseTaylor, casimirTransversePair, casimirSolveRow, casimirRowRHS,
      shiftLookup, shiftLookupD1, shiftLookupD2, diagTaylorOfJet8,
      rpTransverse02, rpTransverse12, Finset.sum_range_succ, Nat.factorial] <;>
    ring

/-- **Exact `Λ = 7` equal-external PDE consistency:** `eqBlockTaylor` reproduces `casimir3d_G2`
and `casimir3d_G4` of `Bootstrap3DHighOrder` identically. -/
theorem eqBlockTaylor_eq_highOrder (C : ℝ) (g : Fin 8 → ℝ) :
    eqBlockTaylor C (diagTaylorOfJet8 g) 1 0 = casimir3d_G2_0 C g ∧
    eqBlockTaylor C (diagTaylorOfJet8 g) 1 1 = casimir3d_G2_1 C g ∧
    eqBlockTaylor C (diagTaylorOfJet8 g) 2 0 = casimir3d_G4_0 C g := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [eqBlockTaylor, casimirTransverseTaylor, casimirTransversePair, casimirSolveRow,
      casimirRowRHS, shiftLookup, shiftLookupD1, shiftLookupD2, diagTaylorOfJet8,
      casimir3d_G2_0, casimir3d_G2_1, casimir3d_G2_2, casimir3d_G4_0, Nat.factorial] <;>
    ring

/-- 2D Taylor table assembled from `Λ = 3` diagonal and `y²` derivative data. -/
def tableOfJet3 (g00 g10 g20 g30 g02 g12 : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => g00
  | 0, 1 => g10
  | 0, 2 => g20 / 2
  | 0, 3 => g30 / 6
  | 1, 0 => g02 / 2
  | 1, 1 => g12 / 2
  | _, _ => 0

/-- **Exact `Λ = 3` crossing consistency:** `crossingDeriv` reproduces `mixedOddVec` and
`mixedEvenVec` of `Bootstrap3DMixedCorrelator` identically. -/
theorem crossingDeriv_eq_mixedVec3 (a g00 g10 g20 g30 g02 g12 : ℝ) :
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 0 1 =
      mixedOddVec a g00 g10 g20 g30 g02 g12 0 ∧
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 0 3 =
      mixedOddVec a g00 g10 g20 g30 g02 g12 1 ∧
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 1 1 =
      mixedOddVec a g00 g10 g20 g30 g02 g12 2 ∧
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 0 0 =
      mixedEvenVec a g00 g10 g20 g02 0 ∧
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 0 2 =
      mixedEvenVec a g00 g10 g20 g02 1 ∧
    crossingDeriv a (tableOfJet3 g00 g10 g20 g30 g02 g12) 1 0 =
      mixedEvenVec a g00 g10 g20 g02 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [crossingDeriv, mul2DTaylor, vPowTaylor, descPochReal, tableOfJet3,
      mixedOddVec, mixedEvenVec, Finset.sum_range_succ, Nat.factorial] <;>
    ring

end ArbitraryOrderTransverseCasimir

/-! ## C. Arbitrary-`Λ` Canonical Basis Keys, Crossing Vectors, and Exclusion Principle -/

section ArbitraryOrderCrossing

/-- Canonical odd-`m` derivative key list `[(n, m)]` for `F_-` at derivative order `L`,
ordered by `n = 0, ..., L / 2` then odd `m ≤ L - 2 n` — exact match with `deriv_basis_keys(L)`
in `p46c1_phase_a.py` and SDPB `z.txt`. -/
def derivKeysOdd (L : ℕ) : List (ℕ × ℕ) :=
  (List.range (L / 2 + 1)).flatMap fun n =>
    ((List.range (L - 2 * n + 1)).filter fun m => m % 2 == 1).map fun m => (n, m)

/-- Canonical even-`m` derivative key list `[(n, m)]` for `F_+` at derivative order `L`,
ordered by `n = 0, ..., L / 2` then even `m ≤ L - 2 n`. -/
def derivKeysEven (L : ℕ) : List (ℕ × ℕ) :=
  (List.range (L / 2 + 1)).flatMap fun n =>
    ((List.range (L - 2 * n + 1)).filter fun m => m % 2 == 0).map fun m => (n, m)

/-- Number of derivative components per crossing channel at order `L`. -/
abbrev nCompL (L : ℕ) : ℕ := (derivKeysOdd L).length

theorem nCompL_3 : nCompL 3 = 3 := by decide
theorem nCompL_5 : nCompL 5 = 6 := by decide
theorem nCompL_7 : nCompL 7 = 10 := by decide
theorem nCompL_15 : nCompL 15 = 36 := by decide

private theorem filter_mod_eq_length_odd (k : ℕ) :
    ((List.range (2 * k + 2)).filter fun m => m % 2 == 1).length =
      ((List.range (2 * k + 2)).filter fun m => m % 2 == 0).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.filter_append, List.filter_append]
    simp only [List.length_append, List.filter_cons, List.filter_nil]
    have hm1 : (2 * k + 2) % 2 = 0 := by omega
    have hm2 : (2 * k + 2 + 1) % 2 = 1 := by omega
    simp [hm1, hm2, ih]

/-- For every odd `L`, the odd and even derivative bases have the exact same length `nCompL L`. -/
theorem derivKeysEven_length_eq_odd {L : ℕ} (hL : Odd L) :
    (derivKeysEven L).length = nCompL L := by
  obtain ⟨r, rfl⟩ := hL
  unfold nCompL derivKeysOdd derivKeysEven
  simp only [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  simp only [List.mem_range] at hn
  have hlen : 2 * r + 1 - 2 * n + 1 = 2 * (r - n) + 2 := by omega
  simp only [List.length_map, hlen]
  exact (filter_mod_eq_length_odd (r - n)).symm

/-- A `5 × nCompL L` mixed-correlator crossing vector at derivative order `L`. -/
abbrev MixedVecL (L : ℕ) := Fin 5 → Fin (nCompL L) → ℝ

/-- Pairing `α · V = ∑_e ∑_j α_{e,j} V_{e,j}` at arbitrary order `L`. -/
def mixedPairL {L : ℕ} (α V : MixedVecL L) : ℝ :=
  ∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * V e j

/-- Odd-channel crossing vector `F_-[G]` at order `L`. -/
def oddCrossingVecL (L : ℕ) (a : ℝ) (G : ℕ → ℕ → ℝ) : Fin (nCompL L) → ℝ :=
  fun j =>
    let nm := (derivKeysOdd L).get j
    crossingDeriv a G nm.1 nm.2

/-- Even-channel crossing vector `F_+[G]` at odd order `L`. -/
def evenCrossingVecL (L : ℕ) (hL : Odd L) (a : ℝ) (G : ℕ → ℕ → ℝ) : Fin (nCompL L) → ℝ :=
  fun j =>
    let nm := (derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)
    crossingDeriv a G nm.1 nm.2

/-- 2D Taylor table of the identity block `g ≡ 1`. -/
def unitTaylor : ℕ → ℕ → ℝ := fun n m => if n = 0 ∧ m = 0 then 1 else 0

/-- Identity crossing vector at arbitrary odd order `L`. -/
def mixedIdentityVecL (L : ℕ) (hL : Odd L) (ds de : ℝ) : MixedVecL L
  | ⟨0, _⟩ => oddCrossingVecL L ds unitTaylor
  | ⟨1, _⟩ => oddCrossingVecL L de unitTaylor
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => oddCrossingVecL L ((ds + de) / 2) unitTaylor
  | ⟨4, _⟩ => evenCrossingVecL L hL ((ds + de) / 2) unitTaylor

/-- Radial term vector of a `ℤ₂`-odd operator `O ∈ σ × ε` at arbitrary odd order `L`. -/
def oddTermVecL (L : ℕ) (hL : Odd L) (ds de C s p : ℝ) : MixedVecL L
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun j =>
      s * oddCrossingVecL L ((ds + de) / 2)
        (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p)) j
  | ⟨3, _⟩ =>
      oddCrossingVecL L ((ds + de) / 2)
        (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
  | ⟨4, _⟩ => fun j =>
      -evenCrossingVecL L hL ((ds + de) / 2)
        (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p)) j

/-- Radial term vector of a `ℤ₂`-even operator `O ∈ σ × σ, ε × ε` at arbitrary odd order `L`. -/
def evenTermVecL (L : ℕ) (hL : Odd L) (ds de C p x y : ℝ) : MixedVecL L
  | ⟨0, _⟩ => fun j =>
      x ^ 2 * oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j
  | ⟨1, _⟩ => fun j =>
      y ^ 2 * oddCrossingVecL L de (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun j =>
      x * y * oddCrossingVecL L ((ds + de) / 2)
        (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j
  | ⟨4, _⟩ => fun j =>
      x * y * evenCrossingVecL L hL ((ds + de) / 2)
        (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j

/-- Radial-term functional `Ψ_s(p) = α · oddTermVecL` at order `L`. -/
def oddPsiL {L : ℕ} (hL : Odd L) (α : MixedVecL L) (ds de C s p : ℝ) : ℝ :=
  mixedPairL α (oddTermVecL L hL ds de C s p)

/-- Radial-term quadratic form `E(p; x, y) = α · evenTermVecL` at order `L`. -/
def evenQuadL {L : ℕ} (hL : Odd L) (α : MixedVecL L) (ds de C p x y : ℝ) : ℝ :=
  mixedPairL α (evenTermVecL L hL ds de C p x y)

/-- **Exact `Λ = 3` identity consistency:** `mixedIdentityVecL 3` agrees entry-by-entry with
`Bootstrap3DMixedCorrelator.mixedIdentityVec`. -/
theorem mixedIdentityVecL_3_eq (ds de : ℝ) (e : Fin 5) (j : Fin 3) :
    mixedIdentityVecL 3 (by decide) ds de e (j.cast nCompL_3.symm) =
      mixedIdentityVec ds de e j := by
  have hodd : ∀ a (i : Fin 3), oddCrossingVecL 3 a unitTaylor (i.cast nCompL_3.symm) =
      let nm := ([(0, 1), (0, 3), (1, 1)] : List (ℕ × ℕ))[i.1]
      crossingDeriv a unitTaylor nm.1 nm.2 := by
    intro a i
    dsimp only [oddCrossingVecL]
    have h : (derivKeysOdd 3).get (i.cast nCompL_3.symm) =
        ([(0, 1), (0, 3), (1, 1)] : List (ℕ × ℕ))[i.1] := by
      fin_cases i <;> decide
    rw [h]
  have heven : ∀ a (i : Fin 3),
      evenCrossingVecL 3 (by decide) a unitTaylor (i.cast nCompL_3.symm) =
      let nm := ([(0, 0), (0, 2), (1, 0)] : List (ℕ × ℕ))[i.1]
      crossingDeriv a unitTaylor nm.1 nm.2 := by
    intro a i
    dsimp only [evenCrossingVecL]
    have h : (derivKeysEven 3).get
          ((i.cast nCompL_3.symm).cast (derivKeysEven_length_eq_odd (by decide : Odd 3)).symm) =
        ([(0, 0), (0, 2), (1, 0)] : List (ℕ × ℕ))[i.1] := by
      fin_cases i <;> decide
    rw [h]
  fin_cases e <;> fin_cases j <;>
    simp only [mixedIdentityVecL, mixedIdentityVec, hodd, heven,
      List.getElem_cons_zero, List.getElem_cons_succ, crossingDeriv,
      mul2DTaylor, vPowTaylor, descPochReal, unitTaylor, identity3dCrossingVec, crossing3dVec,
      identityEvenVec, mixedEvenVec, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

/-- Interchange of a summable `tsum` with the finite double sum over `Fin 5 × Fin (nCompL L)`. -/
theorem tsum_mixedL_swap {L : ℕ} {ι : Type*} (g : Fin 5 → Fin (nCompL L) → ι → ℝ)
    (hg : ∀ e j, Summable (g e j)) :
    ∑' i, ∑ e : Fin 5, ∑ j : Fin (nCompL L), g e j i =
      ∑ e : Fin 5, ∑ j : Fin (nCompL L), ∑' i, g e j i := by
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun j _ => hg e j]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Summable.tsum_finsetSum fun j _ => hg e j

/-- Pairing with a functional commutes with a summable radial series at arbitrary order `L`. -/
theorem mixedPairL_tsum {L : ℕ} (α : MixedVecL L) (w : ℕ → ℝ) (T : ℕ → MixedVecL L)
    (h : ∀ e j, Summable (fun k => w k * T k e j)) :
    Summable (fun k => w k * mixedPairL α (T k)) ∧
    mixedPairL α (fun e j => ∑' k, w k * T k e j) = ∑' k, w k * mixedPairL α (T k) := by
  have hs : ∀ e j, Summable (fun k => α e j * (w k * T k e j)) := fun e j => (h e j).mul_left _
  have heq : ∀ k, w k * mixedPairL α (T k) =
      ∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * (w k * T k e j) := by
    intro k; simp only [mixedPairL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact summable_sum fun e _ => summable_sum fun j _ => hs e j
  · simp_rw [heq]
    rw [tsum_mixedL_swap (fun e j k => α e j * (w k * T k e j)) hs]
    simp only [mixedPairL, tsum_mul_left]

/-- **Arbitrary-`Λ` mixed-system exclusion principle.** -/
theorem mixedL_bootstrap_exclusion {L : ℕ} {ι κ : Type*}
    (Vid W : MixedVecL L) (U : ι → MixedVecL L) (p : κ → ℝ) (V : κ → MixedVecL L)
    (α : MixedVecL L)
    (hp : ∀ k, 0 ≤ p k)
    (hsummU : ∀ e j, Summable (fun i => U i e j))
    (hsummV : ∀ e j, Summable (fun k => p k * V k e j))
    (hcross : ∀ e j, Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j = 0)
    (hid : 0 < mixedPairL α Vid) (hW : 0 ≤ mixedPairL α W)
    (hU : ∀ i, 0 ≤ mixedPairL α (U i)) (hV : ∀ k, 0 ≤ mixedPairL α (V k)) : False := by
  have hsU : ∀ e j, Summable (fun i => α e j * U i e j) := fun e j => (hsummU e j).mul_left _
  have hsV : ∀ e j, Summable (fun k => α e j * (p k * V k e j)) :=
    fun e j => (hsummV e j).mul_left _
  have hU' : (∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * ∑' i, U i e j) =
      ∑' i, mixedPairL α (U i) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixedL_swap (fun e j i => α e j * U i e j) hsU]
    rfl
  have hV' : (∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * ∑' k, p k * V k e j) =
      ∑' k, p k * mixedPairL α (V k) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixedL_swap (fun e j k => α e j * (p k * V k e j)) hsV]
    congr 1; ext k
    simp only [mixedPairL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  have hzero : (∑ e : Fin 5, ∑ j : Fin (nCompL L),
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) = 0 := by
    simp [hcross]
  have hsplit : (∑ e : Fin 5, ∑ j : Fin (nCompL L),
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) =
      mixedPairL α Vid + mixedPairL α W +
        (∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * ∑' i, U i e j) +
        (∑ e : Fin 5, ∑ j : Fin (nCompL L), α e j * ∑' k, p k * V k e j) := by
    simp only [mixedPairL, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hU', hV'] at hzero
  have hUn : 0 ≤ ∑' i, mixedPairL α (U i) := tsum_nonneg hU
  have hVn : 0 ≤ ∑' k, p k * mixedPairL α (V k) :=
    tsum_nonneg fun k => mul_nonneg (hp k) (hV k)
  linarith

end ArbitraryOrderCrossing

/-! ## D. PDE-Backed Arbitrary-Order Blocks, Truncation Positivity, and `#169` Bridge -/

section ArbitraryOrderBlocksAndIsland

/-- Positivity of `eqLevelSum Δ ℓ 0` for every spin `ℓ`: at level `0`, `eqTable Δ ℓ 0` starts at
`a 0 (-ℓ) = 1` and each step multiplies by a nonnegative rational ratio. -/
theorem one_le_eqLevelSum_zero (Δ : ℝ) (ℓ : ℕ) : 1 ≤ eqLevelSum Δ ℓ 0 := by
  let T0 : ℤ → ℤ → ℝ := eqSet (fun _ _ => 0) 0 (-(ℓ : ℤ)) 1
  have hinv : ∀ j : ℕ, j ≤ ℓ →
      (∀ n m : ℤ, (n ≠ 0 ∨ ∀ r ≤ j, m ≠ eqSlot ℓ 0 r) → eqFillL Δ ℓ T0 0 1 j n m = 0) ∧
      (∀ r ≤ j, 0 ≤ eqFillL Δ ℓ T0 0 1 j 0 (eqSlot ℓ 0 r)) ∧
      eqFillL Δ ℓ T0 0 1 j 0 (eqSlot ℓ 0 0) = 1 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun n m hnm => ?_, fun r hr => ?_, ?_⟩
      · simp only [eqFillL, T0, eqSet]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl⟩
        rcases hnm with h0 | hr
        · exact h0 rfl
        · exact hr 0 le_rfl (by simp [eqSlot])
      · have hr0 : r = 0 := by omega
        subst hr0
        simp [eqFillL, T0, eqSet, eqSlot]
      · simp [eqFillL, T0, eqSet, eqSlot]
    | succ j ih =>
      obtain ⟨hz, hnn, h1⟩ := ih (by omega)
      set T := eqFillL Δ ℓ T0 0 1 j
      set m0 : ℤ := eqSlot ℓ 0 (1 + j)
      have hne_prev : ∀ r ≤ j, eqSlot ℓ 0 r ≠ m0 := by
        intro r hr h; simp only [m0, eqSlot] at h; omega
      have hval_nn : 0 ≤ -casEqn Δ ℓ T (0 + 1) (m0 - 1) / eqPivotL Δ ℓ 0 m0 := by
        have hT0 : ∀ n m : ℤ, n ≠ 0 → T n m = 0 := fun n m hn => hz n m (Or.inl hn)
        have hTm0 : T 0 m0 = 0 := hz 0 m0 (Or.inr fun r hr => (hne_prev r hr).symm)
        have hcas : casEqn Δ ℓ T (0 + 1) (m0 - 1) =
            -2 * (casimir3d Δ ℓ - 2 * (((Δ + (m0 - 2 : ℝ)) / 2) ^ 2 +
              ((Δ - (m0 - 2 : ℝ)) / 2) ^ 2) + 2 * ((Δ + (m0 - 2 : ℝ)) / 2) +
              4 * ((Δ - (m0 - 2 : ℝ)) / 2)) * T 0 (m0 - 2) := by
          unfold casEqn casTerm
          have hz1 : T (-2) (m0 - 4) = 0 := hT0 _ _ (by omega)
          have hz2 : T (-2) (m0 + 2) = 0 := hT0 _ _ (by omega)
          have hz3 : T (-4) (m0 - 4) = 0 := hT0 _ _ (by omega)
          have hz4 : T (-4) (m0 + 2) = 0 := hT0 _ _ (by omega)
          have hz5 : T (-6) (m0 - 2) = 0 := hT0 _ _ (by omega)
          have hz6 : T (-6) m0 = 0 := hT0 _ _ (by omega)
          have hsub1 : (0 + 1 : ℤ) - 1 = 0 := by omega
          have hsub2 : (0 + 1 : ℤ) - 3 = -2 := by omega
          have hsub3 : (0 + 1 : ℤ) - 5 = -4 := by omega
          have hsub4 : (0 + 1 : ℤ) - 7 = -6 := by omega
          have hm1 : (m0 - 1 : ℤ) + 1 = m0 := by omega
          have hm2 : (m0 - 1 : ℤ) - 1 = m0 - 2 := by omega
          have hm3 : (m0 - 1 : ℤ) + 3 = m0 + 2 := by omega
          have hm4 : (m0 - 1 : ℤ) - 3 = m0 - 4 := by omega
          rw [hsub1, hsub2, hsub3, hsub4, hm1, hm2, hm3, hm4,
            hTm0, hz1, hz2, hz3, hz4, hz5, hz6]
          push_cast; ring
        have hm0_val : (m0 : ℝ) = 2 * ((j : ℝ) + 1) - (ℓ : ℝ) := by
          simp only [m0, eqSlot]; push_cast; ring
        have hnum_eq : casimir3d Δ ℓ - 2 * (((Δ + (m0 - 2 : ℝ)) / 2) ^ 2 +
            ((Δ - (m0 - 2 : ℝ)) / 2) ^ 2) + 2 * ((Δ + (m0 - 2 : ℝ)) / 2) +
            4 * ((Δ - (m0 - 2 : ℝ)) / 2) =
            (2 * (ℓ : ℝ) - 2 * (j : ℝ)) * (2 * (j : ℝ) + 1) := by
          unfold casimir3d; rw [hm0_val]; ring
        have hpiv_eq : eqPivotL Δ ℓ 0 m0 =
            2 * ((2 * (ℓ : ℝ) - 2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 2)) := by
          unfold eqPivotL; rw [hm0_val]; push_cast; ring
        have hj_le : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hj
        have hTprev_nn : 0 ≤ T 0 (m0 - 2) := by
          have : m0 - 2 = eqSlot ℓ 0 j := by simp only [m0, eqSlot]; omega
          rw [this]; exact hnn j le_rfl
        rw [hcas, hnum_eq, hpiv_eq]
        have hpos1 : 0 ≤ 2 * (ℓ : ℝ) - 2 * (j : ℝ) := by linarith
        have hpos2 : 0 < 2 * (ℓ : ℝ) - 2 * (j : ℝ) - 1 := by linarith
        have hpos3 : 0 < 2 * (j : ℝ) + 2 := by positivity
        have hpos4 : 0 ≤ 2 * (j : ℝ) + 1 := by positivity
        have hneg : -(-2 * ((2 * (ℓ : ℝ) - 2 * (j : ℝ)) * (2 * (j : ℝ) + 1)) * T 0 (m0 - 2)) =
            2 * ((2 * (ℓ : ℝ) - 2 * (j : ℝ)) * (2 * (j : ℝ) + 1)) * T 0 (m0 - 2) := by ring
        rw [hneg]
        exact div_nonneg (by positivity) (by positivity)
      refine ⟨fun n m hnm => ?_, fun r hr => ?_, ?_⟩
      · simp only [eqFillL, eqStepL, eqSet]
        rw [ite_eq_right]
        · exact hz n m (hnm.imp_right fun h r hr => h r (by omega))
        · rintro ⟨rfl, rfl⟩
          rcases hnm with h0 | h
          · exact h0 rfl
          · exact h (j + 1) le_rfl (by simp only [eqSlot]; omega)
      · simp only [eqFillL, eqStepL, eqSet]
        by_cases hrj : r = j + 1
        · subst hrj
          have hm0_eq : eqSlot ℓ 0 (j + 1) = m0 := by simp only [m0, eqSlot]; omega
          rw [hm0_eq]
          dsimp only [m0, T] at hval_nn ⊢
          simp only [zero_add] at hval_nn
          simpa using hval_nn
        · rw [ite_eq_right (fun h => hne_prev r (by omega) h.2)]
          exact hnn r (by omega)
      · simp only [eqFillL, eqStepL, eqSet]
        rw [ite_eq_right (fun h => hne_prev 0 (Nat.zero_le j) h.2)]
        exact h1
  obtain ⟨-, hnn, h1⟩ := hinv ℓ le_rfl
  unfold eqLevelSum
  simp only [Nat.cast_zero, add_zero, Finset.sum_range_succ']
  have hfirst : eqRec Δ ℓ 0 (2 * 0 - (ℓ : ℤ)) = 1 := by
    simpa [eqRec, eqTable, eqSlot] using h1
  have hrest : 0 ≤ ∑ k ∈ Finset.range ℓ, eqRec Δ ℓ 0 (2 * (((k + 1 : ℕ) : ℤ)) - (ℓ : ℤ)) := by
    refine Finset.sum_nonneg fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simpa [eqRec, eqTable, eqSlot] using hnn (k + 1) (by omega)
  linarith

/-- Arbitrary-order unitary `ℤ₂`-even block backed by a `CasimirFormalBlock` (from `#178`):
its radial coefficients `c k = F.levelSum (2 * k)` are automatically determined up to any
non-resonant order `K` by `eqLevelSum Δ ℓ (2 * k)` without extra ratio hypotheses. -/
structure MixedEvenBlockDataL (L : ℕ) (hL : Odd L) (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Formal Casimir block solving the 3D equal-external radial Casimir recursion. -/
  F : CasimirFormalBlock Δ ℓ
  /-- Unitarity: scalars `Δ > 1/2`, even spins `ℓ ≥ 2` with `Δ ≥ ℓ + 1`. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- Positive leading coefficient `c₀ = F.levelSum 0 > 0`. -/
  hc0_pos : 0 < F.levelSum 0
  /-- Reflection positivity of every radial coefficient `c_k = F.levelSum (2 * k)`. -/
  hc_nonneg : ∀ k, 0 ≤ F.levelSum (2 * k)
  /-- Summability of the termwise crossing series at order `L`. -/
  hsumm : ∀ x y : ℝ, ∀ e j, Summable (fun k : ℕ =>
    F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0 *
      evenTermVecL L hL ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j)

theorem MixedEvenBlockDataL.even_spin {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) : Even ℓ := by
  rcases B.hunit with ⟨rfl, _⟩ | ⟨_, he, _⟩
  · exact Even.zero
  · exact he

/-- Exact arbitrary-order radial ratio `F.levelSum (2k) = F.levelSum 0 * (eqLevelSum (2k) /
eqLevelSum 0)` whenever `EqPivotsSymNe Δ ℓ K` and `2k ≤ K`. -/
theorem MixedEvenBlockDataL.levelSum_div_eq {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) {K : ℕ} (hp : EqPivotsSymNe Δ ℓ K)
    {k : ℕ} (hk : 2 * k ≤ K) :
    B.F.levelSum (2 * k) =
      B.F.levelSum 0 * (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) := by
  have h0 : eqLevelSum Δ ℓ 0 ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_eqLevelSum_zero Δ ℓ)).ne'
  have h2k := B.F.levelSum_eq_eqLevelSum B.even_spin hp hk (even_two_mul k)
  have hz := B.F.levelSum_eq_eqLevelSum B.even_spin hp (Nat.zero_le K) Even.zero
  rw [h2k, hz]
  field_simp

/-- Crossing vector of a `ℤ₂`-even block at order `L`. -/
def MixedEvenBlockDataL.vec {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (x y : ℝ) : MixedVecL L :=
  fun e j => ∑' k : ℕ, B.F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0 *
    evenTermVecL L hL ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j

/-- **Arbitrary-order truncation positivity reduction for `ℤ₂`-even blocks (`P46-C2b`).**
If `EqPivotsSymNe Δ ℓ (2 * K)` holds, the `K`-term exact recursion sum is nonnegative, and every
tail radial term `k ≥ K` is nonnegative, then `α · B.vec x y ≥ 0`. -/
theorem MixedEvenBlockDataL.pair_nonneg_of_trunc {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) (K : ℕ)
    (hp : EqPivotsSymNe Δ ℓ (2 * K)) (x y : ℝ)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y)
    (htail : ∀ k : ℕ, K ≤ k →
      0 ≤ evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y) :
    0 ≤ mixedPairL α (B.vec x y) := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0 *
    evenQuadL hL α ds de C (Δ + 2 * k) x y with hf
  obtain ⟨hsf, heq⟩ := mixedPairL_tsum α (fun k => B.F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0)
    (fun k => evenTermVecL L hL ds de C (Δ + 2 * k) x y) (B.hsumm x y)
  rw [show mixedPairL α (B.vec x y) = ∑' k, f k from heq]
  rw [← (show Summable f from hsf).sum_add_tsum_nat_add K]
  have htail_nn : 0 ≤ ∑' k, f (k + K) := tsum_nonneg fun k =>
    mul_nonneg (mul_nonneg (B.hc_nonneg (k + K)) (radialPow_zero_pos _).le)
      (htail (k + K) (by omega))
  have hrho_pos : 0 < rhoCoord (1 / 2) := by
    have := four_rhoCoord_half_pos; linarith
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL α ds de C (Δ + 2 * k) x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hrat := B.levelSum_div_eq hp (by omega : 2 * k ≤ 2 * K)
    have hpow : radialPow (Δ + 2 * k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ (2 * k) := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    simp only [hf, hrat, hpow]
    ring
  rw [hhead_eq]
  have hhead_nn : 0 ≤ B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de C (Δ + 2 * k) x y :=
    mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead
  linarith

/-- Arbitrary-order unitary `ℤ₂`-odd block backed by a `MixedCasimirFormalBlock` (from `#110`):
its radial coefficients `c k = F.rpCoeff k` are automatically determined up to any non-resonant
order `K` by `mixRpCoeff Δ ℓ (de - ds) k` without extra ratio hypotheses. -/
structure MixedOddBlockDataL (L : ℕ) (hL : Odd L) (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Formal mixed Casimir block solving the 32-term unequal-external recursion. -/
  F : MixedCasimirFormalBlock Δ ℓ (de - ds)
  /-- Unitarity: `Δ > 1/2` for scalars, `Δ > ℓ + 1` for spinning operators. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)
  /-- Positive leading coefficient `c₀ = F.rpCoeff 0 > 0`. -/
  hc0_pos : 0 < F.rpCoeff 0
  /-- Reflection positivity of every radial coefficient `c_k = F.rpCoeff k`. -/
  hc_nonneg : ∀ k, 0 ≤ F.rpCoeff k
  /-- Summability of the termwise crossing series at order `L`. -/
  hsumm : ∀ e j, Summable (fun k : ℕ =>
    F.rpCoeff k * radialPow (Δ + k) 0 *
      oddTermVecL L hL ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

/-- Crossing vector of a `ℤ₂`-odd block at order `L`. -/
def MixedOddBlockDataL.vec {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) : MixedVecL L :=
  fun e j => ∑' k : ℕ, B.F.rpCoeff k * radialPow (Δ + k) 0 *
    oddTermVecL L hL ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

/-- **Arbitrary-order truncation positivity reduction for `ℤ₂`-odd blocks (`P46-C2b`).**
If `MixPivotsSymNe Δ ℓ K` holds, the `K`-term exact recursion sum is nonnegative, and every tail
radial term `k ≥ K` is nonnegative, then `α · B.vec ≥ 0`. -/
theorem MixedOddBlockDataL.pair_nonneg_of_trunc {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) (K : ℕ)
    (hp : MixPivotsSymNe Δ ℓ K)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k))
    (htail : ∀ k : ℕ, K ≤ k →
      0 ≤ oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k)) :
    0 ≤ mixedPairL α B.vec := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.F.rpCoeff k * radialPow (Δ + k) 0 *
    oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPairL_tsum α (fun k => B.F.rpCoeff k * radialPow (Δ + k) 0)
    (fun k => oddTermVecL L hL ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  rw [show mixedPairL α B.vec = ∑' k, f k from heq]
  rw [← (show Summable f from hsf).sum_add_tsum_nat_add K]
  have htail_nn : 0 ≤ ∑' k, f (k + K) := tsum_nonneg fun k =>
    mul_nonneg (mul_nonneg (B.hc_nonneg (k + K)) (radialPow_zero_pos _).le)
      (htail (k + K) (by omega))
  have hrho_pos : 0 < rhoCoord (1 / 2) := by
    have := four_rhoCoord_half_pos; linarith
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hrat := B.F.rpCoeff_div_eq hp (by omega : k ≤ K)
    have hpow : radialPow (Δ + k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ k := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
    simp only [hf, hrat, hpow]
    ring
  rw [hhead_eq]
  have hhead_nn : 0 ≤ B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) :=
    mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead
  linarith

/-- Unitary 3D `σ`/`ε` mixed-correlator crossing solution at arbitrary odd order `L` with gaps
`Δ_{ε'} ≥ 3`, `Δ_{σ'} ≥ 3` and PDE-backed blocks (`CasimirFormalBlock` and
`MixedCasimirFormalBlock`). -/
structure MixedCorrelator3DSolutionL.{u, v} (L : ℕ) (hL : Odd L) (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type u
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type v
  /-- `ℤ₂`-even dimensions, spins, PDE-backed blocks, and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockDataL L hL ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, PDE-backed blocks, and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockDataL L hL ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` scalar of dimension `Δ_ε` with canonical normalization `c₀ = 4^{Δ_ε}`. -/
  epsBlock : MixedEvenBlockDataL L hL ds de de 0
  heps_norm : epsBlock.F.levelSum 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` scalar of dimension `Δ_σ` with canonical normalization `c₀ = 4^{Δ_σ}`. -/
  sigBlock : MixedOddBlockDataL L hL ds de ds 0
  hsig_norm : sigBlock.F.rpCoeff 0 = (4 : ℝ) ^ ds
  /-- Summability of operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The `5 × nCompL L` crossing equations. -/
  hcross : ∀ e j, mixedIdentityVecL L hL ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **Arbitrary-`Λ` mixed-correlator exclusion theorem.** -/
theorem MixedCorrelator3DSolutionL.exclusion.{u, v} {L : ℕ} {hL : Odd L} {ds de : ℝ}
    (S : MixedCorrelator3DSolutionL.{u, v} L hL ds de) (α : MixedVecL L)
    (hid : 0 < mixedPairL α (mixedIdentityVecL L hL ds de))
    (hiso : ∀ x y : ℝ,
      0 ≤ mixedPairL α (S.epsBlock.vec x y) + x ^ 2 * mixedPairL α S.sigBlock.vec)
    (hE : ∀ i, ∀ x y : ℝ, 0 ≤ mixedPairL α ((S.blockE i).vec x y))
    (hO : ∀ k, 0 ≤ mixedPairL α (S.blockO k).vec) : False := by
  refine mixedL_bootstrap_exclusion (mixedIdentityVecL L hL ds de)
    (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j + S.lamSSE ^ 2 * S.sigBlock.vec e j)
    (fun i => (S.blockE i).vec (S.lamSS i) (S.lamEE i)) S.pO (fun k => (S.blockO k).vec) α
    S.hpO S.hsummE S.hsummO S.hcross hid ?_ (fun i => hE i _ _) hO
  have hlin : mixedPairL α (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j +
      S.lamSSE ^ 2 * S.sigBlock.vec e j) =
      mixedPairL α (S.epsBlock.vec S.lamSSE S.lamEEE) +
        S.lamSSE ^ 2 * mixedPairL α S.sigBlock.vec := by
    simp only [mixedPairL, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hlin]
  exact hiso _ _

/-- Existence predicate for a unitary mixed-correlator crossing solution at order `L`,
compatible with the `Mix : ℝ → ℝ → Prop` parameter of `isingIslandSysPDE` (`#169`). -/
def isingMixedL.{u, v} (L : ℕ) (hL : Odd L) (ds de : ℝ) : Prop :=
  Nonempty (MixedCorrelator3DSolutionL.{u, v} L hL ds de)

/-- **Rectangle exclusion for `isingMixedL`:** a single order-`L` dual functional `α` certifying
identity, isolated, even-continuum, and odd-continuum positivity on `[sLo, sHi] × [eLo, eHi]`
excludes `isingMixedL L hL ds de` on the entire rectangle (plugging directly into
`rectExcludes_isingIslandSys` and `isingIslandBoxParamPDE_enclosure_of_grids_three`). -/
theorem not_isingMixedL_on_rect.{u, v} {L : ℕ} {hL : Odd L} {sLo sHi eLo eHi : ℝ}
    (α : MixedVecL L)
    (hid : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
      0 < mixedPairL α (mixedIdentityVecL L hL ds de))
    (hiso : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
      ∀ (S : MixedCorrelator3DSolutionL.{u, v} L hL ds de) (x y : ℝ),
        0 ≤ mixedPairL α (S.epsBlock.vec x y) + x ^ 2 * mixedPairL α S.sigBlock.vec)
    (hE : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
      ∀ (S : MixedCorrelator3DSolutionL.{u, v} L hL ds de) (i : S.ιE) (x y : ℝ),
        0 ≤ mixedPairL α ((S.blockE i).vec x y))
    (hO : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
      ∀ (S : MixedCorrelator3DSolutionL.{u, v} L hL ds de) (k : S.ιO),
        0 ≤ mixedPairL α (S.blockO k).vec)
    {ds de : ℝ} (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eLo ≤ de) (he1 : de ≤ eHi) :
    ¬ isingMixedL.{u, v} L hL ds de := by
  rintro ⟨S⟩
  exact S.exclusion α (hid ds de hs0 hs1 he0 he1) (hiso ds de hs0 hs1 he0 he1 S)
    (hE ds de hs0 hs1 he0 he1 S) (hO ds de hs0 hs1 he0 he1 S)

end ArbitraryOrderBlocksAndIsland

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
