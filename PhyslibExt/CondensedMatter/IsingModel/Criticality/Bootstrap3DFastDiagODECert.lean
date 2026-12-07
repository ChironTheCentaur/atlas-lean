/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialHeadCert

/-!
# Fast `O(K)` Diagonal-ODE & Pre-Contracted `(C, p)` Polynomial Verifier (`P46-C2b-6`)

Upgrades the arbitrary-`Λ` 3D Ising mixed-correlator verifier (`P46-C2b-5`) for fast pure-kernel
`Λ = 15` (`180`-component) 2D-rectangle and single-correlator strip certification:

1. **Section A (`DiagODERec`):** Exact 4th-order `SO(4, 1)` diagonal radial ODE
   (Hogervorst–Rychkov 2013 / Dolan–Osborn quadratic + quartic Casimir) for `d = 3` conformal
   blocks on `z = z̄`:
   * 3-term even recurrence (`EvenDiagODE`, `P = 0`) and 7-term odd reflection-positive recurrence
     (`OddRpDiagODE`, `P = -δ²/4`), with factored indicial pivot
     `piv(n) = n (2Δ + n - 3) (Δ + n - ℓ - 2) (Δ + n + ℓ - 1)`.
   * **Zero interior resonances** on the entire unitary spectrum (`evenDiagODEPivot_pos`,
     `oddDiagODEPivot_pos`, `oddDiagODEPivot_ne_zero_sig`), eliminating the quadratic-Casimir-only
     resonance degeneracies (e.g. `ℓ = 4, Δ = 11/2`) and reducing radial recursion from
     `O(K (ℓ + K))` to `O(K)`.
   * Exact 1-line pole cancellation at the unitarity bound `Δ = ℓ + 1` (`oddRpDiagODECoeffPole`).
   * `MixedCorrelator3DSolutionODE` / `isingMixedODE`, order monotonicity `isingMixedODE_mono`
     (`L₁ ≤ L₂ → isingMixedODE L₂ → isingMixedODE L₁`), and single-correlator strip exclusion
     `not_isingMixedODE_of_singleCorrelator`.
2. **Section B (`FastNatSInterval`):** Pure-`Nat` sign-split `SInterval.mulF` / `divPosF` and
   matching `TM2` combinators bypassing Mathlib `LinearOrder ℤ` overhead in the Lean kernel.
3. **Section C (`WPolyI_TM2`):** Collapses pre-verified `(C, p)` weighted polynomials `WPolyI`
   (from `P46-C2b-4` `checkEvenMatW` / `checkOddPsiW`) in `C` once per `(ℓ, box)`, turning each
   radial term evaluation `k = 0, …, K - 1` into a degree-`L` 1D Horner evaluation.
4. **Section D (`DiagODETM2`):** Certified `TM2` evaluators for the 3-term even, 7-term odd, and
   pole-cancelled 7-term odd diagonal ODEs.
5. **Section E (`FastRectCert`):** End-to-end pure-kernel `decide +kernel` exclusion theorems
   `not_isingMixedODE_on_rect_fast` (5-channel arbitrary-`Λ` 2D rectangle) and
   `not_isingMixedODE_on_strip_single` (1-channel `⟨σσσσ⟩` vertical strip), wired directly into
   `isingIslandSysPDE`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Exact 4th-Order `SO(4, 1)` Diagonal Radial ODE & Monotonicity -/

section DiagODERec

/-- Half of the 3D quadratic Casimir eigenvalue `c₂ = (Δ(Δ - 3) + ℓ(ℓ + 1)) / 2`. -/
noncomputable def diagODEC2 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  casimir3d Δ ℓ / 2

/-- The 3D quartic Casimir eigenvalue `c₄ = (Δ - 1)(Δ - 2) ℓ(ℓ + 1)`. -/
def diagODEC4 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  (Δ - 1) * (Δ - 2) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1))

/-- Leading (`m = 0`) coefficient polynomial of the `d = 3` 4th-order diagonal radial ODE. -/
def diagODER0 (r c2 c4 : ℝ) : ℝ :=
  r * (r - 1) * (r - 2) * (r - 3) - 2 * c2 * (r - 1) * (r - 2) + c4

/-- Level-shift `m = 2` coefficient polynomial of the `d = 3` 4th-order diagonal radial ODE. -/
def diagODER2 (r c2 c4 : ℝ) : ℝ :=
  -3 * r * (r - 1) * (r ^ 2 - r + 2) + 2 * c2 * (3 * r ^ 2 - 3 * r + 2) - 3 * c4

/-- Level-shift `m = 4` coefficient polynomial (`-R₂(-r)`). -/
def diagODER4 (r c2 c4 : ℝ) : ℝ :=
  -diagODER2 (-r) c2 c4

/-- Level-shift `m = 6` coefficient polynomial (`-R₀(-r)`). -/
def diagODER6 (r c2 c4 : ℝ) : ℝ :=
  -diagODER0 (-r) c2 c4

/-- Exact factored indicial polynomial of the `d = 3` 4th-order diagonal ODE:
`R₀(Δ + n) = n (2Δ + n - 3) (Δ + n - ℓ - 2) (Δ + n + ℓ - 1)`. -/
theorem diagODER0_eq_pivot (Δ : ℝ) (ℓ : ℕ) (n : ℝ) :
    diagODER0 (Δ + n) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) =
      n * (2 * Δ + n - 3) * (Δ + n - (ℓ : ℝ) - 2) * (Δ + n + (ℓ : ℝ) - 1) := by
  unfold diagODER0 diagODEC2 diagODEC4 casimir3d
  ring

/-- At `n = 0`, the indicial polynomial `R₀(Δ)` vanishes identically. -/
theorem diagODER0_zero (Δ : ℝ) (ℓ : ℕ) :
    diagODER0 Δ (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) = 0 := by
  have h := diagODER0_eq_pivot Δ ℓ 0
  simpa using h

/-- **Zero resonances for even blocks (`P = 0`):** for every unitary even block
(`ℓ = 0, Δ > 1/2` or `ℓ ≥ 2, Δ ≥ ℓ + 1`) and every `k ≥ 1`, `R₀(Δ + 2k) > 0`. -/
theorem evenDiagODEPivot_pos {Δ : ℝ} {ℓ : ℕ}
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ))
    {k : ℕ} (hk : 1 ≤ k) :
    0 < diagODER0 (Δ + 2 * (k : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  rw [diagODER0_eq_pivot]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  rcases hunit with ⟨rfl, hΔ⟩ | ⟨hℓ2, _, hΔ⟩
  · have h2 : (0 : ℝ) < 2 * Δ + 2 * (k : ℝ) - 3 := by linarith
    have h3 : (0 : ℝ) < Δ + 2 * (k : ℝ) - (0 : ℕ) - 2 := by simp; linarith
    have h4 : (0 : ℝ) < Δ + 2 * (k : ℝ) + (0 : ℕ) - 1 := by simp; linarith
    positivity
  · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have h2 : (0 : ℝ) < 2 * Δ + 2 * (k : ℝ) - 3 := by linarith
    have h3 : (0 : ℝ) < Δ + 2 * (k : ℝ) - (ℓ : ℝ) - 2 := by linarith
    have h4 : (0 : ℝ) < Δ + 2 * (k : ℝ) + (ℓ : ℝ) - 1 := by linarith
    positivity

/-- **Zero resonances for odd continuum blocks:** for every unitary odd block with `Δ ≥ 3`
(`ℓ = 0`) or `Δ > ℓ + 1` (`ℓ ≥ 1`) and every `n ≥ 1`, `R₀(Δ + n) > 0`. -/
theorem oddDiagODEPivot_pos {Δ : ℝ} {ℓ : ℕ}
    (hunit : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ))
    {n : ℕ} (hn : 1 ≤ n) :
    0 < diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  rw [diagODER0_eq_pivot]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hunit with ⟨rfl, hΔ⟩ | ⟨hℓ1, hΔ⟩
  · have h2 : (0 : ℝ) < 2 * Δ + (n : ℝ) - 3 := by linarith
    have h3 : (0 : ℝ) < Δ + (n : ℝ) - (0 : ℕ) - 2 := by simp; linarith
    have h4 : (0 : ℝ) < Δ + (n : ℝ) + (0 : ℕ) - 1 := by simp; linarith
    positivity
  · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    have h2 : (0 : ℝ) < 2 * Δ + (n : ℝ) - 3 := by linarith
    have h3 : (0 : ℝ) < Δ + (n : ℝ) - (ℓ : ℝ) - 2 := by linarith
    have h4 : (0 : ℝ) < Δ + (n : ℝ) + (ℓ : ℝ) - 1 := by linarith
    positivity

/-- **Zero resonances for isolated `σ` (`ℓ = 0`, `1/2 < Δ < 1`):** for every `n ≥ 1`,
`R₀(Δ + n) ≠ 0`. -/
theorem oddDiagODEPivot_ne_zero_sig {Δ : ℝ} (h0 : 1 / 2 < Δ) (h1 : Δ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ 0) (diagODEC4 Δ 0) ≠ 0 := by
  rw [diagODER0_eq_pivot]
  simp only [Nat.cast_zero, sub_zero, add_zero]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf1 : (n : ℝ) ≠ 0 := by linarith
  have hf4 : Δ + (n : ℝ) - 1 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hf2 : 2 * Δ + (1 : ℕ) - 3 ≠ 0 := by push_cast; linarith
    have hf3 : Δ + (1 : ℕ) - 2 ≠ 0 := by push_cast; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4
  · have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hf2 : 2 * Δ + (n : ℝ) - 3 ≠ 0 := by linarith
    have hf3 : Δ + (n : ℝ) - 2 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4

/-- 3-term equal-external (`P = 0`) diagonal radial ODE recurrence on `c k = levelSum (2 * k)`. -/
def EvenDiagODE (Δ : ℝ) (ℓ : ℕ) (c : ℕ → ℝ) : Prop :=
  let c2 := diagODEC2 Δ ℓ
  let c4 := diagODEC4 Δ ℓ
  ∀ k : ℕ, 1 ≤ k →
    diagODER0 (Δ + 2 * (k : ℝ)) c2 c4 * c k +
      diagODER2 (Δ + 2 * (k : ℝ) - 2) c2 c4 * c (k - 1) +
      (if 2 ≤ k then diagODER4 (Δ + 2 * (k : ℝ) - 4) c2 c4 * c (k - 2) else 0) +
      (if 3 ≤ k then diagODER6 (Δ + 2 * (k : ℝ) - 6) c2 c4 * c (k - 3) else 0) = 0

/-- Canonical normalized solution (`c 0 = 1`) of the 3-term even diagonal radial ODE. -/
noncomputable def evenDiagODECoeff (Δ : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let n := k + 1
    let c2 := diagODEC2 Δ ℓ
    let c4 := diagODEC4 Δ ℓ
    let rhs :=
      diagODER2 (Δ + 2 * (n : ℝ) - 2) c2 c4 * evenDiagODECoeff Δ ℓ k +
      (if 2 ≤ n then diagODER4 (Δ + 2 * (n : ℝ) - 4) c2 c4 * evenDiagODECoeff Δ ℓ (k - 1)
        else 0) +
      (if 3 ≤ n then diagODER6 (Δ + 2 * (n : ℝ) - 6) c2 c4 * evenDiagODECoeff Δ ℓ (k - 2)
        else 0);
    (-rhs) / diagODER0 (Δ + 2 * (n : ℝ)) c2 c4

/-- Uniqueness of the 3-term even diagonal radial ODE: whenever all pivots are nonzero,
`c k = c 0 * evenDiagODECoeff Δ ℓ k` for every `k : ℕ`. -/
theorem EvenDiagODE.eq_mul_coeff {Δ : ℝ} {ℓ : ℕ} {c : ℕ → ℝ} (hode : EvenDiagODE Δ ℓ c)
    (hpiv : ∀ k : ℕ, 1 ≤ k →
      diagODER0 (Δ + 2 * (k : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0) :
    ∀ k : ℕ, c k = c 0 * evenDiagODECoeff Δ ℓ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [evenDiagODECoeff]
    | m + 1 =>
      have heq := hode (m + 1) (Nat.succ_pos m)
      have hp := hpiv (m + 1) (Nat.succ_pos m)
      have ih1 : c m = c 0 * evenDiagODECoeff Δ ℓ m := ih m (Nat.lt_succ_self m)
      have ih2 : 2 ≤ m + 1 → c (m - 1) = c 0 * evenDiagODECoeff Δ ℓ (m - 1) :=
        fun _ => ih (m - 1) (by omega)
      have ih3 : 3 ≤ m + 1 → c (m - 2) = c 0 * evenDiagODECoeff Δ ℓ (m - 2) :=
        fun _ => ih (m - 2) (by omega)
      have hs2 : m + 1 - 2 = m - 1 := by omega
      have hs3 : m + 1 - 3 = m - 2 := by omega
      simp only [Nat.add_sub_cancel, hs2, hs3] at heq
      rw [ih1] at heq
      have h2 : (if 2 ≤ m + 1 then diagODER4 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 4)
            (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * c (m - 1) else 0) =
          c 0 * (if 2 ≤ m + 1 then diagODER4 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 4)
            (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * evenDiagODECoeff Δ ℓ (m - 1) else 0) := by
        split_ifs with h
        · rw [ih2 h]; ring
        · ring
      have h3 : (if 3 ≤ m + 1 then diagODER6 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 6)
            (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * c (m - 2) else 0) =
          c 0 * (if 3 ≤ m + 1 then diagODER6 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 6)
            (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * evenDiagODECoeff Δ ℓ (m - 2) else 0) := by
        split_ifs with h
        · rw [ih3 h]; ring
        · ring
      rw [h2, h3] at heq
      unfold evenDiagODECoeff
      dsimp only
      have hmul : diagODER0 (Δ + 2 * ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
          c (m + 1) =
          diagODER0 (Δ + 2 * ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
            (c 0 * (-(diagODER2 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 2) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
                evenDiagODECoeff Δ ℓ m +
              (if 2 ≤ m + 1 then diagODER4 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 4) (diagODEC2 Δ ℓ)
                  (diagODEC4 Δ ℓ) * evenDiagODECoeff Δ ℓ (m - 1) else 0) +
              (if 3 ≤ m + 1 then diagODER6 (Δ + 2 * ((m + 1 : ℕ) : ℝ) - 6) (diagODEC2 Δ ℓ)
                  (diagODEC4 Δ ℓ) * evenDiagODECoeff Δ ℓ (m - 2) else 0)) /
              diagODER0 (Δ + 2 * ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ))) := by
        field_simp [hp]
        linarith
      exact mul_left_cancel₀ hp hmul

/-- Scalar-argument 7-term linear RHS of the odd reflection-positive (`P = -δ² / 4`) diagonal
radial ODE at step `n ≥ 1`. -/
noncomputable def oddRpDiagODERHSFrom (Δ : ℝ) (ℓ : ℕ) (P : ℝ) (n : ℕ)
    (c1 c2 c3 c4 c5 c6 c7 : ℝ) : ℝ :=
  let c2v := diagODEC2 Δ ℓ
  let c4v := diagODEC4 Δ ℓ
  let r1 := Δ + (n : ℝ) - 1
  let r2 := Δ + (n : ℝ) - 2
  let r3 := Δ + (n : ℝ) - 3
  let r4 := Δ + (n : ℝ) - 4
  let r5 := Δ + (n : ℝ) - 5
  let r6 := Δ + (n : ℝ) - 6
  let r7 := Δ + (n : ℝ) - 7
  (-diagODER0 r1 c2v c4v + 16 * P * (r1 - 1) ^ 2) * c1 +
  (if 2 ≤ n then (diagODER2 r2 c2v c4v + 16 * P * (r2 ^ 2 - 1)) * c2 else 0) +
  (if 3 ≤ n then (-diagODER2 r3 c2v c4v - 32 * P * (r3 ^ 2 - r3 + 2)) * c3 else 0) +
  (if 4 ≤ n then (diagODER4 r4 c2v c4v - 32 * P * (r4 ^ 2 + r4 + 2)) * c4 else 0) +
  (if 5 ≤ n then (-diagODER4 r5 c2v c4v + 16 * P * (r5 ^ 2 - 1)) * c5 else 0) +
  (if 6 ≤ n then (diagODER6 r6 c2v c4v + 16 * P * (r6 + 1) ^ 2) * c6 else 0) +
  (if 7 ≤ n then (-diagODER6 r7 c2v c4v) * c7 else 0)

/-- The 7-term linear RHS of the odd reflection-positive (`P = -δ² / 4`) diagonal radial ODE
at step `n ≥ 1`. -/
noncomputable def oddRpDiagODERHS (Δ : ℝ) (ℓ : ℕ) (P : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  oddRpDiagODERHSFrom Δ ℓ P n (c (n - 1)) (c (n - 2)) (c (n - 3))
    (c (n - 4)) (c (n - 5)) (c (n - 6)) (c (n - 7))

theorem oddRpDiagODERHS_smul (Δ : ℝ) (ℓ : ℕ) (P a : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    oddRpDiagODERHS Δ ℓ P (fun k => a * c k) n = a * oddRpDiagODERHS Δ ℓ P c n := by
  unfold oddRpDiagODERHS oddRpDiagODERHSFrom
  dsimp only
  split_ifs <;> ring

theorem oddRpDiagODERHS_congr {Δ : ℝ} {ℓ : ℕ} {P : ℝ} {c₁ c₂ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ j < n, c₁ j = c₂ j) :
    oddRpDiagODERHS Δ ℓ P c₁ n = oddRpDiagODERHS Δ ℓ P c₂ n := by
  unfold oddRpDiagODERHS oddRpDiagODERHSFrom
  dsimp only
  rw [h (n - 1) (by omega)]
  have h2 : (if 2 ≤ n then (diagODER2 (Δ + (n : ℝ) - 2) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 2) ^ 2 - 1)) * c₁ (n - 2) else 0) =
      (if 2 ≤ n then (diagODER2 (Δ + (n : ℝ) - 2) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 2) ^ 2 - 1)) * c₂ (n - 2) else 0) := by
    split_ifs with hlt; · rw [h (n - 2) (by omega)]
    · rfl
  have h3 : (if 3 ≤ n then (-diagODER2 (Δ + (n : ℝ) - 3) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 3) ^ 2 - (Δ + (n : ℝ) - 3) + 2)) * c₁ (n - 3) else 0) =
      (if 3 ≤ n then (-diagODER2 (Δ + (n : ℝ) - 3) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 3) ^ 2 - (Δ + (n : ℝ) - 3) + 2)) * c₂ (n - 3) else 0) := by
    split_ifs with hlt; · rw [h (n - 3) (by omega)]
    · rfl
  have h4 : (if 4 ≤ n then (diagODER4 (Δ + (n : ℝ) - 4) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 4) ^ 2 + (Δ + (n : ℝ) - 4) + 2)) * c₁ (n - 4) else 0) =
      (if 4 ≤ n then (diagODER4 (Δ + (n : ℝ) - 4) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) -
        32 * P * ((Δ + (n : ℝ) - 4) ^ 2 + (Δ + (n : ℝ) - 4) + 2)) * c₂ (n - 4) else 0) := by
    split_ifs with hlt; · rw [h (n - 4) (by omega)]
    · rfl
  have h5 : (if 5 ≤ n then (-diagODER4 (Δ + (n : ℝ) - 5) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 5) ^ 2 - 1)) * c₁ (n - 5) else 0) =
      (if 5 ≤ n then (-diagODER4 (Δ + (n : ℝ) - 5) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * ((Δ + (n : ℝ) - 5) ^ 2 - 1)) * c₂ (n - 5) else 0) := by
    split_ifs with hlt; · rw [h (n - 5) (by omega)]
    · rfl
  have h6 : (if 6 ≤ n then (diagODER6 (Δ + (n : ℝ) - 6) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * (Δ + (n : ℝ) - 6 + 1) ^ 2) * c₁ (n - 6) else 0) =
      (if 6 ≤ n then (diagODER6 (Δ + (n : ℝ) - 6) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) +
        16 * P * (Δ + (n : ℝ) - 6 + 1) ^ 2) * c₂ (n - 6) else 0) := by
    split_ifs with hlt; · rw [h (n - 6) (by omega)]
    · rfl
  have h7 : (if 7 ≤ n then (-diagODER6 (Δ + (n : ℝ) - 7) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)) *
        c₁ (n - 7) else 0) =
      (if 7 ≤ n then (-diagODER6 (Δ + (n : ℝ) - 7) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)) *
        c₂ (n - 7) else 0) := by
    split_ifs with hlt; · rw [h (n - 7) (by omega)]
    · rfl
  rw [h2, h3, h4, h5, h6, h7]

/-- 7-term odd reflection-positive (`P = -δ² / 4`) diagonal radial ODE on `c n = rpCoeff n`. -/
def OddRpDiagODE (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * c n +
      oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) c n = 0

/-- Canonical normalized solution (`c 0 = 1`) of the 7-term odd reflection-positive diagonal ODE. -/
noncomputable def oddRpDiagODECoeff (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let rhs := oddRpDiagODERHSFrom Δ ℓ (-(δ ^ 2 / 4)) (n + 1)
      (oddRpDiagODECoeff Δ ℓ δ n)
      (oddRpDiagODECoeff Δ ℓ δ (n - 1))
      (oddRpDiagODECoeff Δ ℓ δ (n - 2))
      (oddRpDiagODECoeff Δ ℓ δ (n - 3))
      (oddRpDiagODECoeff Δ ℓ δ (n - 4))
      (oddRpDiagODECoeff Δ ℓ δ (n - 5))
      (oddRpDiagODECoeff Δ ℓ δ (n - 6));
    (-rhs) / diagODER0 (Δ + ((n + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)

theorem oddRpDiagODECoeff_succ (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeff Δ ℓ δ (n + 1) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeff Δ ℓ δ) (n + 1) /
        diagODER0 (Δ + ((n + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  unfold oddRpDiagODECoeff oddRpDiagODERHS
  have h1 : n + 1 - 1 = n := by omega
  have h2 : n + 1 - 2 = n - 1 := by omega
  have h3 : n + 1 - 3 = n - 2 := by omega
  have h4 : n + 1 - 4 = n - 3 := by omega
  have h5 : n + 1 - 5 = n - 4 := by omega
  have h6 : n + 1 - 6 = n - 5 := by omega
  have h7 : n + 1 - 7 = n - 6 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- Uniqueness of the 7-term odd reflection-positive diagonal radial ODE: whenever all pivots are
nonzero, `c n = c 0 * oddRpDiagODECoeff Δ ℓ δ n` for every `n : ℕ`. -/
theorem OddRpDiagODE.eq_mul_coeff {Δ : ℝ} {ℓ : ℕ} {δ : ℝ} {c : ℕ → ℝ}
    (hode : OddRpDiagODE Δ ℓ δ c)
    (hpiv : ∀ n : ℕ, 1 ≤ n →
      diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0) :
    ∀ n : ℕ, c n = c 0 * oddRpDiagODECoeff Δ ℓ δ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [oddRpDiagODECoeff]
    | m + 1 =>
      have heq := hode (m + 1) (Nat.succ_pos m)
      have hp := hpiv (m + 1) (Nat.succ_pos m)
      have hcongr : oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) c (m + 1) =
          c 0 * oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeff Δ ℓ δ) (m + 1) := by
        rw [oddRpDiagODERHS_congr (Nat.succ_pos m) (fun j hj => ih j hj), oddRpDiagODERHS_smul]
      rw [hcongr] at heq
      rw [oddRpDiagODECoeff_succ]
      have hmul : diagODER0 (Δ + ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) * c (m + 1) =
          diagODER0 (Δ + ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) *
            (c 0 * (-oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeff Δ ℓ δ) (m + 1) /
              diagODER0 (Δ + ((m + 1 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ))) := by
        field_simp [hp]
        linarith
      exact mul_left_cancel₀ hp hmul

/-- **Exact pole-cancelled odd reflection-positive diagonal ODE sequence**
`u_n(Δ) = (Δ - (ℓ + 1)) * oddRpDiagODECoeff Δ ℓ δ n`, completely regular at `Δ = ℓ + 1`
(no division by `Δ - (ℓ + 1)` anywhere). -/
noncomputable def oddRpDiagODECoeffPole (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) : ℕ → ℝ
  | 0 => Δ - ((ℓ : ℝ) + 1)
  | 1 => -8 * (-(δ ^ 2 / 4)) * (Δ - 1) / (Δ + (ℓ : ℝ))
  | n + 2 =>
    let rhs := oddRpDiagODERHSFrom Δ ℓ (-(δ ^ 2 / 4)) (n + 2)
      (oddRpDiagODECoeffPole Δ ℓ δ (n + 1))
      (oddRpDiagODECoeffPole Δ ℓ δ n)
      (oddRpDiagODECoeffPole Δ ℓ δ (n - 1))
      (oddRpDiagODECoeffPole Δ ℓ δ (n - 2))
      (oddRpDiagODECoeffPole Δ ℓ δ (n - 3))
      (oddRpDiagODECoeffPole Δ ℓ δ (n - 4))
      (oddRpDiagODECoeffPole Δ ℓ δ (n - 5));
    (-rhs) / diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ)

theorem oddRpDiagODECoeffPole_add_two (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (n : ℕ) :
    oddRpDiagODECoeffPole Δ ℓ δ (n + 2) =
      -oddRpDiagODERHS Δ ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPole Δ ℓ δ) (n + 2) /
        diagODER0 (Δ + ((n + 2 : ℕ) : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) := by
  unfold oddRpDiagODECoeffPole oddRpDiagODERHS
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : n + 2 - 2 = n := by omega
  have h3 : n + 2 - 3 = n - 1 := by omega
  have h4 : n + 2 - 4 = n - 2 := by omega
  have h5 : n + 2 - 5 = n - 3 := by omega
  have h6 : n + 2 - 6 = n - 4 := by omega
  have h7 : n + 2 - 7 = n - 5 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- **Exact pole-cancellation identity:** for every spinning odd operator (`ℓ ≥ 1`, `Δ > ℓ + 1`)
and every `n : ℕ`, `oddRpDiagODECoeffPole Δ ℓ δ n = (Δ - (ℓ + 1)) * oddRpDiagODECoeff Δ ℓ δ n`. -/
theorem oddRpDiagODECoeffPole_eq {Δ : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    ∀ n : ℕ, oddRpDiagODECoeffPole Δ ℓ δ n =
      (Δ - ((ℓ : ℝ) + 1)) * oddRpDiagODECoeff Δ ℓ δ n := by
  intro n
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [oddRpDiagODECoeffPole, oddRpDiagODECoeff]
    | 1 =>
      rw [oddRpDiagODECoeff_succ Δ ℓ δ 0]
      simp only [oddRpDiagODECoeffPole, oddRpDiagODERHS, oddRpDiagODERHSFrom,
        Nat.cast_one, add_sub_cancel_right, diagODER0_zero, neg_zero, zero_add]
      have h12 : ¬ (2 ≤ 1) := by decide
      have h13 : ¬ (3 ≤ 1) := by decide
      have h14 : ¬ (4 ≤ 1) := by decide
      have h15 : ¬ (5 ≤ 1) := by decide
      have h16 : ¬ (6 ≤ 1) := by decide
      have h17 : ¬ (7 ≤ 1) := by decide
      simp only [h12, h13, h14, h15, h16, h17, ↓reduceIte, add_zero, Nat.sub_self,
        oddRpDiagODECoeff, mul_one]
      have hden : diagODER0 (Δ + 1) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) =
          2 * (Δ - 1) * (Δ - (ℓ : ℝ) - 1) * (Δ + (ℓ : ℝ)) := by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, diagODER0_eq_pivot]
        push_cast; ring
      rw [hden]
      have hΔm1 : Δ - 1 ≠ 0 := by linarith
      have hΔpℓ : Δ + (ℓ : ℝ) ≠ 0 := by linarith
      have hΔmℓ : Δ - (ℓ : ℝ) - 1 ≠ 0 := by linarith
      have hp1 : 2 * (Δ - 1) * (Δ - (ℓ : ℝ) - 1) * (Δ + (ℓ : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hΔm1) hΔmℓ) hΔpℓ
      field_simp [hΔpℓ, hp1]
      ring
    | m + 2 =>
      rw [oddRpDiagODECoeffPole_add_two, oddRpDiagODECoeff_succ Δ ℓ δ (m + 1)]
      rw [oddRpDiagODERHS_congr (by omega : 1 ≤ m + 2) (fun j hj => ih j hj),
        oddRpDiagODERHS_smul]
      ring

/-- **Arbitrary-order truncation positivity via the even diagonal ODE** (zero resonances!). -/
theorem MixedEvenBlockDataL.pair_nonneg_of_diagODE {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)))
    (α : MixedVecL L) (K : ℕ) (x y : ℝ)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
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
  have hrat : ∀ k : ℕ, B.F.levelSum (2 * k) = B.F.levelSum 0 * evenDiagODECoeff Δ ℓ k :=
    hode.eq_mul_coeff (fun k hk => (evenDiagODEPivot_pos B.hunit hk).ne')
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL α ds de C (Δ + 2 * k) x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : radialPow (Δ + 2 * k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ (2 * k) := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    simp only [hf, hrat k, hpow]
    ring
  rw [hhead_eq]
  have hhead_nn : 0 ≤ B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de C (Δ + 2 * k) x y :=
    mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead
  linarith

/-- **Arbitrary-order truncation positivity via the odd diagonal ODE** (zero resonances!). -/
theorem MixedOddBlockDataL.pair_nonneg_of_diagODE {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n))
    (hpiv : ∀ n : ℕ, 1 ≤ n →
      diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0)
    (α : MixedVecL L) (K : ℕ)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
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
  have hrat : ∀ k : ℕ, B.F.rpCoeff k = B.F.rpCoeff 0 * oddRpDiagODECoeff Δ ℓ (de - ds) k :=
    hode.eq_mul_coeff hpiv
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : radialPow (Δ + k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ k := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
    simp only [hf, hrat k, hpow]
    ring
  rw [hhead_eq]
  have hhead_nn : 0 ≤ B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) :=
    mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead
  linarith

/-- **Pole-cancelled truncation positivity via the odd diagonal ODE** for spinning odd blocks
(`ℓ ≥ 1`, `Δ > ℓ + 1`): positivity of `(Δ - (ℓ + 1))` times the head sum implies `α · B.vec ≥ 0`. -/
theorem MixedOddBlockDataL.pair_nonneg_of_diagODE_pole {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hℓ : 1 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n))
    (α : MixedVecL L) (K : ℕ)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      oddRpDiagODECoeffPole Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k))
    (htail : ∀ k : ℕ, K ≤ k →
      0 ≤ oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k)) :
    0 ≤ mixedPairL α B.vec := by
  have hpiv : ∀ n : ℕ, 1 ≤ n →
      diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 :=
    fun n hn => (oddDiagODEPivot_pos (Or.inr ⟨hℓ, hΔ⟩) hn).ne'
  refine B.pair_nonneg_of_diagODE hode hpiv α K ?_ htail
  have hfac : 0 < Δ - ((ℓ : ℝ) + 1) := by linarith
  have hrew : ∑ k ∈ Finset.range K,
      oddRpDiagODECoeffPole Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) =
      (Δ - ((ℓ : ℝ) + 1)) * ∑ k ∈ Finset.range K,
        oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [oddRpDiagODECoeffPole_eq hℓ hΔ (de - ds) k]
    ring
  rw [hrew] at hhead
  exact nonneg_of_mul_nonneg_right hhead hfac

/-- Unitary 3D `σ`/`ε` mixed-correlator crossing solution at arbitrary odd order `L` whose blocks
satisfy BOTH the 2nd-order Casimir PDE (`MixedCorrelator3DSolutionL`) AND the 4th-order `SO(4, 1)`
diagonal radial ODE (removing all quadratic-Casimir-only resonances across all spins `ℓ ≥ 0`). -/
structure MixedCorrelator3DSolutionODE.{u, v} (L : ℕ) (hL : Odd L) (ds de : ℝ)
    extends MixedCorrelator3DSolutionL.{u, v} L hL ds de where
  /-- Isolated `ε` satisfies the 3-term equal-external diagonal ODE. -/
  heps_ode : EvenDiagODE de 0 (fun k => epsBlock.F.levelSum (2 * k))
  /-- Isolated `σ` satisfies the 7-term odd reflection-positive diagonal ODE. -/
  hsig_ode : OddRpDiagODE ds 0 (de - ds) (fun k => sigBlock.F.rpCoeff k)
  /-- Every `ℤ₂`-even continuum block satisfies the 3-term equal-external diagonal ODE. -/
  hE_ode : ∀ i, EvenDiagODE (ΔE i) (ℓE i) (fun k => (blockE i).F.levelSum (2 * k))
  /-- Every `ℤ₂`-odd continuum block satisfies the 7-term odd reflection-positive diagonal ODE. -/
  hO_ode : ∀ k, OddRpDiagODE (ΔO k) (ℓO k) (de - ds) (fun n => (blockO k).F.rpCoeff n)

/-- Existence predicate for a unitary diagonal-ODE-backed mixed-correlator crossing solution at
order `L`, plugging directly into `isingIslandSysPDE`. -/
def isingMixedODE.{u, v} (L : ℕ) (hL : Odd L) (ds de : ℝ) : Prop :=
  Nonempty (MixedCorrelator3DSolutionODE.{u, v} L hL ds de)

/-- Every diagonal-ODE-backed solution is in particular a `MixedCorrelator3DSolutionL`. -/
theorem isingMixedODE_to_isingMixedL.{u, v} {L : ℕ} {hL : Odd L} {ds de : ℝ}
    (h : isingMixedODE.{u, v} L hL ds de) : isingMixedL.{u, v} L hL ds de :=
  h.elim fun S => ⟨S.toMixedCorrelator3DSolutionL⟩

/-! ### A.1. Derivative-Order Monotonicity (`L₁ ≤ L₂ → isingMixedODE L₂ → isingMixedODE L₁`) -/

private theorem mem_derivKeysOdd_of_le {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) {nm : ℕ × ℕ}
    (hmem : nm ∈ derivKeysOdd L₁) : nm ∈ derivKeysOdd L₂ := by
  unfold derivKeysOdd at hmem ⊢
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq] at hmem ⊢
  obtain ⟨n, hn, m, ⟨hm, hmod⟩, rfl⟩ := hmem
  exact ⟨n, by omega, m, ⟨by omega, hmod⟩, rfl⟩

private theorem mem_derivKeysEven_of_le {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) {nm : ℕ × ℕ}
    (hmem : nm ∈ derivKeysEven L₁) : nm ∈ derivKeysEven L₂ := by
  unfold derivKeysEven at hmem ⊢
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq] at hmem ⊢
  obtain ⟨n, hn, m, ⟨hm, hmod⟩, rfl⟩ := hmem
  exact ⟨n, by omega, m, ⟨by omega, hmod⟩, rfl⟩

private noncomputable def liftOddIdx {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) (j : Fin (nCompL L₁)) :
    Fin (nCompL L₂) :=
  let hmem : (derivKeysOdd L₁).get j ∈ derivKeysOdd L₂ :=
    mem_derivKeysOdd_of_le hle (List.get_mem _ j)
  (List.mem_iff_get.mp hmem).choose

private theorem liftOddIdx_spec {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) (j : Fin (nCompL L₁)) :
    (derivKeysOdd L₂).get (liftOddIdx hle j) = (derivKeysOdd L₁).get j :=
  (List.mem_iff_get.mp (mem_derivKeysOdd_of_le hle (List.get_mem _ j))).choose_spec

private noncomputable def liftEvenIdx {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (j : Fin (nCompL L₁)) : Fin (nCompL L₂) :=
  let j1 := j.cast (derivKeysEven_length_eq_odd hL₁).symm
  let hmem : (derivKeysEven L₁).get j1 ∈ derivKeysEven L₂ :=
    mem_derivKeysEven_of_le hle (List.get_mem _ j1)
  ((List.mem_iff_get.mp hmem).choose).cast (derivKeysEven_length_eq_odd hL₂)

private theorem liftEvenIdx_spec {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (j : Fin (nCompL L₁)) :
    (derivKeysEven L₂).get ((liftEvenIdx hL₁ hL₂ hle j).cast
        (derivKeysEven_length_eq_odd hL₂).symm) =
      (derivKeysEven L₁).get (j.cast (derivKeysEven_length_eq_odd hL₁).symm) := by
  unfold liftEvenIdx
  have hcast : (((List.mem_iff_get.mp (mem_derivKeysEven_of_le hle
      (List.get_mem _ (j.cast (derivKeysEven_length_eq_odd hL₁).symm)))).choose).cast
      (derivKeysEven_length_eq_odd hL₂)).cast (derivKeysEven_length_eq_odd hL₂).symm =
      (List.mem_iff_get.mp (mem_derivKeysEven_of_le hle
      (List.get_mem _ (j.cast (derivKeysEven_length_eq_odd hL₁).symm)))).choose := by
    ext; rfl
  dsimp only
  rw [hcast]
  exact (List.mem_iff_get.mp (mem_derivKeysEven_of_le hle (List.get_mem _ _))).choose_spec

private noncomputable def liftChanIdx {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (e : Fin 5) (j : Fin (nCompL L₁)) : Fin (nCompL L₂) :=
  if e.1 = 4 then liftEvenIdx hL₁ hL₂ hle j else liftOddIdx hle j

private theorem mixedIdentityVecL_lift {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (ds de : ℝ) (e : Fin 5) (j : Fin (nCompL L₁)) :
    mixedIdentityVecL L₁ hL₁ ds de e j =
      mixedIdentityVecL L₂ hL₂ ds de e (liftChanIdx hL₁ hL₂ hle e j) := by
  fin_cases e
  · dsimp only [mixedIdentityVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [mixedIdentityVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · rfl
  · dsimp only [mixedIdentityVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [mixedIdentityVecL, liftChanIdx, evenCrossingVecL]
    rw [ite_eq_left (by decide), liftEvenIdx_spec]

private theorem evenTermVecL_lift {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (ds de C p x y : ℝ) (e : Fin 5) (j : Fin (nCompL L₁)) :
    evenTermVecL L₁ hL₁ ds de C p x y e j =
      evenTermVecL L₂ hL₂ ds de C p x y e (liftChanIdx hL₁ hL₂ hle e j) := by
  fin_cases e
  · dsimp only [evenTermVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [evenTermVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · rfl
  · dsimp only [evenTermVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [evenTermVecL, liftChanIdx, evenCrossingVecL]
    rw [ite_eq_left (by decide), liftEvenIdx_spec]

private theorem oddTermVecL_lift {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    (ds de C s p : ℝ) (e : Fin 5) (j : Fin (nCompL L₁)) :
    oddTermVecL L₁ hL₁ ds de C s p e j =
      oddTermVecL L₂ hL₂ ds de C s p e (liftChanIdx hL₁ hL₂ hle e j) := by
  fin_cases e
  · rfl
  · rfl
  · dsimp only [oddTermVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [oddTermVecL, liftChanIdx, oddCrossingVecL]
    rw [ite_eq_right (by decide), liftOddIdx_spec]
  · dsimp only [oddTermVecL, liftChanIdx, evenCrossingVecL]
    rw [ite_eq_left (by decide), liftEvenIdx_spec]

/-- Restrict an even block from order `L₂` to any smaller odd order `L₁ ≤ L₂`. -/
noncomputable def MixedEvenBlockDataL.restrict {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂)
    (hle : L₁ ≤ L₂) {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockDataL L₂ hL₂ ds de Δ ℓ) :
    MixedEvenBlockDataL L₁ hL₁ ds de Δ ℓ where
  F := B.F
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hc_nonneg := B.hc_nonneg
  hsumm x y e j := by
    have h := B.hsumm x y e (liftChanIdx hL₁ hL₂ hle e j)
    refine h.congr fun k => ?_
    rw [evenTermVecL_lift hL₁ hL₂ hle]

/-- Restrict an odd block from order `L₂` to any smaller odd order `L₁ ≤ L₂`. -/
noncomputable def MixedOddBlockDataL.restrict {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂)
    (hle : L₁ ≤ L₂) {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L₂ hL₂ ds de Δ ℓ) :
    MixedOddBlockDataL L₁ hL₁ ds de Δ ℓ where
  F := B.F
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hc_nonneg := B.hc_nonneg
  hsumm e j := by
    have h := B.hsumm e (liftChanIdx hL₁ hL₂ hle e j)
    refine h.congr fun k => ?_
    rw [oddTermVecL_lift hL₁ hL₂ hle]

private theorem MixedEvenBlockDataL.restrict_vec {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂)
    (hle : L₁ ≤ L₂) {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockDataL L₂ hL₂ ds de Δ ℓ)
    (x y : ℝ) (e : Fin 5) (j : Fin (nCompL L₁)) :
    (B.restrict hL₁ hL₂ hle).vec x y e j = B.vec x y e (liftChanIdx hL₁ hL₂ hle e j) := by
  unfold MixedEvenBlockDataL.vec MixedEvenBlockDataL.restrict
  refine tsum_congr fun k => ?_
  rw [evenTermVecL_lift hL₁ hL₂ hle]

private theorem MixedOddBlockDataL.restrict_vec {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂)
    (hle : L₁ ≤ L₂) {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L₂ hL₂ ds de Δ ℓ)
    (e : Fin 5) (j : Fin (nCompL L₁)) :
    (B.restrict hL₁ hL₂ hle).vec e j = B.vec e (liftChanIdx hL₁ hL₂ hle e j) := by
  unfold MixedOddBlockDataL.vec MixedOddBlockDataL.restrict
  refine tsum_congr fun k => ?_
  rw [oddTermVecL_lift hL₁ hL₂ hle]

/-- Restrict a `MixedCorrelator3DSolutionL` from order `L₂` to any smaller odd order `L₁ ≤ L₂`. -/
noncomputable def MixedCorrelator3DSolutionL.restrict.{u, v} {L₁ L₂ : ℕ}
    (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂) {ds de : ℝ}
    (S : MixedCorrelator3DSolutionL.{u, v} L₂ hL₂ ds de) :
    MixedCorrelator3DSolutionL.{u, v} L₁ hL₁ ds de where
  ιE := S.ιE
  ιO := S.ιO
  ΔE := S.ΔE
  ℓE := S.ℓE
  blockE i := (S.blockE i).restrict hL₁ hL₂ hle
  lamSS := S.lamSS
  lamEE := S.lamEE
  gapE := S.gapE
  ΔO := S.ΔO
  ℓO := S.ℓO
  blockO k := (S.blockO k).restrict hL₁ hL₂ hle
  pO := S.pO
  hpO := S.hpO
  gapO := S.gapO
  epsBlock := S.epsBlock.restrict hL₁ hL₂ hle
  heps_norm := S.heps_norm
  lamSSE := S.lamSSE
  lamEEE := S.lamEEE
  sigBlock := S.sigBlock.restrict hL₁ hL₂ hle
  hsig_norm := S.hsig_norm
  hsummE e j := by
    refine (S.hsummE e (liftChanIdx hL₁ hL₂ hle e j)).congr fun i => ?_
    exact ((S.blockE i).restrict_vec hL₁ hL₂ hle _ _ e j).symm
  hsummO e j := by
    refine (S.hsummO e (liftChanIdx hL₁ hL₂ hle e j)).congr fun k => ?_
    rw [(S.blockO k).restrict_vec hL₁ hL₂ hle e j]
  hcross e j := by
    have h := S.hcross e (liftChanIdx hL₁ hL₂ hle e j)
    rw [mixedIdentityVecL_lift hL₁ hL₂ hle ds de e j,
      S.epsBlock.restrict_vec hL₁ hL₂ hle _ _ e j,
      S.sigBlock.restrict_vec hL₁ hL₂ hle e j]
    have hE : (∑' i, ((S.blockE i).restrict hL₁ hL₂ hle).vec (S.lamSS i) (S.lamEE i) e j) =
        ∑' i, (S.blockE i).vec (S.lamSS i) (S.lamEE i) e (liftChanIdx hL₁ hL₂ hle e j) :=
      tsum_congr fun i => (S.blockE i).restrict_vec hL₁ hL₂ hle _ _ e j
    have hO : (∑' k, S.pO k * ((S.blockO k).restrict hL₁ hL₂ hle).vec e j) =
        ∑' k, S.pO k * (S.blockO k).vec e (liftChanIdx hL₁ hL₂ hle e j) :=
      tsum_congr fun k => by rw [(S.blockO k).restrict_vec hL₁ hL₂ hle e j]
    rw [hE, hO]
    exact h

/-- **Derivative-order monotonicity for `isingMixedL`:** any higher-order solution yields a
lower-order solution, so a low-`Λ` certificate excludes `isingMixedL L_big`. -/
theorem isingMixedL_mono.{u, v} {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    {ds de : ℝ} (h : isingMixedL.{u, v} L₂ hL₂ ds de) : isingMixedL.{u, v} L₁ hL₁ ds de :=
  h.elim fun S => ⟨S.restrict hL₁ hL₂ hle⟩

/-- **Derivative-order monotonicity for `isingMixedODE`:** lets a single slab cover for
`isingMixedODE 15` freely mix low-`Λ` (`Λ = 3, 5, 7, 9, 11`) and `Λ = 15` certificates. -/
theorem isingMixedODE_mono.{u, v} {L₁ L₂ : ℕ} (hL₁ : Odd L₁) (hL₂ : Odd L₂) (hle : L₁ ≤ L₂)
    {ds de : ℝ} (h : isingMixedODE.{u, v} L₂ hL₂ ds de) : isingMixedODE.{u, v} L₁ hL₁ ds de :=
  h.elim fun S =>
    ⟨{ toMixedCorrelator3DSolutionL := S.toMixedCorrelator3DSolutionL.restrict hL₁ hL₂ hle
       heps_ode := S.heps_ode
       hsig_ode := S.hsig_ode
       hE_ode := S.hE_ode
       hO_ode := S.hO_ode }⟩

/-- Embed a single-correlator `⟨σσσσ⟩` functional `α₀` into channel `0` of `MixedVecL L`. -/
def embedSingleVecL {L : ℕ} (α₀ : Fin (nCompL L) → ℝ) : MixedVecL L
  | ⟨0, _⟩ => α₀
  | ⟨_ + 1, _⟩ => fun _ => 0

/-- Single-correlator pairing `α₀ · F_-[G](ds)` equals channel-0 pairing of `embedSingleVecL α₀`. -/
theorem oddPsiL_embedSingleVecL {L : ℕ} (hL : Odd L) (α₀ : Fin (nCompL L) → ℝ)
    (ds de C s p : ℝ) :
    oddPsiL hL (embedSingleVecL α₀) ds de C s p = 0 := by
  unfold oddPsiL mixedPairL oddTermVecL embedSingleVecL
  simp [Fin.sum_univ_five]

/-- Embedded single-correlator functional annihilates every odd term vector. -/
theorem mixedPairL_embedSingleVecL_oddTermVecL {L : ℕ} (hL : Odd L) (α₀ : Fin (nCompL L) → ℝ)
    (ds de C s p : ℝ) :
    mixedPairL (embedSingleVecL α₀) (oddTermVecL L hL ds de C s p) = 0 :=
  oddPsiL_embedSingleVecL hL α₀ ds de C s p

/-- Channel-0 even quadratic form for an embedded single-correlator functional is pure `x²` times
the `⟨σσσσ⟩` functional evaluation (independent of `de` and `y`!). -/
theorem evenQuadL_embedSingleVecL {L : ℕ} (hL : Odd L) (α₀ : Fin (nCompL L) → ℝ)
    (ds de C p x y : ℝ) :
    evenQuadL hL (embedSingleVecL α₀) ds de C p x y =
      x ^ 2 * ∑ j : Fin (nCompL L), α₀ j *
        oddCrossingVecL L ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p)) j := by
  unfold evenQuadL mixedPairL evenTermVecL embedSingleVecL
  simp [Fin.sum_univ_five, Finset.mul_sum, mul_left_comm]

/-- **Single-correlator vertical-strip exclusion for `isingMixedODE`:** a single `⟨σσσσ⟩`
functional `α₀` (at any odd `L`) that is positive on `V_id(ds)` for `ds ∈ [sLo, sHi]`, nonnegative
on every even scalar with `Δ ≥ eCut`, and nonnegative on every spinning even block (`ℓ ≥ 2`,
`Δ ≥ ℓ + 1`) excludes `isingMixedODE L hL ds de` on the ENTIRE vertical strip
`[sLo, sHi] × [eCut, ∞)`! -/
theorem not_isingMixedODE_of_singleCorrelator.{u, v} {L : ℕ} {hL : Odd L}
    {sLo sHi eCut ds de : ℝ} (α₀ : Fin (nCompL L) → ℝ)
    (hid : ∀ s, sLo ≤ s → s ≤ sHi →
      0 < ∑ j : Fin (nCompL L), α₀ j * oddCrossingVecL L s unitTaylor j)
    (hscalar : ∀ s, sLo ≤ s → s ≤ sHi → ∀ Δ, eCut ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL s de Δ 0),
        EvenDiagODE Δ 0 (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (embedSingleVecL α₀) (B.vec x y))
    (hspin : ∀ s, sLo ≤ s → s ≤ sHi → ∀ (Δ : ℝ) (ℓ : ℕ), 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL s de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (embedSingleVecL α₀) (B.vec x y))
    (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eCut ≤ de) (he3 : eCut ≤ 3) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  rintro ⟨S⟩
  set α := embedSingleVecL α₀
  refine S.toMixedCorrelator3DSolutionL.exclusion α ?_ ?_ ?_ ?_
  · unfold mixedPairL mixedIdentityVecL α embedSingleVecL
    simpa [Fin.sum_univ_five] using hid ds hs0 hs1
  · intro x y
    have hsig : mixedPairL α S.sigBlock.vec = 0 := by
      obtain ⟨_, heq⟩ := mixedPairL_tsum α
        (fun k => S.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
        (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
        S.sigBlock.hsumm
      rw [show mixedPairL α S.sigBlock.vec = _ from heq]
      simp [α, mixedPairL_embedSingleVecL_oddTermVecL]
    rw [hsig, mul_zero, add_zero]
    exact hscalar ds hs0 hs1 de he0 S.epsBlock S.heps_ode x y
  · intro i x y
    rcases (S.blockE i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, hev, hΔ⟩
    · have hgap : 3 ≤ S.ΔE i := S.gapE i hℓ0
      have hres : ∀ (ℓ : ℕ) (h : ℓ = 0) (B : MixedEvenBlockDataL L hL ds de (S.ΔE i) ℓ),
          EvenDiagODE (S.ΔE i) ℓ (fun k => B.F.levelSum (2 * k)) →
          0 ≤ mixedPairL α (B.vec x y) := by
        rintro _ rfl B hode
        exact hscalar ds hs0 hs1 (S.ΔE i) (he3.trans hgap) B hode x y
      exact hres (S.ℓE i) hℓ0 (S.blockE i) (S.hE_ode i)
    · exact hspin ds hs0 hs1 (S.ΔE i) (S.ℓE i) hℓ2 hev hΔ (S.blockE i) (S.hE_ode i) x y
  · intro k
    obtain ⟨_, heq⟩ := mixedPairL_tsum α
      (fun n => (S.blockO k).F.rpCoeff n * radialPow (S.ΔO k + n) 0)
      (fun n => oddTermVecL L hL ds de (casimir3d (S.ΔO k) (S.ℓO k))
        ((-1) ^ (S.ℓO k + n)) (S.ΔO k + n))
      (S.blockO k).hsumm
    rw [show mixedPairL α (S.blockO k).vec = _ from heq]
    simp [α, mixedPairL_embedSingleVecL_oddTermVecL]

end DiagODERec

/-! ## B. Pure-`Nat` Sign-Split `SInterval` & `TM2` Kernel-Fast Arithmetic -/

section FastNatSInterval

/-- Pure-`Nat` integer minimum (avoids Mathlib `LinearOrder ℤ` typeclass overhead in kernel). -/
def intMinF (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => if Nat.ble x y then Int.ofNat x else Int.ofNat y
  | Int.negSucc x, Int.negSucc y => if Nat.ble x y then Int.negSucc y else Int.negSucc x
  | Int.negSucc x, Int.ofNat _ => Int.negSucc x
  | Int.ofNat _, Int.negSucc y => Int.negSucc y

/-- Pure-`Nat` integer maximum (avoids Mathlib `LinearOrder ℤ` typeclass overhead in kernel). -/
def intMaxF (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => if Nat.ble x y then Int.ofNat y else Int.ofNat x
  | Int.negSucc x, Int.negSucc y => if Nat.ble x y then Int.negSucc x else Int.negSucc y
  | Int.negSucc _, Int.ofNat y => Int.ofNat y
  | Int.ofNat x, Int.negSucc _ => Int.ofNat x

private theorem nat_gt_of_ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  by_contra hle
  have hxy : x ≤ y := Nat.le_of_not_lt hle
  rw [Nat.ble_eq_true_of_le hxy] at h
  cases h

private theorem int_negSucc_lt_ofNat (x y : ℕ) : Int.negSucc x < Int.ofNat y := by
  have h : ((Int.negSucc x : ℤ) : ℝ) < ((Int.ofNat y : ℤ) : ℝ) := by
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) y]
  exact_mod_cast h

private theorem int_negSucc_le_ofNat (x y : ℕ) : Int.negSucc x ≤ Int.ofNat y :=
  (int_negSucc_lt_ofNat x y).le

private theorem int_negSucc_le_negSucc {x y : ℕ} (h : y ≤ x) :
    Int.negSucc x ≤ Int.negSucc y := by
  have hR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
  have h' : ((Int.negSucc x : ℤ) : ℝ) ≤ ((Int.negSucc y : ℤ) : ℝ) := by
    simp only [Int.cast_negSucc]; push_cast; linarith
  exact_mod_cast h'

theorem intMinF_eq_min (a b : ℤ) : intMinF a b = min a b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      simp only [intMinF]
      cases h : Nat.ble x y
      · have hlt := nat_gt_of_ble_false h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_right (Int.ofNat_le.mpr hlt.le)).symm
      · have hle := Nat.le_of_ble_eq_true h
        simp only [↓reduceIte]
        exact (min_eq_left (Int.ofNat_le.mpr hle)).symm
    | negSucc y =>
      simp only [intMinF]
      exact (min_eq_right (int_negSucc_le_ofNat y x)).symm
  | negSucc x =>
    cases b with
    | ofNat y =>
      simp only [intMinF]
      exact (min_eq_left (int_negSucc_le_ofNat x y)).symm
    | negSucc y =>
      simp only [intMinF]
      cases h : Nat.ble x y
      · have hlt := nat_gt_of_ble_false h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_left (int_negSucc_le_negSucc hlt.le)).symm
      · have hle := Nat.le_of_ble_eq_true h
        simp only [↓reduceIte]
        exact (min_eq_right (int_negSucc_le_negSucc hle)).symm

theorem intMaxF_eq_max (a b : ℤ) : intMaxF a b = max a b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      simp only [intMaxF]
      cases h : Nat.ble x y
      · have hlt := nat_gt_of_ble_false h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (max_eq_left (Int.ofNat_le.mpr hlt.le)).symm
      · have hle := Nat.le_of_ble_eq_true h
        simp only [↓reduceIte]
        exact (max_eq_right (Int.ofNat_le.mpr hle)).symm
    | negSucc y =>
      simp only [intMaxF]
      exact (max_eq_left (int_negSucc_le_ofNat y x)).symm
  | negSucc x =>
    cases b with
    | ofNat y =>
      simp only [intMaxF]
      exact (max_eq_right (int_negSucc_le_ofNat x y)).symm
    | negSucc y =>
      simp only [intMaxF]
      cases h : Nat.ble x y
      · have hlt := nat_gt_of_ble_false h
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (max_eq_right (int_negSucc_le_negSucc hlt.le)).symm
      · have hle := Nat.le_of_ble_eq_true h
        simp only [↓reduceIte]
        exact (max_eq_left (int_negSucc_le_negSucc hle)).symm

/-- Pure-`Nat` Euclidean floor `⌊z / S⌋` for `S > 0`. -/
def floorDivF (S : ℕ) : ℤ → ℤ
  | Int.ofNat n => Int.ofNat (Nat.div n S)
  | Int.negSucc n => Int.negSucc (Nat.div n S)

/-- Pure-`Nat` Euclidean ceiling `⌈z / S⌉` for `S > 0`. -/
def ceilDivF (S : ℕ) : ℤ → ℤ
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => Int.ofNat (Nat.add (Nat.div n S) 1)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.add n 1) S)

theorem floorDivF_le_div {S : ℕ} (hS : 0 < S) (z : ℤ) :
    ((floorDivF S z : ℤ) : ℝ) ≤ (z : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [le_div_iff₀ hSR]
  cases z with
  | ofNat n =>
    simp only [floorDivF, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact_mod_cast Nat.div_mul_le_self n S
  | negSucc n =>
    simp only [floorDivF, Int.cast_negSucc]
    have hlt : n + 1 ≤ (Nat.div n S + 1) * S := by
      have h1 := Nat.div_add_mod n S
      have h2 := Nat.mod_lt n hS
      have h3 : (n / S + 1) * S = S * (n / S) + S := by ring
      have h4 : Nat.div n S = n / S := rfl
      rw [h4, h3]; omega
    have hR : ((n + 1 : ℕ) : ℝ) ≤ (((Nat.div n S + 1) * S : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hR ⊢
    linarith

theorem div_le_ceilDivF {S : ℕ} (hS : 0 < S) (z : ℤ) :
    (z : ℝ) / (S : ℝ) ≤ ((ceilDivF S z : ℤ) : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [div_le_iff₀ hSR]
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [ceilDivF]
    | succ m =>
      simp only [ceilDivF, Nat.add_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hlt : m + 1 ≤ (Nat.div m S + 1) * S := by
        have h1 := Nat.div_add_mod m S
        have h2 := Nat.mod_lt m hS
        have h3 : (m / S + 1) * S = S * (m / S) + S := by ring
        have h4 : Nat.div m S = m / S := rfl
        rw [h4, h3]; omega
      exact_mod_cast hlt
  | negSucc n =>
    simp only [ceilDivF, Nat.add_eq, Int.cast_negSucc, Int.negOfNat_eq, Int.cast_neg,
      Int.ofNat_eq_natCast, Int.cast_natCast]
    have hmul : Nat.div (n + 1) S * S ≤ n + 1 := Nat.div_mul_le_self (n + 1) S
    have hR : ((Nat.div (n + 1) S * S : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hR ⊢
    linarith

/-- General mixed-sign fallback for outward-rounded interval multiplication at scale `S`. -/
def SInterval.mulF_fallback (S : ℕ) (I J : SInterval) : SInterval :=
  forceInt (I.lo * J.lo) fun p1 =>
  forceInt (I.lo * J.hi) fun p2 =>
  forceInt (I.hi * J.lo) fun p3 =>
  forceInt (I.hi * J.hi) fun p4 =>
    ⟨floorDivF S (intMinF (intMinF p1 p2) (intMinF p3 p4)),
     ceilDivF S (intMaxF (intMaxF p1 p2) (intMaxF p3 p4))⟩

/-- Helper for `SInterval.mulF` when `I = [al, ah]` with `al, ah ≥ 0` and `(al, ah) ≠ (0, 0)`. -/
def SInterval.mulF_pos (S : ℕ) (I J : SInterval) (al ah : ℕ) : SInterval :=
  match J.lo with
  | Int.ofNat cl =>
    match J.hi with
    | Int.ofNat ch =>
      if cl == 0 && ch == 0 then SInterval.zero
      else
        let lo := Int.ofNat (Nat.div (Nat.mul al cl) S)
        let hi := match Nat.mul ah ch with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
        ⟨lo, hi⟩
    | Int.negSucc _ => SInterval.mulF_fallback S I J
  | Int.negSucc cl =>
    match J.hi with
    | Int.negSucc ch =>
      let lo := match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S)
      let hi := Int.negOfNat (Nat.div (Nat.mul al (Nat.add ch 1)) S)
      ⟨lo, hi⟩
    | Int.ofNat ch =>
      let lo := match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S)
      let hi := match Nat.mul ah ch with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
      ⟨lo, hi⟩

/-- Helper for `SInterval.mulF` when `I = [-(al+1), -(ah+1)]` (strictly negative). -/
def SInterval.mulF_neg (S : ℕ) (I J : SInterval) (al ah : ℕ) : SInterval :=
  match J.lo with
  | Int.ofNat cl =>
    match J.hi with
    | Int.ofNat ch =>
      if cl == 0 && ch == 0 then SInterval.zero
      else
        let lo := match Nat.mul (Nat.add al 1) ch with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n S)
        let hi := Int.negOfNat (Nat.div (Nat.mul (Nat.add ah 1) cl) S)
        ⟨lo, hi⟩
    | Int.negSucc _ => SInterval.mulF_fallback S I J
  | Int.negSucc cl =>
    match J.hi with
    | Int.negSucc ch =>
      let lo := Int.ofNat (Nat.div (Nat.mul (Nat.add ah 1) (Nat.add ch 1)) S)
      let hi := match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
      ⟨lo, hi⟩
    | Int.ofNat ch =>
      let lo := match Nat.mul (Nat.add al 1) ch with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S)
      let hi := match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
      ⟨lo, hi⟩

/-- Helper for `SInterval.mulF` when `I = [-(al+1), ah]` (straddles zero, e.g. `.rem`). -/
def SInterval.mulF_mix (S : ℕ) (I J : SInterval) (al ah : ℕ) : SInterval :=
  match J.lo with
  | Int.ofNat cl =>
    match J.hi with
    | Int.ofNat ch =>
      if cl == 0 && ch == 0 then SInterval.zero
      else
        let lo := match Nat.mul (Nat.add al 1) ch with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n S)
        let hi := match Nat.mul ah ch with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
        ⟨lo, hi⟩
    | Int.negSucc _ => SInterval.mulF_fallback S I J
  | Int.negSucc cl =>
    match J.hi with
    | Int.negSucc _ =>
      let lo := match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S)
      let hi := match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
      ⟨lo, hi⟩
    | Int.ofNat ch =>
      forceNat (Nat.mul (Nat.add al 1) ch) fun m1 =>
      forceNat (Nat.mul ah (Nat.add cl 1)) fun m2 =>
      forceNat (Nat.mul (Nat.add al 1) (Nat.add cl 1)) fun p1 =>
      forceNat (Nat.mul ah ch) fun p2 =>
        let m := if Nat.ble m1 m2 then m2 else m1
        let p := if Nat.ble p1 p2 then p2 else p1
        let lo := match m with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n S)
        let hi := match p with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)
        ⟨lo, hi⟩

/-- Pure-`Nat` sign-split outward-rounded interval multiplication at scale `S`.
Handles all 9 valid sign quadrants (including straddling-zero `.rem` intervals) in pure `Nat`
arithmetic with strict input forcing and zero-interval short-circuiting. -/
def SInterval.mulF (S : ℕ) (I J : SInterval) : SInterval :=
  I.strict fun I =>
  match I.lo with
  | Int.ofNat al =>
    match I.hi with
    | Int.ofNat ah =>
      if al == 0 && ah == 0 then SInterval.zero
      else J.strict fun J => SInterval.mulF_pos S I J al ah
    | Int.negSucc _ => SInterval.mulF_fallback S I J
  | Int.negSucc al =>
    match I.hi with
    | Int.negSucc ah => J.strict fun J => SInterval.mulF_neg S I J al ah
    | Int.ofNat ah => J.strict fun J => SInterval.mulF_mix S I J al ah

private theorem SInterval.mem_mulF_fallback {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) :
    (SInterval.mulF_fallback S I J).Mem S (x * y) := by
  unfold SInterval.mulF_fallback
  simp only [forceInt_eq]
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set p1 := I.lo * J.lo
  set p2 := I.lo * J.hi
  set p3 := I.hi * J.lo
  set p4 := I.hi * J.hi
  have hx' : (I.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hx.1, (le_div_iff₀ hSR).mp hx.2⟩
  have hy' : (J.lo : ℝ) ≤ y * (S : ℝ) ∧ y * (S : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hy.1, (le_div_iff₀ hSR).mp hy.2⟩
  have hmin : ((min (min p1 p2) (min p3 p4) : ℤ) : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := by
    have h1 : min (min (p1 : ℝ) (p2 : ℝ)) (min (p3 : ℝ) (p4 : ℝ)) ≤
        (x * (S : ℝ)) * (y * (S : ℝ)) := by
      have hm1 : min (p1 : ℝ) (p2 : ℝ) ≤ (I.lo : ℝ) * (y * (S : ℝ)) := by
        by_cases hI : (0 : ℝ) ≤ (I.lo : ℝ)
        · exact (min_le_left _ _).trans (by simp only [p1, Int.cast_mul]; nlinarith [hy'.1])
        · exact (min_le_right _ _).trans (by simp only [p2, Int.cast_mul]; nlinarith [hy'.2])
      have hm2 : min (p3 : ℝ) (p4 : ℝ) ≤ (I.hi : ℝ) * (y * (S : ℝ)) := by
        by_cases hI : (0 : ℝ) ≤ (I.hi : ℝ)
        · exact (min_le_left _ _).trans (by simp only [p3, Int.cast_mul]; nlinarith [hy'.1])
        · exact (min_le_right _ _).trans (by simp only [p4, Int.cast_mul]; nlinarith [hy'.2])
      by_cases hy0 : (0 : ℝ) ≤ y * (S : ℝ)
      · exact (min_le_left _ _).trans (hm1.trans (by nlinarith [hx'.1]))
      · exact (min_le_right _ _).trans (hm2.trans (by nlinarith [hx'.2]))
    rw [Int.cast_min, Int.cast_min, Int.cast_min]
    exact h1
  have hmax : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ ((max (max p1 p2) (max p3 p4) : ℤ) : ℝ) := by
    have h1 : (x * (S : ℝ)) * (y * (S : ℝ)) ≤
        max (max (p1 : ℝ) (p2 : ℝ)) (max (p3 : ℝ) (p4 : ℝ)) := by
      have hm1 : (I.lo : ℝ) * (y * (S : ℝ)) ≤ max (p1 : ℝ) (p2 : ℝ) := by
        by_cases hI : (0 : ℝ) ≤ (I.lo : ℝ)
        · exact (by simp only [p2, Int.cast_mul]; nlinarith [hy'.2] : _ ≤ (p2 : ℝ)).trans
            (le_max_right _ _)
        · exact (by simp only [p1, Int.cast_mul]; nlinarith [hy'.1] : _ ≤ (p1 : ℝ)).trans
            (le_max_left _ _)
      have hm2 : (I.hi : ℝ) * (y * (S : ℝ)) ≤ max (p3 : ℝ) (p4 : ℝ) := by
        by_cases hI : (0 : ℝ) ≤ (I.hi : ℝ)
        · exact (by simp only [p4, Int.cast_mul]; nlinarith [hy'.2] : _ ≤ (p4 : ℝ)).trans
            (le_max_right _ _)
        · exact (by simp only [p3, Int.cast_mul]; nlinarith [hy'.1] : _ ≤ (p3 : ℝ)).trans
            (le_max_left _ _)
      by_cases hy0 : (0 : ℝ) ≤ y * (S : ℝ)
      · exact (by nlinarith [hx'.2] : _ ≤ (I.hi : ℝ) * (y * (S : ℝ))).trans
          (hm2.trans (le_max_right _ _))
      · exact (by nlinarith [hx'.1] : _ ≤ (I.lo : ℝ) * (y * (S : ℝ))).trans
          (hm1.trans (le_max_left _ _))
    rw [Int.cast_max, Int.cast_max, Int.cast_max]
    exact h1
  rw [intMinF_eq_min, intMinF_eq_min, intMinF_eq_min,
    intMaxF_eq_max, intMaxF_eq_max, intMaxF_eq_max]
  constructor
  · have hfl := floorDivF_le_div hS (min (min p1 p2) (min p3 p4))
    have hdiv : ((min (min p1 p2) (min p3 p4) : ℤ) : ℝ) / (S : ℝ) ≤ x * y * (S : ℝ) := by
      rw [div_le_iff₀ hSR]; linarith
    rw [div_le_iff₀ hSR]; linarith
  · have hcl := div_le_ceilDivF hS (max (max p1 p2) (max p3 p4))
    have hdiv : x * y * (S : ℝ) ≤ ((max (max p1 p2) (max p3 p4) : ℤ) : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ hSR]; linarith
    rw [le_div_iff₀ hSR]; linarith

private theorem negNat_floorDiv_eq (S m : ℕ) :
    (match m with
      | 0 => (0 : ℤ)
      | n + 1 => Int.negSucc (Nat.div n S)) = floorDivF S (-(Int.ofNat m)) := by
  cases m with
  | zero =>
    have h0 : Nat.div 0 S = 0 := Nat.zero_div S
    change (0 : ℤ) = Int.ofNat (Nat.div 0 S)
    rw [h0]; rfl
  | succ n => rfl

private theorem negNat_ceilDiv_eq (S m : ℕ) :
    Int.negOfNat (Nat.div m S) = ceilDivF S (-(Int.ofNat m)) := by
  cases m with
  | zero =>
    have h0 : Nat.div 0 S = 0 := Nat.zero_div S
    change Int.negOfNat (Nat.div 0 S) = 0
    rw [h0]; rfl
  | succ n => rfl

private theorem posNat_ceilDiv_eq (S m : ℕ) :
    (match m with
      | 0 => (0 : ℤ)
      | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1)) = ceilDivF S (Int.ofNat m) := by
  cases m <;> rfl

private theorem SInterval.mem_mulF_of_bounds {S : ℕ} (hS : 0 < S) {lo hi : ℤ} {x y : ℝ}
    (hlo : (lo : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)))
    (hhi : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (hi : ℝ)) :
    (SInterval.mk (floorDivF S lo) (ceilDivF S hi)).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  constructor
  · have hfl := floorDivF_le_div hS lo
    have hdiv : (lo : ℝ) / (S : ℝ) ≤ x * y * (S : ℝ) := by rw [div_le_iff₀ hSR]; linarith
    rw [div_le_iff₀ hSR]; linarith
  · have hcl := div_le_ceilDivF hS hi
    have hdiv : x * y * (S : ℝ) ≤ (hi : ℝ) / (S : ℝ) := by rw [le_div_iff₀ hSR]; linarith
    rw [le_div_iff₀ hSR]; linarith

private theorem SInterval.mem_mulF_zero_left {S : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.ofNat 0) (Int.ofNat 0)).Mem S x) :
    SInterval.zero.Mem S (x * y) := by
  have h1 := hx.1; have h2 := hx.2
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at h1 h2
  have hx0 : x = 0 := le_antisymm h2 h1
  rw [hx0, zero_mul]
  exact SInterval.mem_zero S

private theorem SInterval.mem_mulF_zero_right {S : ℕ} {x y : ℝ}
    (hy : (SInterval.mk (Int.ofNat 0) (Int.ofNat 0)).Mem S y) :
    SInterval.zero.Mem S (x * y) := by
  rw [mul_comm]; exact SInterval.mem_mulF_zero_left hy

private theorem SInterval.mem_mulF_pp {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.ofNat al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.ofNat cl) (Int.ofNat ch)).Mem S y) :
    (SInterval.mk (Int.ofNat (Nat.div (Nat.mul al cl) S))
      (match Nat.mul ah ch with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : (al : ℝ) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa using this
  have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa using this
  have hy1 : (cl : ℝ) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa using this
  have hy2 : y * (S : ℝ) ≤ (ch : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa using this
  rw [posNat_ceilDiv_eq]
  change (SInterval.mk (floorDivF S (Int.ofNat (Nat.mul al cl)))
    (ceilDivF S (Int.ofNat (Nat.mul ah ch)))).Mem S (x * y)
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) cl]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) cl]

private theorem SInterval.mem_mulF_pn {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.ofNat al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.negSucc ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (Int.negOfNat (Nat.div (Nat.mul al (Nat.add ch 1)) S))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : (al : ℝ) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa using this
  have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa using this
  have hy1 : -((cl : ℝ) + 1) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa [Int.cast_negSucc] using this
  have hy2 : y * (S : ℝ) ≤ -((ch : ℝ) + 1) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa [Int.cast_negSucc] using this
  rw [negNat_floorDiv_eq, negNat_ceilDiv_eq]
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_pm {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.ofNat al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.ofNat ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (match Nat.mul ah ch with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : (al : ℝ) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa using this
  have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa using this
  have hy1 : -((cl : ℝ) + 1) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa [Int.cast_negSucc] using this
  have hy2 : y * (S : ℝ) ≤ (ch : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa using this
  rw [negNat_floorDiv_eq, posNat_ceilDiv_eq]
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast
    by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_np {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.negSucc ah)).Mem S x)
    (hy : (SInterval.mk (Int.ofNat cl) (Int.ofNat ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul (Nat.add al 1) ch with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (Int.negOfNat (Nat.div (Nat.mul (Nat.add ah 1) cl) S))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa [Int.cast_negSucc] using this
  have hx2 : x * (S : ℝ) ≤ -((ah : ℝ) + 1) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa [Int.cast_negSucc] using this
  have hy1 : (cl : ℝ) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa using this
  have hy2 : y * (S : ℝ) ≤ (ch : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa using this
  rw [negNat_floorDiv_eq, negNat_ceilDiv_eq]
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_nn {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.negSucc ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.negSucc ch)).Mem S y) :
    (SInterval.mk (Int.ofNat (Nat.div (Nat.mul (Nat.add ah 1) (Nat.add ch 1)) S))
      (match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa [Int.cast_negSucc] using this
  have hx2 : x * (S : ℝ) ≤ -((ah : ℝ) + 1) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa [Int.cast_negSucc] using this
  have hy1 : -((cl : ℝ) + 1) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa [Int.cast_negSucc] using this
  have hy2 : y * (S : ℝ) ≤ -((ch : ℝ) + 1) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa [Int.cast_negSucc] using this
  rw [posNat_ceilDiv_eq]
  change (SInterval.mk (floorDivF S (Int.ofNat (Nat.mul (Nat.add ah 1) (Nat.add ch 1))))
    (ceilDivF S (Int.ofNat (Nat.mul (Nat.add al 1) (Nat.add cl 1))))).Mem S (x * y)
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
      Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_nm {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.negSucc ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.ofNat ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul (Nat.add al 1) ch with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa [Int.cast_negSucc] using this
  have hx2 : x * (S : ℝ) ≤ -((ah : ℝ) + 1) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa [Int.cast_negSucc] using this
  have hy1 : -((cl : ℝ) + 1) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa [Int.cast_negSucc] using this
  have hy2 : y * (S : ℝ) ≤ (ch : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa using this
  rw [negNat_floorDiv_eq, posNat_ceilDiv_eq]
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast
    by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_mp {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.ofNat cl) (Int.ofNat ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul (Nat.add al 1) ch with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (match Nat.mul ah ch with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have h := SInterval.mem_mulF_pm hS hy hx
  rw [mul_comm] at h
  simp only [Nat.mul_eq] at h ⊢
  rw [Nat.mul_comm ch (Nat.add al 1), Nat.mul_comm ch ah] at h
  exact h

private theorem SInterval.mem_mulF_mn {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.negSucc ch)).Mem S y) :
    (SInterval.mk
      (match Nat.mul ah (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.negSucc (Nat.div n S))
      (match Nat.mul (Nat.add al 1) (Nat.add cl 1) with
        | 0 => 0
        | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  have h := SInterval.mem_mulF_nm hS hy hx
  rw [mul_comm] at h
  simp only [Nat.mul_eq] at h ⊢
  rw [Nat.mul_comm (Nat.add cl 1) ah, Nat.mul_comm (Nat.add cl 1) (Nat.add al 1)] at h
  exact h

private theorem SInterval.mem_mulF_mm {S : ℕ} (hS : 0 < S) {al ah cl ch : ℕ} {x y : ℝ}
    (hx : (SInterval.mk (Int.negSucc al) (Int.ofNat ah)).Mem S x)
    (hy : (SInterval.mk (Int.negSucc cl) (Int.ofNat ch)).Mem S y) :
    (forceNat (Nat.mul (Nat.add al 1) ch) fun m1 =>
     forceNat (Nat.mul ah (Nat.add cl 1)) fun m2 =>
     forceNat (Nat.mul (Nat.add al 1) (Nat.add cl 1)) fun p1 =>
     forceNat (Nat.mul ah ch) fun p2 =>
      let m := if Nat.ble m1 m2 then m2 else m1
      let p := if Nat.ble p1 p2 then p2 else p1
      SInterval.mk
        (match m with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n S))
        (match p with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n S) 1))).Mem S (x * y) := by
  simp only [forceNat_eq]
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hx.1; simpa [Int.cast_negSucc] using this
  have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by
    have := (le_div_iff₀ hSR).mp hx.2; simpa using this
  have hy1 : -((cl : ℝ) + 1) ≤ y * (S : ℝ) := by
    have := (div_le_iff₀ hSR).mp hy.1; simpa [Int.cast_negSucc] using this
  have hy2 : y * (S : ℝ) ≤ (ch : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; simpa using this
  set m1 := Nat.mul (Nat.add al 1) ch
  set m2 := Nat.mul ah (Nat.add cl 1)
  set p1 := Nat.mul (Nat.add al 1) (Nat.add cl 1)
  set p2 := Nat.mul ah ch
  set m := if Nat.ble m1 m2 then m2 else m1
  set p := if Nat.ble p1 p2 then p2 else p1
  rw [negNat_floorDiv_eq, posNat_ceilDiv_eq]
  have hm1 : (m1 : ℝ) ≤ (m : ℝ) := by
    dsimp only [m]
    cases h : Nat.ble m1 m2
    · simp
    · simp only [↓reduceIte]; exact_mod_cast Nat.le_of_ble_eq_true h
  have hm2 : (m2 : ℝ) ≤ (m : ℝ) := by
    dsimp only [m]
    cases h : Nat.ble m1 m2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (nat_gt_of_ble_false h).le
    · simp
  have hp1 : (p1 : ℝ) ≤ (p : ℝ) := by
    dsimp only [p]
    cases h : Nat.ble p1 p2
    · simp
    · simp only [↓reduceIte]; exact_mod_cast Nat.le_of_ble_eq_true h
  have hp2 : (p2 : ℝ) ≤ (p : ℝ) := by
    dsimp only [p]
    cases h : Nat.ble p1 p2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (nat_gt_of_ble_false h).le
    · simp
  have hm1' : ((al : ℝ) + 1) * (ch : ℝ) ≤ (m : ℝ) := by
    simpa [m1, Nat.mul_eq, Nat.add_eq] using hm1
  have hm2' : (ah : ℝ) * ((cl : ℝ) + 1) ≤ (m : ℝ) := by
    simpa [m2, Nat.mul_eq, Nat.add_eq] using hm2
  have hp1' : ((al : ℝ) + 1) * ((cl : ℝ) + 1) ≤ (p : ℝ) := by
    simpa [p1, Nat.mul_eq, Nat.add_eq] using hp1
  have hp2' : (ah : ℝ) * (ch : ℝ) ≤ (p : ℝ) := by
    simpa [p2, Nat.mul_eq, Nat.add_eq] using hp2
  refine SInterval.mem_mulF_of_bounds hS ?_ ?_
  · simp only [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast]
    by_cases hx0 : 0 ≤ x * (S : ℝ) <;> by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, hm1', hm2',
        Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    by_cases hx0 : 0 ≤ x * (S : ℝ) <;> by_cases hy0 : 0 ≤ y * (S : ℝ) <;>
      nlinarith [hx1, hx2, hy1, hy2, hp1', hp2',
        Nat.cast_nonneg (α := ℝ) al, Nat.cast_nonneg (α := ℝ) ah,
        Nat.cast_nonneg (α := ℝ) cl, Nat.cast_nonneg (α := ℝ) ch]

private theorem SInterval.mem_mulF_pos {S : ℕ} (hS : 0 < S) {al ah : ℕ} {J : SInterval}
    {x y : ℝ} (hx : (SInterval.mk (Int.ofNat al) (Int.ofNat ah)).Mem S x) (hy : J.Mem S y) :
    (SInterval.mulF_pos S ⟨Int.ofNat al, Int.ofNat ah⟩ J al ah).Mem S (x * y) := by
  rcases J with ⟨jlo, jhi⟩
  unfold SInterval.mulF_pos
  cases jlo with
  | ofNat cl =>
    cases jhi with
    | ofNat ch =>
      dsimp only
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact SInterval.mem_mulF_zero_right hy
      · exact SInterval.mem_mulF_pp hS hx hy
    | negSucc ch => exact SInterval.mem_mulF_fallback hS hx hy
  | negSucc cl =>
    cases jhi with
    | negSucc ch => exact SInterval.mem_mulF_pn hS hx hy
    | ofNat ch => exact SInterval.mem_mulF_pm hS hx hy

private theorem SInterval.mem_mulF_neg {S : ℕ} (hS : 0 < S) {al ah : ℕ} {J : SInterval}
    {x y : ℝ} (hx : (SInterval.mk (Int.negSucc al) (Int.negSucc ah)).Mem S x) (hy : J.Mem S y) :
    (SInterval.mulF_neg S ⟨Int.negSucc al, Int.negSucc ah⟩ J al ah).Mem S (x * y) := by
  rcases J with ⟨jlo, jhi⟩
  unfold SInterval.mulF_neg
  cases jlo with
  | ofNat cl =>
    cases jhi with
    | ofNat ch =>
      dsimp only
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact SInterval.mem_mulF_zero_right hy
      · exact SInterval.mem_mulF_np hS hx hy
    | negSucc ch => exact SInterval.mem_mulF_fallback hS hx hy
  | negSucc cl =>
    cases jhi with
    | negSucc ch => exact SInterval.mem_mulF_nn hS hx hy
    | ofNat ch => exact SInterval.mem_mulF_nm hS hx hy

private theorem SInterval.mem_mulF_mix {S : ℕ} (hS : 0 < S) {al ah : ℕ} {J : SInterval}
    {x y : ℝ} (hx : (SInterval.mk (Int.negSucc al) (Int.ofNat ah)).Mem S x) (hy : J.Mem S y) :
    (SInterval.mulF_mix S ⟨Int.negSucc al, Int.ofNat ah⟩ J al ah).Mem S (x * y) := by
  rcases J with ⟨jlo, jhi⟩
  unfold SInterval.mulF_mix
  cases jlo with
  | ofNat cl =>
    cases jhi with
    | ofNat ch =>
      dsimp only
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact SInterval.mem_mulF_zero_right hy
      · exact SInterval.mem_mulF_mp hS hx hy
    | negSucc ch => exact SInterval.mem_mulF_fallback hS hx hy
  | negSucc cl =>
    cases jhi with
    | negSucc ch => exact SInterval.mem_mulF_mn hS hx hy
    | ofNat ch => exact SInterval.mem_mulF_mm hS hx hy

/-- Soundness of pure-`Nat` sign-split `SInterval.mulF`. -/
theorem SInterval.mem_mulF {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) : (I.mulF S J).Mem S (x * y) := by
  rcases I with ⟨ilo, ihi⟩
  unfold SInterval.mulF
  simp only [SInterval.strict_eq]
  cases ilo with
  | ofNat al =>
    cases ihi with
    | ofNat ah =>
      dsimp only
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact SInterval.mem_mulF_zero_left hx
      · exact SInterval.mem_mulF_pos hS hx hy
    | negSucc ah => exact SInterval.mem_mulF_fallback hS hx hy
  | negSucc al =>
    cases ihi with
    | negSucc ah => exact SInterval.mem_mulF_neg hS hx hy
    | ofNat ah => exact SInterval.mem_mulF_mix hS hx hy

/-- Fast pure-`Nat` positive-denominator division `I / J` for `0 < J.lo`. -/
def SInterval.divPosF (S : ℕ) (I J : SInterval) : SInterval :=
  I.strict fun I => J.strict fun J =>
  match J.lo, J.hi with
  | Int.ofNat jl, Int.ofNat jh =>
    match jl with
    | 0 => SInterval.zero
    | _ + 1 =>
      match I.lo, I.hi with
      | Int.ofNat al, Int.ofNat ah =>
        let lo := Int.ofNat (Nat.div (Nat.mul al S) jh)
        let hi := match Nat.mul ah S with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n jl) 1)
        ⟨lo, hi⟩
      | Int.negSucc al, Int.negSucc ah =>
        let lo := match Nat.mul (Nat.add al 1) S with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n jl)
        let hi := Int.negOfNat (Nat.div (Nat.mul (Nat.add ah 1) S) jh)
        ⟨lo, hi⟩
      | Int.negSucc al, Int.ofNat ah =>
        let lo := match Nat.mul (Nat.add al 1) S with
          | 0 => 0
          | n + 1 => Int.negSucc (Nat.div n jl)
        let hi := match Nat.mul ah S with
          | 0 => 0
          | n + 1 => Int.ofNat (Nat.add (Nat.div n jl) 1)
        ⟨lo, hi⟩
      | _, _ => SInterval.zero
  | _, _ => SInterval.zero

private theorem SInterval.mem_divPosF_of_rat {S dLo dHi : ℕ} (hS : 0 < S)
    (hdLo : 0 < dLo) (hdHi : 0 < dHi) {nLo nHi : ℤ} {x y : ℝ}
    (hy : 0 < y)
    (hlo : ((floorDivF dLo nLo : ℤ) : ℝ) * y ≤ x * (S : ℝ))
    (hhi : x * (S : ℝ) ≤ ((ceilDivF dHi nHi : ℤ) : ℝ) * y) :
    (SInterval.mk (floorDivF dLo nLo) (ceilDivF dHi nHi)).Mem S (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have _ := hdLo; have _ := hdHi
  constructor
  · rw [div_le_div_iff₀ hSR hy]; exact hlo
  · rw [div_le_div_iff₀ hy hSR]; exact hhi

/-- Soundness of pure-`Nat` `SInterval.divPosF`. -/
theorem SInterval.mem_divPosF {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) (hJ : 0 < J.lo) :
    (I.divPosF S J).Mem S (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx' : (I.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hx.1, (le_div_iff₀ hSR).mp hx.2⟩
  have hy' : (J.lo : ℝ) ≤ y * (S : ℝ) ∧ y * (S : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hy.1, (le_div_iff₀ hSR).mp hy.2⟩
  have hJle : J.lo ≤ J.hi := by exact_mod_cast (hy'.1.trans hy'.2)
  have hIle : I.lo ≤ I.hi := by exact_mod_cast (hx'.1.trans hx'.2)
  have hy_pos : (0 : ℝ) < y := by
    have hJloR : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
    nlinarith [hy.1, div_pos hJloR hSR]
  rcases I with ⟨ilo, ihi⟩; rcases J with ⟨jlo, jhi⟩
  dsimp only at hx' hy' hJ hJle hIle
  cases jlo with
  | negSucc _ => exact absurd hJ (by simp)
  | ofNat jl =>
    cases jl with
    | zero => exact absurd hJ (by simp)
    | succ jl' =>
      cases jhi with
      | negSucc k =>
        have hlt := int_negSucc_lt_ofNat k (jl' + 1)
        exact absurd hJle (not_le_of_gt hlt)
      | ofNat jh =>
        have hjl_pos : 0 < jl' + 1 := Nat.succ_pos jl'
        have hjle : jl' + 1 ≤ jh := Int.ofNat_le.mp hJle
        have hjh_pos : 0 < jh := lt_of_lt_of_le hjl_pos hjle
        have hjlR : (0 : ℝ) < ((jl' + 1 : ℕ) : ℝ) := by exact_mod_cast hjl_pos
        have hjhR : (0 : ℝ) < (jh : ℝ) := by exact_mod_cast hjh_pos
        have hy1 : ((jl' + 1 : ℕ) : ℝ) ≤ y * (S : ℝ) := by
          simpa [Int.ofNat_eq_natCast] using hy'.1
        have hy2 : y * (S : ℝ) ≤ (jh : ℝ) := by
          simpa [Int.ofNat_eq_natCast] using hy'.2
        simp only [SInterval.divPosF, SInterval.strict_eq]
        cases ilo with
        | ofNat al =>
          cases ihi with
          | negSucc k =>
            have hlt := int_negSucc_lt_ofNat k al
            exact absurd hIle (not_le_of_gt hlt)
          | ofNat ah =>
            have hx1 : (al : ℝ) ≤ x * (S : ℝ) := by simpa [Int.ofNat_eq_natCast] using hx'.1
            have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by simpa [Int.ofNat_eq_natCast] using hx'.2
            dsimp only
            rw [posNat_ceilDiv_eq]
            change (SInterval.mk (floorDivF jh (Int.ofNat (Nat.mul al S)))
              (ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)))).Mem S (x / y)
            refine SInterval.mem_divPosF_of_rat hS hjh_pos hjl_pos hy_pos ?_ ?_
            · have hfl :=
                (le_div_iff₀ hjhR).mp (floorDivF_le_div hjh_pos (Int.ofNat (Nat.mul al S)))
              have hfl_nn : (0 : ℝ) ≤ ((floorDivF jh (Int.ofNat (Nat.mul al S)) : ℤ) : ℝ) := by
                simp only [floorDivF, Int.ofNat_eq_natCast, Int.cast_natCast]
                exact Nat.cast_nonneg _
              have hcast : ((Int.ofNat (Nat.mul al S) : ℤ) : ℝ) = (al : ℝ) * (S : ℝ) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq]
              rw [hcast] at hfl
              have hstep : ((floorDivF jh (Int.ofNat (Nat.mul al S)) : ℤ) : ℝ) * (y * (S : ℝ)) ≤
                  ((floorDivF jh (Int.ofNat (Nat.mul al S)) : ℤ) : ℝ) * (jh : ℝ) :=
                mul_le_mul_of_nonneg_left hy2 hfl_nn
              nlinarith [mul_le_mul_of_nonneg_right hx1 hSR.le]
            · have hcl :=
                (div_le_iff₀ hjlR).mp (div_le_ceilDivF hjl_pos (Int.ofNat (Nat.mul ah S)))
              have hcast : ((Int.ofNat (Nat.mul ah S) : ℤ) : ℝ) = (ah : ℝ) * (S : ℝ) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq]
              rw [hcast] at hcl
              have hcl_nn :
                  (0 : ℝ) ≤ ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) := by
                have h0 : (0 : ℝ) ≤ (ah : ℝ) * (S : ℝ) := by positivity
                nlinarith
              have hstep : ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) *
                  ((jl' + 1 : ℕ) : ℝ) ≤
                  ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) * (y * (S : ℝ)) :=
                mul_le_mul_of_nonneg_left hy1 hcl_nn
              nlinarith [mul_le_mul_of_nonneg_right hx2 hSR.le]
        | negSucc al =>
          cases ihi with
          | negSucc ah =>
            have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by simpa [Int.cast_negSucc] using hx'.1
            have hx2 : x * (S : ℝ) ≤ -((ah : ℝ) + 1) := by simpa [Int.cast_negSucc] using hx'.2
            dsimp only
            rw [negNat_floorDiv_eq, negNat_ceilDiv_eq]
            refine SInterval.mem_divPosF_of_rat hS hjl_pos hjh_pos hy_pos ?_ ?_
            · have hfl := (le_div_iff₀ hjlR).mp
                (floorDivF_le_div hjl_pos (-(Int.ofNat (Nat.mul (Nat.add al 1) S))))
              have hcast : ((-(Int.ofNat (Nat.mul (Nat.add al 1) S)) : ℤ) : ℝ) =
                  -(((al : ℝ) + 1) * (S : ℝ)) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]
              rw [hcast] at hfl
              have hfl_np :
                  ((floorDivF (jl' + 1)
                    (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) ≤ 0 := by
                have hneg : -(((al : ℝ) + 1) * (S : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
                nlinarith
              have hstep :
                  ((floorDivF (jl' + 1) (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) *
                  (y * (S : ℝ)) ≤
                  ((floorDivF (jl' + 1) (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) *
                    ((jl' + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonpos_left hy1 hfl_np
              nlinarith [mul_le_mul_of_nonneg_right hx1 hSR.le]
            · have hcl := (div_le_iff₀ hjhR).mp
                (div_le_ceilDivF hjh_pos (-(Int.ofNat (Nat.mul (Nat.add ah 1) S))))
              have hcast : ((-(Int.ofNat (Nat.mul (Nat.add ah 1) S)) : ℤ) : ℝ) =
                  -(((ah : ℝ) + 1) * (S : ℝ)) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]
              rw [hcast] at hcl
              have hcl_np :
                  ((ceilDivF jh (-(Int.ofNat (Nat.mul (Nat.add ah 1) S))) : ℤ) : ℝ) ≤ 0 := by
                rw [← negNat_ceilDiv_eq, Int.negOfNat_eq, Int.cast_neg, Int.ofNat_eq_natCast,
                  Int.cast_natCast]
                exact neg_nonpos.mpr (Nat.cast_nonneg _)
              have hstep :
                  ((ceilDivF jh (-(Int.ofNat (Nat.mul (Nat.add ah 1) S))) : ℤ) : ℝ) *
                    (jh : ℝ) ≤
                  ((ceilDivF jh (-(Int.ofNat (Nat.mul (Nat.add ah 1) S))) : ℤ) : ℝ) *
                    (y * (S : ℝ)) :=
                mul_le_mul_of_nonpos_left hy2 hcl_np
              nlinarith [mul_le_mul_of_nonneg_right hx2 hSR.le]
          | ofNat ah =>
            have hx1 : -((al : ℝ) + 1) ≤ x * (S : ℝ) := by simpa [Int.cast_negSucc] using hx'.1
            have hx2 : x * (S : ℝ) ≤ (ah : ℝ) := by simpa [Int.ofNat_eq_natCast] using hx'.2
            dsimp only
            rw [negNat_floorDiv_eq, posNat_ceilDiv_eq]
            refine SInterval.mem_divPosF_of_rat hS hjl_pos hjl_pos hy_pos ?_ ?_
            · have hfl := (le_div_iff₀ hjlR).mp
                (floorDivF_le_div hjl_pos (-(Int.ofNat (Nat.mul (Nat.add al 1) S))))
              have hcast : ((-(Int.ofNat (Nat.mul (Nat.add al 1) S)) : ℤ) : ℝ) =
                  -(((al : ℝ) + 1) * (S : ℝ)) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]
              rw [hcast] at hfl
              have hfl_np :
                  ((floorDivF (jl' + 1)
                    (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) ≤ 0 := by
                have hneg : -(((al : ℝ) + 1) * (S : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
                nlinarith
              have hstep :
                  ((floorDivF (jl' + 1) (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) *
                  (y * (S : ℝ)) ≤
                  ((floorDivF (jl' + 1) (-(Int.ofNat (Nat.mul (Nat.add al 1) S))) : ℤ) : ℝ) *
                    ((jl' + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonpos_left hy1 hfl_np
              nlinarith [mul_le_mul_of_nonneg_right hx1 hSR.le]
            · have hcl :=
                (div_le_iff₀ hjlR).mp (div_le_ceilDivF hjl_pos (Int.ofNat (Nat.mul ah S)))
              have hcast : ((Int.ofNat (Nat.mul ah S) : ℤ) : ℝ) = (ah : ℝ) * (S : ℝ) := by
                simp [Int.ofNat_eq_natCast, Nat.mul_eq]
              rw [hcast] at hcl
              have hcl_nn :
                  (0 : ℝ) ≤ ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) := by
                have h0 : (0 : ℝ) ≤ (ah : ℝ) * (S : ℝ) := by positivity
                nlinarith
              have hstep : ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) *
                  ((jl' + 1 : ℕ) : ℝ) ≤
                  ((ceilDivF (jl' + 1) (Int.ofNat (Nat.mul ah S)) : ℤ) : ℝ) * (y * (S : ℝ)) :=
                mul_le_mul_of_nonneg_left hy1 hcl_nn
              nlinarith [mul_le_mul_of_nonneg_right hx2 hSR.le]

/-- Fast `SInterval.div` using `divPosF` for either sign of denominator. -/
def SInterval.divF (S : ℕ) (I J : SInterval) : SInterval :=
  if decide (0 < J.lo) then I.divPosF S J
  else if decide (J.hi < 0) then I.neg.divPosF S J.neg
  else SInterval.zero

theorem SInterval.mem_divF {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) (hne : J.neZero = true) :
    (I.divF S J).Mem S (x / y) := by
  unfold SInterval.neZero SInterval.isPos SInterval.isNeg at hne
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hne
  unfold SInterval.divF
  rcases hne with hpos | hneg
  · simp only [decide_eq_true hpos, ↓reduceIte]
    exact SInterval.mem_divPosF hS hx hy hpos
  · have hJleR : (J.lo : ℝ) ≤ (J.hi : ℝ) := by
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      exact (div_le_div_iff_of_pos_right hSR).mp (hy.1.trans hy.2)
    have hJle : J.lo ≤ J.hi := by exact_mod_cast hJleR
    have hnot : ¬ (0 < J.lo) := by omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true hneg]
    have hneg_pos : 0 < J.neg.lo := by unfold SInterval.neg; dsimp only; omega
    have hmem := SInterval.mem_divPosF hS (SInterval.mem_neg hx) (SInterval.mem_neg hy) hneg_pos
    rwa [neg_div_neg_eq] at hmem

/-- Fast `TM2` scalar-interval multiplication using `SInterval.mulF`. -/
def TM2.smulIF (S : ℕ) (cI : SInterval) (M : TM2) : TM2 :=
  cI.strict fun cI => M.strict fun M =>
    ⟨cI.mulF S M.c0, cI.mulF S M.c1, cI.mulF S M.c2, cI.mulF S M.rem⟩

theorem TM2.mem_smulIF {S : ℕ} (hS : 0 < S) {h : ℝ} {cI : SInterval} {c : ℝ}
    (hc : cI.Mem S c) {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) :
    (M.smulIF S cI).Mem S h (fun t => c * f t) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  refine ⟨c * a0, c * a1, c * a2, ?_, ?_, ?_, ?_⟩
  · simpa [TM2.smulIF] using SInterval.mem_mulF hS hc h0
  · simpa [TM2.smulIF] using SInterval.mem_mulF hS hc h1
  · simpa [TM2.smulIF] using SInterval.mem_mulF hS hc h2
  · intro t ht0 ht1
    have hrem := SInterval.mem_mulF hS hc (hr t ht0 ht1)
    have heq : c * (f t - (a0 + a1 * t + a2 * t ^ 2)) =
        c * f t - (c * a0 + c * a1 * t + c * a2 * t ^ 2) := by ring
    rw [heq] at hrem
    simpa [TM2.smulIF] using hrem

/-- Fast `TM2.polyRange` using `SInterval.mulF`. -/
def TM2.polyRangeF (S : ℕ) (hI : SInterval) (M : TM2) : SInterval :=
  hI.strict fun hI => M.strict fun M =>
    let zeroH : SInterval := ⟨0, hI.hi⟩
    let c2h := M.c2.mulF S zeroH
    let lin := M.c1.add c2h
    M.c0.add (lin.mulF S zeroH)

theorem TM2.mem_polyRangeF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {M : TM2} {a0 a1 a2 t : ℝ}
    (h0 : M.c0.Mem S a0) (h1 : M.c1.Mem S a1) (h2 : M.c2.Mem S a2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (M.polyRangeF S hI).Mem S (a0 + a1 * t + a2 * t ^ 2) := by
  have htI : (SInterval.mk 0 hI.hi).Mem S t := by
    refine ⟨by simp [ht0], ht1.trans hh.2⟩
  have hm := SInterval.mem_add h0 (SInterval.mem_mulF hS
    (SInterval.mem_add h1 (SInterval.mem_mulF hS h2 htI)) htI)
  have heq : a0 + (a1 + a2 * t) * t = a0 + a1 * t + a2 * t ^ 2 := by ring
  rw [heq] at hm
  simpa [TM2.polyRangeF] using hm

/-- Fast `TM2` multiplication using `SInterval.mulF`. -/
def TM2.mulF (S : ℕ) (hI : SInterval) (M N : TM2) : TM2 :=
  hI.strict fun hI => M.strict fun M => N.strict fun N =>
    let c0 := M.c0.mulF S N.c0
    let c1 := (M.c0.mulF S N.c1).add (M.c1.mulF S N.c0)
    let c2 := ((M.c0.mulF S N.c2).add (M.c1.mulF S N.c1)).add (M.c2.mulF S N.c0)
    let d3 := (M.c1.mulF S N.c2).add (M.c2.mulF S N.c1)
    let d4 := M.c2.mulF S N.c2
    let rem :=
      (hI.mulF S hI).strict fun h2 =>
        (((d3.mulF S ⟨0, (h2.mulF S hI).hi⟩).add (d4.mulF S ⟨0, (h2.mulF S h2).hi⟩)).add
          ((N.rem.mulF S (M.polyRangeF S hI)).add (M.rem.mulF S (N.polyRangeF S hI)))).add
          (M.rem.mulF S N.rem)
    ⟨c0, c1, c2, rem⟩

theorem TM2.mem_mulF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g) :
    (M.mulF S hI N).Mem S h (fun t => f t * g t) := by
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  refine ⟨a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0, ?_, ?_, ?_, ?_⟩
  · simpa [TM2.mulF] using SInterval.mem_mulF hS ha0 hb0
  · simpa [TM2.mulF] using
      SInterval.mem_add (SInterval.mem_mulF hS ha0 hb1) (SInterval.mem_mulF hS ha1 hb0)
  · simpa [TM2.mulF] using
      SInterval.mem_add
        (SInterval.mem_add (SInterval.mem_mulF hS ha0 hb2) (SInterval.mem_mulF hS ha1 hb1))
        (SInterval.mem_mulF hS ha2 hb0)
  · intro t ht0 ht1
    have h2 : (hI.mulF S hI).Mem S (h * h) := SInterval.mem_mulF hS hh hh
    have h3 : ((hI.mulF S hI).mulF S hI).Mem S (h * h * h) := SInterval.mem_mulF hS h2 hh
    have h4 : ((hI.mulF S hI).mulF S (hI.mulF S hI)).Mem S (h * h * (h * h)) :=
      SInterval.mem_mulF hS h2 h2
    have ht3 : (SInterval.mk 0 ((hI.mulF S hI).mulF S hI).hi).Mem S (t ^ 3) := by
      refine ⟨by simp [pow_nonneg ht0], ?_⟩
      have : t ^ 3 ≤ h * h * h := by
        have hh0 : 0 ≤ h := ht0.trans ht1
        have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
        nlinarith [pow_nonneg ht0 2]
      exact this.trans h3.2
    have ht4 : (SInterval.mk 0 ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi).Mem S (t ^ 4) := by
      refine ⟨by simp [pow_nonneg ht0], ?_⟩
      have : t ^ 4 ≤ h * h * (h * h) := by
        have hh0 : 0 ≤ h := ht0.trans ht1
        have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
        nlinarith [pow_nonneg ht0 2, pow_nonneg hh0 2]
      exact this.trans h4.2
    have hd3 := SInterval.mem_mulF hS
      (SInterval.mem_add (SInterval.mem_mulF hS ha1 hb2) (SInterval.mem_mulF hS ha2 hb1)) ht3
    have hd4 := SInterval.mem_mulF hS (SInterval.mem_mulF hS ha2 hb2) ht4
    have hrM := TM2.mem_polyRangeF hS hh ha0 ha1 ha2 ht0 ht1
    have hrN := TM2.mem_polyRangeF hS hh hb0 hb1 hb2 ht0 ht1
    have h1 := SInterval.mem_mulF hS (hrn t ht0 ht1) hrM
    have h2' := SInterval.mem_mulF hS (hrm t ht0 ht1) hrN
    have h3' := SInterval.mem_mulF hS (hrm t ht0 ht1) (hrn t ht0 ht1)
    have hall := SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_add hd3 hd4) (SInterval.mem_add h1 h2')) h3'
    have heq : ((a1 * b2 + a2 * b1) * t ^ 3 + a2 * b2 * t ^ 4) +
        ((g t - (b0 + b1 * t + b2 * t ^ 2)) * (a0 + a1 * t + a2 * t ^ 2) +
          (f t - (a0 + a1 * t + a2 * t ^ 2)) * (b0 + b1 * t + b2 * t ^ 2)) +
        (f t - (a0 + a1 * t + a2 * t ^ 2)) * (g t - (b0 + b1 * t + b2 * t ^ 2)) =
        f t * g t - (a0 * b0 + (a0 * b1 + a1 * b0) * t +
          (a0 * b2 + a1 * b1 + a2 * b0) * t ^ 2) := by ring
    rw [heq] at hall
    simpa [TM2.mulF] using hall

/-- Fast `TM2` range enclosure using `TM2.polyRangeF`. -/
def TM2.rangeF (S : ℕ) (hI : SInterval) (M : TM2) : SInterval :=
  (M.polyRangeF S hI).add M.rem

theorem TM2.mem_rangeF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (M.rangeF S hI).Mem S (f t) := by
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hr⟩
  have h1 := TM2.mem_polyRangeF hS hh ha0 ha1 ha2 ht0 ht1
  have h2 := hr t ht0 ht1
  have h3 := SInterval.mem_add h1 h2
  have heq : (a0 + a1 * t + a2 * t ^ 2) + (f t - (a0 + a1 * t + a2 * t ^ 2)) = f t := by ring
  rw [heq] at h3
  exact h3

/-- Fast `TM2` division `M / N` using pure-`Nat` `SInterval.divF` and `mulF`, returning
`(quotient, ok)` where `ok = true` certifies `N(t) ≠ 0` on `[0, h]`. -/
def TM2.divF (S : ℕ) (hI : SInterval) (M N : TM2) : TM2 × Bool :=
  hI.strict fun hI => M.strict fun M => N.strict fun N =>
    let rN := N.rangeF S hI
    if N.c0.neZero && rN.neZero then
      let q0 := M.c0.divF S N.c0
      let q1 := (M.c1.sub (q0.mulF S N.c1)).divF S N.c0
      let q2 := ((M.c2.sub (q0.mulF S N.c2)).sub (q1.mulF S N.c1)).divF S N.c0
      let Q0 : TM2 := ⟨q0, q1, q2, SInterval.zero⟩
      let diff := M.sub (Q0.mulF S hI N)
      let rem := (diff.rangeF S hI).divF S rN
      (⟨q0, q1, q2, rem⟩, true)
    else
      (TM2.zero, false)

theorem TM2.mem_divF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g)
    (hok : (M.divF S hI N).2 = true) :
    (M.divF S hI N).1.Mem S h (fun t => f t / g t) := by
  have hcond : N.c0.neZero = true ∧ (N.rangeF S hI).neZero = true := by
    unfold TM2.divF at hok
    simp only [SInterval.strict_eq, TM2.strict_eq] at hok
    split_ifs at hok with hc
    exact Bool.and_eq_true _ _ |>.mp hc
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  have hb0_ne : b0 ≠ 0 := SInterval.ne_zero_of_neZero hS hb0 hcond.1
  set q0 := a0 / b0
  set q1 := (a1 - q0 * b1) / b0
  set q2 := (a2 - q0 * b2 - q1 * b1) / b0
  have hq0 : (M.c0.divF S N.c0).Mem S q0 := SInterval.mem_divF hS ha0 hb0 hcond.1
  have hq1 : ((M.c1.sub ((M.c0.divF S N.c0).mulF S N.c1)).divF S N.c0).Mem S q1 :=
    SInterval.mem_divF hS (SInterval.mem_sub ha1 (SInterval.mem_mulF hS hq0 hb1)) hb0 hcond.1
  have hq2 : (((M.c2.sub ((M.c0.divF S N.c0).mulF S N.c2)).sub
      (((M.c1.sub ((M.c0.divF S N.c0).mulF S N.c1)).divF S N.c0).mulF S N.c1)).divF S N.c0).Mem
      S q2 :=
    SInterval.mem_divF hS
      (SInterval.mem_sub (SInterval.mem_sub ha2 (SInterval.mem_mulF hS hq0 hb2))
        (SInterval.mem_mulF hS hq1 hb1)) hb0 hcond.1
  have hQ0 : (TM2.mk (M.c0.divF S N.c0)
      ((M.c1.sub ((M.c0.divF S N.c0).mulF S N.c1)).divF S N.c0)
      (((M.c2.sub ((M.c0.divF S N.c0).mulF S N.c2)).sub
        (((M.c1.sub ((M.c0.divF S N.c0).mulF S N.c1)).divF S N.c0).mulF S N.c1)).divF S N.c0)
      SInterval.zero).Mem S h (fun t => q0 + q1 * t + q2 * t ^ 2) :=
    ⟨q0, q1, q2, hq0, hq1, hq2, fun t _ _ => by simp [SInterval.mem_zero]⟩
  have hN' : N.Mem S h g := ⟨b0, b1, b2, hb0, hb1, hb2, hrn⟩
  have hM' : M.Mem S h f := ⟨a0, a1, a2, ha0, ha1, ha2, hrm⟩
  have hdiff := TM2.mem_sub hM' (TM2.mem_mulF hS hh hQ0 hN')
  have hok_cond : (N.c0.neZero && (N.rangeF S hI).neZero) = true :=
    Bool.and_eq_true _ _ |>.mpr hcond
  unfold TM2.divF
  simp only [SInterval.strict_eq, TM2.strict_eq, hok_cond, ↓reduceIte]
  refine ⟨q0, q1, q2, hq0, hq1, hq2, fun t ht0 ht1 => ?_⟩
  have hg_mem := TM2.mem_rangeF hS hh hN' ht0 ht1
  have hg_ne : g t ≠ 0 := SInterval.ne_zero_of_neZero hS hg_mem hcond.2
  have hd_mem := TM2.mem_rangeF hS hh hdiff ht0 ht1
  have hdiv := SInterval.mem_divF hS hd_mem hg_mem hcond.2
  have heq : (f t - (q0 + q1 * t + q2 * t ^ 2) * g t) / g t =
      f t / g t - (q0 + q1 * t + q2 * t ^ 2) := by
    field_simp [hg_ne]
  rw [heq] at hdiv
  exact hdiv

/-- Fast `TM2` 2×2 determinant `a * c - b²` with exact degree-3/4 cancellation using `mulF`. -/
def TM2.det2x2F (S : ℕ) (hI : SInterval) (A B C : TM2) : TM2 :=
  hI.strict fun hI => A.strict fun A => B.strict fun B => C.strict fun C =>
    let h2 := hI.mulF S hI
    let h3 := h2.mulF S hI
    let h4 := h2.mulF S h2
    let z3 : SInterval := ⟨0, h3.hi⟩
    let z4 : SInterval := ⟨0, h4.hi⟩
    let c0 := (A.c0.mulF S C.c0).sub (B.c0.mulF S B.c0)
    let c1 := ((A.c0.mulF S C.c1).add (A.c1.mulF S C.c0)).sub
      ((B.c0.mulF S B.c1).smulInt 2)
    let c2 := (((A.c0.mulF S C.c2).add (A.c1.mulF S C.c1)).add (A.c2.mulF S C.c0)).sub
      (((B.c0.mulF S B.c2).smulInt 2).add (B.c1.mulF S B.c1))
    let d3 := ((A.c1.mulF S C.c2).add (A.c2.mulF S C.c1)).sub
      ((B.c1.mulF S B.c2).smulInt 2)
    let d4 := (A.c2.mulF S C.c2).sub (B.c2.mulF S B.c2)
    let rA := A.polyRangeF S hI
    let rB := B.polyRangeF S hI
    let rC := C.polyRangeF S hI
    let remAC := ((rA.mulF S C.rem).add (A.rem.mulF S rC)).add (A.rem.mulF S C.rem)
    let remBB := ((rB.mulF S B.rem).smulInt 2).add (B.rem.mulF S B.rem)
    let rem := ((d3.mulF S z3).add (d4.mulF S z4)).add (remAC.sub remBB)
    ⟨c0, c1, c2, rem⟩

theorem TM2.mem_det2x2F {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {A B C : TM2} {fa fb fc : ℝ → ℝ}
    (hA : A.Mem S h fa) (hB : B.Mem S h fb) (hC : C.Mem S h fc) :
    (TM2.det2x2F S hI A B C).Mem S h (fun t => fa t * fc t - fb t ^ 2) := by
  rcases hA with ⟨a0, a1, a2, ha0, ha1, ha2, hra⟩
  rcases hB with ⟨b0, b1, b2, hb0, hb1, hb2, hrb⟩
  rcases hC with ⟨c0, c1, c2, hc0, hc1, hc2, hrc⟩
  refine ⟨a0 * c0 - b0 * b0, (a0 * c1 + a1 * c0) - 2 * (b0 * b1),
    (a0 * c2 + a1 * c1 + a2 * c0) - (2 * (b0 * b2) + b1 * b1), ?_, ?_, ?_, ?_⟩
  · simpa [TM2.det2x2F] using
      SInterval.mem_sub (SInterval.mem_mulF hS ha0 hc0) (SInterval.mem_mulF hS hb0 hb0)
  · simpa [TM2.det2x2F] using
      SInterval.mem_sub
        (SInterval.mem_add (SInterval.mem_mulF hS ha0 hc1) (SInterval.mem_mulF hS ha1 hc0))
        (by simpa using SInterval.mem_smulInt 2 (SInterval.mem_mulF hS hb0 hb1))
  · simpa [TM2.det2x2F] using
      SInterval.mem_sub
        (SInterval.mem_add
          (SInterval.mem_add (SInterval.mem_mulF hS ha0 hc2) (SInterval.mem_mulF hS ha1 hc1))
          (SInterval.mem_mulF hS ha2 hc0))
        (SInterval.mem_add
          (by simpa using SInterval.mem_smulInt 2 (SInterval.mem_mulF hS hb0 hb2))
          (SInterval.mem_mulF hS hb1 hb1))
  · intro t ht0 ht1
    have h2 : (hI.mulF S hI).Mem S (h * h) := SInterval.mem_mulF hS hh hh
    have h3 : ((hI.mulF S hI).mulF S hI).Mem S (h * h * h) := SInterval.mem_mulF hS h2 hh
    have h4 : ((hI.mulF S hI).mulF S (hI.mulF S hI)).Mem S (h * h * (h * h)) :=
      SInterval.mem_mulF hS h2 h2
    have ht3 : (SInterval.mk 0 ((hI.mulF S hI).mulF S hI).hi).Mem S (t ^ 3) := by
      refine ⟨by simp [pow_nonneg ht0], ?_⟩
      have : t ^ 3 ≤ h * h * h := by
        have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
        nlinarith [pow_nonneg ht0 2]
      exact this.trans h3.2
    have ht4 : (SInterval.mk 0 ((hI.mulF S hI).mulF S (hI.mulF S hI)).hi).Mem S (t ^ 4) := by
      refine ⟨by simp [pow_nonneg ht0], ?_⟩
      have : t ^ 4 ≤ h * h * (h * h) := by
        have hh0 : 0 ≤ h := ht0.trans ht1
        have : t ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ht0 ht1 2
        nlinarith [pow_nonneg ht0 2, pow_nonneg hh0 2]
      exact this.trans h4.2
    have hd3 := SInterval.mem_mulF hS
      (SInterval.mem_sub
        (SInterval.mem_add (SInterval.mem_mulF hS ha1 hc2) (SInterval.mem_mulF hS ha2 hc1))
        (by simpa using SInterval.mem_smulInt 2 (SInterval.mem_mulF hS hb1 hb2))) ht3
    have hd4 := SInterval.mem_mulF hS
      (SInterval.mem_sub (SInterval.mem_mulF hS ha2 hc2) (SInterval.mem_mulF hS hb2 hb2)) ht4
    have hrA := TM2.mem_polyRangeF hS hh ha0 ha1 ha2 ht0 ht1
    have hrB := TM2.mem_polyRangeF hS hh hb0 hb1 hb2 ht0 ht1
    have hrC := TM2.mem_polyRangeF hS hh hc0 hc1 hc2 ht0 ht1
    have hremAC := SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_mulF hS hrA (hrc t ht0 ht1))
        (SInterval.mem_mulF hS (hra t ht0 ht1) hrC))
      (SInterval.mem_mulF hS (hra t ht0 ht1) (hrc t ht0 ht1))
    have hremBB := SInterval.mem_add
      (by simpa using SInterval.mem_smulInt 2 (SInterval.mem_mulF hS hrB (hrb t ht0 ht1)))
      (SInterval.mem_mulF hS (hrb t ht0 ht1) (hrb t ht0 ht1))
    have hall := SInterval.mem_add (SInterval.mem_add hd3 hd4) (SInterval.mem_sub hremAC hremBB)
    have heq :
        (((a1 * c2 + a2 * c1) - 2 * (b1 * b2)) * t ^ 3 + (a2 * c2 - b2 * b2) * t ^ 4) +
        ((((a0 + a1 * t + a2 * t ^ 2) * (fc t - (c0 + c1 * t + c2 * t ^ 2)) +
            (fa t - (a0 + a1 * t + a2 * t ^ 2)) * (c0 + c1 * t + c2 * t ^ 2)) +
          (fa t - (a0 + a1 * t + a2 * t ^ 2)) * (fc t - (c0 + c1 * t + c2 * t ^ 2))) -
          (2 * ((b0 + b1 * t + b2 * t ^ 2) * (fb t - (b0 + b1 * t + b2 * t ^ 2))) +
            (fb t - (b0 + b1 * t + b2 * t ^ 2)) * (fb t - (b0 + b1 * t + b2 * t ^ 2)))) =
        (fa t * fc t - fb t ^ 2) -
          ((a0 * c0 - b0 * b0) + ((a0 * c1 + a1 * c0) - 2 * (b0 * b1)) * t +
            ((a0 * c2 + a1 * c1 + a2 * c0) - (2 * (b0 * b2) + b1 * b1)) * t ^ 2) := by ring
    rw [heq] at hall
    simpa [TM2.det2x2F] using hall

/-- Fast `TM2` quadratic Bernstein nonnegativity check using `mulF`. -/
def TM2.isNonnegF (S : ℕ) (hI : SInterval) (M : TM2) : Bool :=
  hI.strict fun hI => M.strict fun M =>
    let b0 := M.c0.add M.rem
    let b1 := b0.add ((M.c1.mulF S hI).divNat 2)
    let h2 := hI.mulF S hI
    let b2 := (b0.add (M.c1.mulF S hI)).add (M.c2.mulF S h2)
    b0.isNonneg && b1.isNonneg && b2.isNonneg

theorem TM2.nonneg_of_isNonnegF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) (hh_pos : 0 ≤ h) {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f)
    (hok : M.isNonnegF S hI = true) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) : 0 ≤ f t := by
  unfold TM2.isNonnegF at hok
  simp only [SInterval.strict_eq, TM2.strict_eq, Bool.and_eq_true] at hok
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  have hrem := hr t ht0 ht1
  have hb0 := SInterval.nonneg_of_isNonneg hS (SInterval.mem_add h0 hrem) hok.1.1
  have hb1 := SInterval.nonneg_of_isNonneg hS
    (SInterval.mem_add (SInterval.mem_add h0 hrem)
      (SInterval.mem_divNat hS (SInterval.mem_mulF hS h1 hh) (by decide : 0 < 2))) hok.1.2
  have hh2 := SInterval.mem_mulF hS hh hh
  have hb2 := SInterval.nonneg_of_isNonneg hS
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add h0 hrem)
      (SInterval.mem_mulF hS h1 hh)) (SInterval.mem_mulF hS h2 hh2)) hok.2
  by_cases hh0 : h = 0
  · subst hh0
    have ht_eq : t = 0 := le_antisymm ht1 ht0
    subst ht_eq
    linarith
  · have hh_lt : 0 < h := lt_of_le_of_ne hh_pos (Ne.symm hh0)
    set u := t / h
    have hu0 : 0 ≤ u := div_nonneg ht0 hh_lt.le
    have hu1 : u ≤ 1 := (div_le_one hh_lt).mpr ht1
    have h1mu : 0 ≤ 1 - u := by linarith
    have ht_eq : t = u * h := (div_mul_cancel₀ t hh_lt.ne').symm
    have hbern : f t =
        (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2))) * (1 - u) ^ 2 +
        (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2)) + a1 * h / 2) * (2 * u * (1 - u)) +
        (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2)) + a1 * h + a2 * (h * h)) * u ^ 2 := by
      rw [ht_eq]; ring
    rw [hbern]
    have hterm1 : 0 ≤ (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2))) * (1 - u) ^ 2 :=
      mul_nonneg hb0 (sq_nonneg _)
    have hterm2 : 0 ≤ (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2)) + a1 * h / 2) *
        (2 * u * (1 - u)) := by
      have : 0 ≤ 2 * u * (1 - u) := by nlinarith
      exact mul_nonneg (by simpa using hb1) this
    have hterm3 : 0 ≤ (a0 + (f t - (a0 + a1 * t + a2 * t ^ 2)) + a1 * h + a2 * (h * h)) * u ^ 2 :=
      mul_nonneg hb2 (sq_nonneg _)
    linarith

/-- Fast `TM2` 2×2 PSD check (`m11 ≥ 0`, `m22 ≥ 0`, `det2x2F ≥ 0`). -/
def TM2.isPsdF (S : ℕ) (hI : SInterval) (M11 M12 M22 : TM2) : Bool :=
  M11.isNonnegF S hI && M22.isNonnegF S hI && (TM2.det2x2F S hI M11 M12 M22).isNonnegF S hI

theorem TM2.quadForm_nonneg_of_isPsdF {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) (hh_pos : 0 ≤ h) {M11 M12 M22 : TM2} {f11 f12 f22 : ℝ → ℝ}
    (h11 : M11.Mem S h f11) (h12 : M12.Mem S h f12) (h22 : M22.Mem S h f22)
    (hok : TM2.isPsdF S hI M11 M12 M22 = true) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) (x y : ℝ) :
    0 ≤ f11 t * x ^ 2 + 2 * f12 t * x * y + f22 t * y ^ 2 := by
  unfold TM2.isPsdF at hok
  simp only [Bool.and_eq_true] at hok
  have ha := TM2.nonneg_of_isNonnegF hS hh hh_pos h11 hok.1.1 ht0 ht1
  have hc := TM2.nonneg_of_isNonnegF hS hh hh_pos h22 hok.1.2 ht0 ht1
  have hdet := TM2.nonneg_of_isNonnegF hS hh hh_pos
    (TM2.mem_det2x2F hS hh h11 h12 h22) hok.2 ht0 ht1
  by_cases ha0 : f11 t = 0
  · have hb0 : f12 t = 0 := by nlinarith [sq_nonneg (f12 t)]
    rw [ha0, hb0]; nlinarith [sq_nonneg y]
  · have ha_pos : 0 < f11 t := lt_of_le_of_ne ha (Ne.symm ha0)
    have hcomp : f11 t * (f11 t * x ^ 2 + 2 * f12 t * x * y + f22 t * y ^ 2) =
        (f11 t * x + f12 t * y) ^ 2 + (f11 t * f22 t - f12 t ^ 2) * y ^ 2 := by ring
    have hnn : 0 ≤ f11 t * (f11 t * x ^ 2 + 2 * f12 t * x * y + f22 t * y ^ 2) := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
    exact nonneg_of_mul_nonneg_right hnn ha_pos

end FastNatSInterval

/-! ## C. Collapsing Pre-Verified `(C, p)` `WPolyI`s in `C` Once Per `(ℓ, Box)` -/

section WPolyI_TM2

/-- Precomputes the `TM2` power list `[1, M, M², …, M^n]` using `TM2.mulF`. -/
def TM2.powListF (S : ℕ) (hI : SInterval) (M : TM2) : ℕ → List TM2
  | 0 => [TM2.ofInt S 1]
  | n + 1 =>
    let prev := TM2.powListF S hI M n
    TM2.strictList prev fun prev =>
      let last := prev.getD n TM2.zero
      (last.mulF S hI M).strict fun nxt => prev ++ [nxt]

theorem TM2.powListF_spec {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) (n : ℕ) :
    (TM2.powListF S hI M n).length = n + 1 ∧
    ∀ k ≤ n, ((TM2.powListF S hI M n).getD k TM2.zero).Mem S h (fun t => f t ^ k) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [TM2.powListF] using TM2.mem_ofInt hS h 1
  | succ n ih =>
    rcases ih with ⟨hlen, hmem⟩
    unfold TM2.powListF
    simp only [TM2.strictList_eq, TM2.strict_eq]
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    by_cases hkn : k ≤ n
    · have hlt : k < (TM2.powListF S hI M n).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      exact hmem k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hmul := TM2.mem_mulF hS hh (hmem n le_rfl) hM
      simpa [pow_succ] using hmul

/-- Evaluates `∑_{i=0}^{d} (W.coeff i j) * C^i` in `TM2` for a fixed `p`-degree `j`,
given precomputed `cPows = [1, C, …, C^{L/2}]`. -/
def WPolyI.collapseRowC_TM2 (S L : ℕ) (W : WPolyI) (cPows : List TM2) (j : ℕ) : TM2 :=
  let maxI := (L - j) / 2
  let rec go : ℕ → TM2 → TM2
    | 0, acc =>
      let ci := W.coeff 0 j
      let term := (cPows.getD 0 TM2.zero).smulIF S ci
      (acc.add term).strict fun r => r
    | i + 1, acc =>
      let ci := W.coeff (i + 1) j
      let term := (cPows.getD (i + 1) TM2.zero).smulIF S ci
      (acc.add term).strict fun acc' => go i acc'
  go maxI TM2.zero

private theorem WPolyI.collapseRowC_go_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {W : WPolyI}
    {a : ℕ → ℕ → ℝ} (ha : ∀ i j, 2 * i + j ≤ L → (W.coeff i j).Mem S (a i j))
    {cPows : List TM2} {cFun : ℝ → ℝ}
    (hc : ∀ i ≤ L / 2, (cPows.getD i TM2.zero).Mem S h (fun t => cFun t ^ i))
    {j : ℕ} (_ : j ≤ L) :
    ∀ k : ℕ, 2 * k + j ≤ L → ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (WPolyI.collapseRowC_TM2.go S W cPows j k acc).Mem S h
        (fun t => g t + ∑ i ∈ Finset.range (k + 1), a i j * cFun t ^ i) := by
  intro k
  induction k with
  | zero =>
    intro hkj acc g hacc
    unfold WPolyI.collapseRowC_TM2.go
    simp only [TM2.strict_eq]
    have h0 := TM2.mem_smulIF hS (ha 0 j hkj) (hc 0 (Nat.zero_le _))
    simpa using TM2.mem_add hacc h0
  | succ k ih =>
    intro hkj acc g hacc
    unfold WPolyI.collapseRowC_TM2.go
    simp only [TM2.strict_eq]
    have hterm := TM2.mem_smulIF hS (ha (k + 1) j hkj) (hc (k + 1) (by omega))
    have hacc' := TM2.mem_add hacc hterm
    have hrec := ih (by omega) _ _ hacc'
    convert hrec using 1
    ext t
    rw [Finset.sum_range_succ]
    ring

/-- Collapses `W(C, p) = ∑_{2i + j ≤ L} W_{i, j} C^i p^j` into the `L + 1` `p`-coefficients
`[Q_0(C), …, Q_L(C)]` in `TM2`, hoisting all `C`-dependence outside the `k`-loop! -/
def WPolyI.collapseC_TM2 (S L : ℕ) (hI : SInterval) (W : WPolyI) (cTM : TM2) : List TM2 :=
  TM2.strictList (TM2.powListF S hI cTM (L / 2)) fun cPows =>
    (List.range (L + 1)).map fun j => WPolyI.collapseRowC_TM2 S L W cPows j

/-- 1D Horner evaluation of `∑_{j=0}^{L} Q_j * p^j` in `TM2` using `TM2.mulF`
(only `L` multiplications per radial term `k`). -/
def TM2.hornerF (S : ℕ) (hI : SInterval) (qs : List TM2) (pTM : TM2) : TM2 :=
  let rec go : List TM2 → TM2 → TM2
    | [], acc => acc
    | q :: rest, acc =>
      ((acc.mulF S hI pTM).add q).strict fun acc' => go rest acc'
  go qs.reverse TM2.zero

private theorem TM2.hornerF_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {pTM : TM2} {pFun : ℝ → ℝ} (hp : pTM.Mem S h pFun) :
    ∀ (l : List TM2) (fs : ℕ → ℝ → ℝ),
      (∀ k < l.length, (l.getD k TM2.zero).Mem S h (fs k)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (TM2.hornerF.go S hI pTM l acc).Mem S h
        (fun t => g t * pFun t ^ l.length +
          ∑ k ∈ Finset.range l.length, fs k t * pFun t ^ (l.length - 1 - k)) := by
  intro l
  induction l with
  | nil =>
    intro fs _ acc g hacc
    simpa [TM2.hornerF.go] using hacc
  | cons q rest ih =>
    intro fs hfs acc g hacc
    unfold TM2.hornerF.go
    simp only [TM2.strict_eq]
    have hq : q.Mem S h (fs 0) := by
      have := hfs 0 (Nat.zero_lt_succ _)
      simpa using this
    have hacc' := TM2.mem_add (TM2.mem_mulF hS hh hacc hp) hq
    have hrest : ∀ k < rest.length, (rest.getD k TM2.zero).Mem S h (fun t => fs (k + 1) t) := by
      intro k hk
      have := hfs (k + 1) (Nat.succ_lt_succ hk)
      simpa using this
    have hrec := ih (fun k => fs (k + 1)) hrest _ _ hacc'
    convert hrec using 1
    ext t
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hcongr : ∑ k ∈ Finset.range rest.length,
        fs (k + 1) t * pFun t ^ (rest.length - (k + 1)) =
        ∑ k ∈ Finset.range rest.length, fs (k + 1) t * pFun t ^ (rest.length - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2; omega
    rw [hcongr]
    ring

/-- **Soundness of `C`-hoisted `WPolyI` evaluation in `TM2`:** if `W` encloses `f(C, p)` with
weighted degree `L`, then `TM2.hornerF S hI (W.collapseC_TM2 S L hI cTM) pTM` encloses
`t ↦ f (cFun t) (pFun t)` on `[0, h]`. -/
theorem WPolyEncloses.evalCollapsed_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {W : WPolyI} {f : ℝ → ℝ → ℝ} (hW : WPolyEncloses S L W f)
    {cTM pTM : TM2} {cFun pFun : ℝ → ℝ} (hc : cTM.Mem S h cFun) (hp : pTM.Mem S h pFun) :
    (TM2.hornerF S hI (W.collapseC_TM2 S L hI cTM) pTM).Mem S h (fun t => f (cFun t) (pFun t)) := by
  rcases hW with ⟨_, a, ha, hf⟩
  have hcP := TM2.powListF_spec hS hh hc (L / 2)
  set qs := W.collapseC_TM2 S L hI cTM
  have hqs_len : qs.length = L + 1 := by
    simp [qs, WPolyI.collapseC_TM2]
  have hqs_mem : ∀ j < L + 1, (qs.getD j TM2.zero).Mem S h
      (fun t => ∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) := by
    intro j hj
    have hjle : j ≤ L := by omega
    have hget : qs.getD j TM2.zero =
        WPolyI.collapseRowC_TM2 S L W (TM2.powListF S hI cTM (L / 2)) j := by
      simp only [qs, WPolyI.collapseC_TM2, TM2.strictList_eq, List.getD_eq_getElem?_getD]
      have hlen : j < ((List.range (L + 1)).map fun j =>
          WPolyI.collapseRowC_TM2 S L W (TM2.powListF S hI cTM (L / 2)) j).length := by
        simp [hj]
      rw [List.getElem?_eq_getElem hlen]
      simp
    rw [hget]
    unfold WPolyI.collapseRowC_TM2
    have hgo := WPolyI.collapseRowC_go_mem hS ha hcP.2 hjle ((L - j) / 2) (by omega)
      TM2.zero (fun _ => 0) (TM2.mem_zero S h)
    simpa using hgo
  have hrev_len : qs.reverse.length = L + 1 := by simp [hqs_len]
  have hrev_mem : ∀ k < qs.reverse.length, (qs.reverse.getD k TM2.zero).Mem S h
      (fun t => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i) := by
    intro k hk
    have hkL : k < L + 1 := by omega
    have hget : qs.reverse.getD k TM2.zero = qs.getD (L - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega : L - k < qs.length)]
      simp only [Option.getD_some, List.getElem_reverse]
      congr 1; omega
    rw [hget]
    exact hqs_mem (L - k) (by omega)
  have hhor := TM2.hornerF_go_mem hS hh hp qs.reverse
    (fun k t => ∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i)
    hrev_mem TM2.zero (fun _ => 0) (TM2.mem_zero S h)
  unfold TM2.hornerF
  convert hhor using 1
  ext t
  rw [hf (cFun t) (pFun t), hrev_len]
  simp only [zero_mul, zero_add]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * pFun t ^ j.1) else 0)]
  have hswap : (∑ i ∈ Finset.range (L / 2 + 1), ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (cFun t ^ i * pFun t ^ j.1) else 0) =
      ∑ j ∈ Finset.range (L + 1),
        (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * pFun t ^ j := by
    conv_lhs =>
      arg 2; ext i
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L then a i j * (cFun t ^ i * pFun t ^ j) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j ≤ L := by simp only [Finset.mem_range] at hj; omega
    rw [Finset.sum_mul]
    have hsub : Finset.range ((L - j) / 2 + 1) ⊆ Finset.range (L / 2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hi; omega
      simp only [hi', ↓reduceIte]; ring
    · intro i hi hni
      have hgt : ¬ (2 * i + j ≤ L) := by
        simp only [Finset.mem_range] at hi hni; omega
      simp only [hgt, ↓reduceIte]
  rw [hswap]
  have hrev_sum : (∑ j ∈ Finset.range (L + 1),
      (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * pFun t ^ j) =
      ∑ k ∈ Finset.range (L + 1),
        (∑ i ∈ Finset.range ((L - (L - k)) / 2 + 1), a i (L - k) * cFun t ^ i) *
          pFun t ^ (L + 1 - 1 - k) := by
    rw [← Finset.sum_range_reflect (fun j =>
      (∑ i ∈ Finset.range ((L - j) / 2 + 1), a i j * cFun t ^ i) * pFun t ^ j) (L + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_sub_cancel]
  exact hrev_sum

/-- Inner `j`-loop helper for `WPolyI.evalI`. -/
def WPolyI.evalI_goJ (S : ℕ) (W : WPolyI) (pPows : List SInterval) (i : ℕ)
    (ci : SInterval) : ℕ → SInterval → SInterval
  | 0, accJ =>
    accJ.add (((W.coeff i 0).mulF S ci).mulF S (pPows.getD 0 SInterval.zero))
  | j' + 1, accJ =>
    let term := ((W.coeff i (j' + 1)).mulF S ci).mulF S (pPows.getD (j' + 1) SInterval.zero)
    (accJ.add term).strict fun a => WPolyI.evalI_goJ S W pPows i ci j' a

/-- Outer `i`-loop helper for `WPolyI.evalI`. -/
def WPolyI.evalI_goI (S L : ℕ) (W : WPolyI) (cPows pPows : List SInterval) :
    ℕ → SInterval → SInterval
  | 0, acc =>
    WPolyI.evalI_goJ S W pPows 0 (cPows.getD 0 SInterval.zero) (L - 2 * 0) acc
  | i' + 1, acc =>
    let ci := cPows.getD (i' + 1) SInterval.zero
    let acc' := WPolyI.evalI_goJ S W pPows (i' + 1) ci (L - 2 * (i' + 1)) acc
    acc'.strict fun a => WPolyI.evalI_goI S L W cPows pPows i' a

/-- Plain `SInterval` evaluation of a `WPolyI` at fixed intervals `(cI, pI)` (for fast isolated
`2 × 2` checks without `TM2` overhead). -/
def WPolyI.evalI (S L : ℕ) (W : WPolyI) (cI pI : SInterval) : SInterval :=
  let cPows := SInterval.powList S cI (L / 2)
  let pPows := SInterval.powList S pI L
  WPolyI.evalI_goI S L W cPows pPows (L / 2) SInterval.zero

private theorem SInterval.powList_mem {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (n : ℕ) :
    ∀ k ≤ n, (I.powList S n).getD k SInterval.zero |>.Mem S (x ^ k) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [SInterval.powList] using SInterval.mem_ofInt hS 1
  | succ n ih =>
    intro k hk
    unfold SInterval.powList
    have hlen : (I.powList S n).length = n + 1 := by
      clear ih hk; induction n with
      | zero => rfl
      | succ m ihm => simp [SInterval.powList, ihm]
    by_cases hkn : k ≤ n
    · have hlt : k < (I.powList S n).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hm := SInterval.mem_mul hS (ih n le_rfl) hx
      simpa [pow_succ] using hm

private theorem WPolyI.evalI_goJ_mem {S L : ℕ} (hS : 0 < S) {W : WPolyI} {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 2 * i + j ≤ L → (W.coeff i j).Mem S (a i j))
    {pPows : List SInterval} {C p : ℝ}
    {i : ℕ} {ci : SInterval} (hci : ci.Mem S (C ^ i))
    (hp : ∀ j ≤ L, (pPows.getD j SInterval.zero).Mem S (p ^ j)) :
    ∀ j : ℕ, 2 * i + j ≤ L → ∀ (acc : SInterval) (v : ℝ), acc.Mem S v →
      (WPolyI.evalI_goJ S W pPows i ci j acc).Mem S
        (v + ∑ k ∈ Finset.range (j + 1), a i k * (C ^ i * p ^ k)) := by
  intro j
  induction j with
  | zero =>
    intro hij acc v hacc
    unfold WPolyI.evalI_goJ
    have hterm := SInterval.mem_mulF hS (SInterval.mem_mulF hS (ha i 0 hij) hci) (hp 0 (by omega))
    have hadd := SInterval.mem_add hacc hterm
    simpa [Finset.sum_range_one, mul_assoc] using hadd
  | succ j ih =>
    intro hij acc v hacc
    unfold WPolyI.evalI_goJ
    simp only [SInterval.strict_eq]
    have hterm := SInterval.mem_mulF hS (SInterval.mem_mulF hS (ha i (j + 1) hij) hci)
      (hp (j + 1) (by omega))
    have hacc' := SInterval.mem_add hacc hterm
    have hrec := ih (by omega) _ _ hacc'
    convert hrec using 1
    rw [Finset.sum_range_succ]; ring

private theorem WPolyI.evalI_goI_mem {S L : ℕ} (hS : 0 < S) {W : WPolyI} {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 2 * i + j ≤ L → (W.coeff i j).Mem S (a i j))
    {cPows pPows : List SInterval} {C p : ℝ}
    (hc : ∀ i ≤ L / 2, (cPows.getD i SInterval.zero).Mem S (C ^ i))
    (hp : ∀ j ≤ L, (pPows.getD j SInterval.zero).Mem S (p ^ j)) :
    ∀ i : ℕ, i ≤ L / 2 → ∀ (acc : SInterval) (v : ℝ), acc.Mem S v →
      (WPolyI.evalI_goI S L W cPows pPows i acc).Mem S
        (v + ∑ r ∈ Finset.range (i + 1),
          ∑ j ∈ Finset.range (L - 2 * r + 1), a r j * (C ^ r * p ^ j)) := by
  intro i
  induction i with
  | zero =>
    intro hi acc v hacc
    unfold WPolyI.evalI_goI
    have hj := WPolyI.evalI_goJ_mem hS ha (hc 0 hi) hp (L - 2 * 0) (by omega) acc v hacc
    simpa [Finset.sum_range_one] using hj
  | succ i ih =>
    intro hi acc v hacc
    unfold WPolyI.evalI_goI
    simp only [SInterval.strict_eq]
    have hj := WPolyI.evalI_goJ_mem hS ha (hc (i + 1) hi) hp (L - 2 * (i + 1)) (by omega) acc v hacc
    have hrec := ih (by omega) _ _ hj
    convert hrec using 1
    rw [Finset.sum_range_succ]; ring

theorem WPolyEncloses.evalI_mem {S L : ℕ} (hS : 0 < S) {W : WPolyI} {f : ℝ → ℝ → ℝ}
    (hW : WPolyEncloses S L W f) {cI pI : SInterval} {C p : ℝ}
    (hc : cI.Mem S C) (hp : pI.Mem S p) :
    (W.evalI S L cI pI).Mem S (f C p) := by
  rcases hW with ⟨_, a, ha, hf⟩
  have hcP := SInterval.powList_mem hS hc (L / 2)
  have hpP := SInterval.powList_mem hS hp L
  have hgo := WPolyI.evalI_goI_mem hS ha hcP hpP (L / 2) le_rfl SInterval.zero 0
    (SInterval.mem_zero S)
  unfold WPolyI.evalI
  convert hgo using 1
  rw [hf C p, zero_add]
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if 2 * i + j.1 ≤ L then a i j.1 * (C ^ i * p ^ j.1) else 0)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiL : i ≤ L / 2 := by simp only [Finset.mem_range] at hi; omega
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if 2 * i + j ≤ L then a i j * (C ^ i * p ^ j) else 0)]
  have hsub : Finset.range (L - 2 * i + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : 2 * i + j ≤ L := by simp only [Finset.mem_range] at hj; omega
    simp only [hj', ↓reduceIte]
  · intro j hj hnj
    have hgt : ¬ (2 * i + j ≤ L) := by simp only [Finset.mem_range] at hj hnj; omega
    simp only [hgt, ↓reduceIte]

end WPolyI_TM2

/-! ## D. `O(K)` 1D Diagonal Radial ODE in `TM2` & `SInterval` -/

section DiagODETM2

/-- `TM2` evaluator for `casimir3d Δ ℓ = Δ(Δ - 3) + ℓ(ℓ + 1)` using `TM2.mulF`. -/
def casimir3dTM2F (S : ℕ) (hI : SInterval) (ΔTM : TM2) (ℓ : ℕ) : TM2 :=
  let d3 := ΔTM.sub (TM2.ofInt S 3)
  let cℓ := TM2.ofInt S ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  ((ΔTM.mulF S hI d3).add cℓ).strict fun r => r

theorem casimir3dTM2F_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun) (ℓ : ℕ) :
    (casimir3dTM2F S hI ΔTM ℓ).Mem S h (fun t => casimir3d (ΔFun t) ℓ) := by
  unfold casimir3dTM2F
  simp only [TM2.strict_eq]
  have hm := TM2.mem_add
    (TM2.mem_mulF hS hh hΔ (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 3)))
    (TM2.mem_ofInt hS h ((ℓ * (ℓ + 1) : ℕ) : ℤ))
  convert hm using 1
  ext t; unfold casimir3d; push_cast; ring

/-- `TM2` evaluator for `c₄ = (Δ - 1)(Δ - 2) ℓ(ℓ + 1)`. -/
def diagODEC4TM2 (S : ℕ) (hI : SInterval) (ΔTM : TM2) (ℓ : ℕ) : TM2 :=
  let d1 := ΔTM.sub (TM2.ofInt S 1)
  let d2 := ΔTM.sub (TM2.ofInt S 2)
  let prod := d1.mulF S hI d2
  (prod.smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)).strict fun r => r

theorem diagODEC4TM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun) (ℓ : ℕ) :
    (diagODEC4TM2 S hI ΔTM ℓ).Mem S h (fun t => diagODEC4 (ΔFun t) ℓ) := by
  unfold diagODEC4TM2
  simp only [TM2.strict_eq]
  have hm := TM2.mem_smulInt ((ℓ * (ℓ + 1) : ℕ) : ℤ)
    (TM2.mem_mulF hS hh (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 1))
      (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 2)))
  convert hm using 1
  ext t; unfold diagODEC4; push_cast; ring

/-- `TM2` evaluator for `diagODER0 r c2 c4` (`twoC2 = 2 * c2 = casimir3d Δ ℓ`). -/
def diagODER0TM2 (S : ℕ) (hI : SInterval) (rTM twoC2 c4 : TM2) : TM2 :=
  let r1 := rTM.sub (TM2.ofInt S 1)
  let r2 := rTM.sub (TM2.ofInt S 2)
  let r3 := rTM.sub (TM2.ofInt S 3)
  let r12 := r1.mulF S hI r2
  let r03 := rTM.mulF S hI r3
  let t1 := r03.mulF S hI r12
  let t2 := twoC2.mulF S hI r12
  ((t1.sub t2).add c4).strict fun r => r

theorem diagODER0TM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {rTM twoC2 c4 : TM2} {rF c2F c4F : ℝ → ℝ}
    (hr : rTM.Mem S h rF) (hc2 : twoC2.Mem S h (fun t => 2 * c2F t)) (hc4 : c4.Mem S h c4F) :
    (diagODER0TM2 S hI rTM twoC2 c4).Mem S h (fun t => diagODER0 (rF t) (c2F t) (c4F t)) := by
  unfold diagODER0TM2
  simp only [TM2.strict_eq]
  have hr12 := TM2.mem_mulF hS hh (TM2.mem_sub hr (TM2.mem_ofInt hS h 1))
    (TM2.mem_sub hr (TM2.mem_ofInt hS h 2))
  have hr03 := TM2.mem_mulF hS hh hr (TM2.mem_sub hr (TM2.mem_ofInt hS h 3))
  have hm := TM2.mem_add (TM2.mem_sub (TM2.mem_mulF hS hh hr03 hr12)
    (TM2.mem_mulF hS hh hc2 hr12)) hc4
  convert hm using 1
  ext t; unfold diagODER0; ring

/-- `TM2` evaluator for `diagODER2 r c2 c4` (`twoC2 = 2 * c2 = casimir3d Δ ℓ`). -/
def diagODER2TM2 (S : ℕ) (hI : SInterval) (rTM twoC2 c4 : TM2) : TM2 :=
  let r1 := rTM.sub (TM2.ofInt S 1)
  let u := rTM.mulF S hI r1
  let t1 := (u.mulF S hI (u.add (TM2.ofInt S 2))).smulInt (-3)
  let t2 := twoC2.mulF S hI ((u.smulInt 3).add (TM2.ofInt S 2))
  ((t1.add t2).sub (c4.smulInt 3)).strict fun r => r

theorem diagODER2TM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {rTM twoC2 c4 : TM2} {rF c2F c4F : ℝ → ℝ}
    (hr : rTM.Mem S h rF) (hc2 : twoC2.Mem S h (fun t => 2 * c2F t)) (hc4 : c4.Mem S h c4F) :
    (diagODER2TM2 S hI rTM twoC2 c4).Mem S h (fun t => diagODER2 (rF t) (c2F t) (c4F t)) := by
  unfold diagODER2TM2
  simp only [TM2.strict_eq]
  have hu := TM2.mem_mulF hS hh hr (TM2.mem_sub hr (TM2.mem_ofInt hS h 1))
  have ht1 := TM2.mem_smulInt (-3) (TM2.mem_mulF hS hh hu (TM2.mem_add hu (TM2.mem_ofInt hS h 2)))
  have ht2 := TM2.mem_mulF hS hh hc2 (TM2.mem_add (TM2.mem_smulInt 3 hu) (TM2.mem_ofInt hS h 2))
  have hm := TM2.mem_sub (TM2.mem_add ht1 ht2) (TM2.mem_smulInt 3 hc4)
  convert hm using 1
  ext t; unfold diagODER2; ring

/-- `TM2` evaluator for the factored indicial pivot
`n (2Δ + n - 3) (Δ + n - ℓ - 2) (Δ + n + ℓ - 1)`. -/
def diagODEPivotTM2 (S : ℕ) (hI : SInterval) (ΔTM : TM2) (ℓ n : ℕ) : TM2 :=
  let f2 := (ΔTM.smulInt 2).add (TM2.ofInt S ((n : ℤ) - 3))
  let f3 := ΔTM.add (TM2.ofInt S ((n : ℤ) - (ℓ : ℤ) - 2))
  let f4 := ΔTM.add (TM2.ofInt S ((n : ℤ) + (ℓ : ℤ) - 1))
  let p23 := f2.mulF S hI f3
  let p234 := p23.mulF S hI f4
  (p234.smulInt (n : ℤ)).strict fun r => r

theorem diagODEPivotTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun) (ℓ n : ℕ) :
    (diagODEPivotTM2 S hI ΔTM ℓ n).Mem S h
      (fun t => diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ)) := by
  unfold diagODEPivotTM2
  simp only [TM2.strict_eq]
  have hf2 := TM2.mem_add (TM2.mem_smulInt 2 hΔ) (TM2.mem_ofInt hS h ((n : ℤ) - 3))
  have hf3 := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) - (ℓ : ℤ) - 2))
  have hf4 := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) + (ℓ : ℤ) - 1))
  have hm := TM2.mem_smulInt (n : ℤ) (TM2.mem_mulF hS hh (TM2.mem_mulF hS hh hf2 hf3) hf4)
  convert hm using 1
  ext t; rw [diagODER0_eq_pivot]; push_cast; ring

/-- Recursive loop helper for `evenDiagODECoeffsTM2`. -/
def evenDiagODECoeffsTM2_go (S : ℕ) (hI : SInterval) (ΔTM twoC2 c4 : TM2)
    (ℓ K' : ℕ) : ℕ → List TM2 → List TM2 × Bool
  | 0, acc => (acc.reverse, true)
  | rem + 1, acc =>
    let cur := K' - rem
    let n := 2 * cur
    let cPrev1 := acc.getD 0 TM2.zero
    let r2 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))
    let term1 := (diagODER2TM2 S hI r2 twoC2 c4).mulF S hI cPrev1
    let term2 := if 2 ≤ cur then
      let cPrev2 := acc.getD 1 TM2.zero
      let r4 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))
      (diagODER2TM2 S hI r4.neg twoC2 c4).neg.mulF S hI cPrev2
    else TM2.zero
    let term3 := if 3 ≤ cur then
      let cPrev3 := acc.getD 2 TM2.zero
      let r6 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))
      (diagODER0TM2 S hI r6.neg twoC2 c4).neg.mulF S hI cPrev3
    else TM2.zero
    let rhs := (term1.add term2).add term3
    let piv := diagODEPivotTM2 S hI ΔTM ℓ n
    match rhs.neg.divF S hI piv with
    | (ck, ok) =>
      if ok then ck.strict fun ck => evenDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 ℓ K' rem (ck :: acc)
      else ([], false)

/-- `O(K)` 3-term even diagonal radial ODE solver in `TM2`, returning `(coeffs, ok)` where
`coeffs` has length `K` enclosing `[evenDiagODECoeff Δ ℓ 0, …, evenDiagODECoeff Δ ℓ (K - 1)]`. -/
def evenDiagODECoeffsTM2 (S : ℕ) (hI : SInterval) (ΔTM twoC2 c4 : TM2) (ℓ K : ℕ) :
    List TM2 × Bool :=
  match K with
  | 0 => ([], true)
  | K' + 1 => evenDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 ℓ K' K' [TM2.ofInt S 1]

private theorem evenDiagODECoeffsTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K' : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ)) :
    ∀ (rem : ℕ), rem ≤ K' → ∀ (acc : List TM2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i TM2.zero).Mem S h
        (fun t => evenDiagODECoeff (ΔFun t) ℓ (K' - rem - i))) →
      (evenDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 ℓ K' rem acc).2 = true →
      (evenDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ k ≤ K', ((evenDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 ℓ K' rem acc).1.getD k TM2.zero).Mem S h
        (fun t => evenDiagODECoeff (ΔFun t) ℓ k) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc hlen hmem _
    unfold evenDiagODECoeffsTM2_go
    have hlen' : acc.length = K' + 1 := by omega
    refine ⟨by simp [hlen'], fun k hk => ?_⟩
    have hget : acc.reverse.getD k TM2.zero = acc.getD (K' - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen']; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen', Nat.add_sub_cancel]
    rw [hget]
    have hm := hmem (K' - k) (by omega)
    have hid : K' - 0 - (K' - k) = k := by omega
    rwa [hid] at hm
  | succ rem ih =>
    intro hrem acc hlen hmem hok
    unfold evenDiagODECoeffsTM2_go at hok ⊢
    dsimp only at hok ⊢
    set cur := K' - rem
    have hcur_pos : 1 ≤ cur := by omega
    set r2 := ΔTM.add (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 2))
    set term1 := (diagODER2TM2 S hI r2 twoC2 c4).mulF S hI (acc.getD 0 TM2.zero)
    set term2 := if 2 ≤ cur then
      (diagODER2TM2 S hI (ΔTM.add (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).neg twoC2 c4).neg.mulF
        S hI (acc.getD 1 TM2.zero)
      else TM2.zero
    set term3 := if 3 ≤ cur then
      (diagODER0TM2 S hI (ΔTM.add (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).neg twoC2 c4).neg.mulF
        S hI (acc.getD 2 TM2.zero)
      else TM2.zero
    set rhs := (term1.add term2).add term3
    set piv := diagODEPivotTM2 S hI ΔTM ℓ (2 * cur)
    have hdiv_ok : (rhs.neg.divF S hI piv).2 = true := by
      cases h : rhs.neg.divF S hI piv with
      | mk ck ok =>
        rw [h] at hok
        cases ok
        · simp at hok
        · rfl
    have h1 : term1.Mem S h (fun t => diagODER2 (ΔFun t + 2 * (cur : ℝ) - 2)
        (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
        evenDiagODECoeff (ΔFun t) ℓ (cur - 1)) := by
      have hr2 : r2.Mem S h (fun t => ΔFun t + 2 * (cur : ℝ) - 2) := by
        have := TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 2))
        convert this using 1; ext t; push_cast; ring
      have hc1 := hmem 0 (by omega)
      have hi1 : K' - (rem + 1) - 0 = cur - 1 := by omega
      rw [hi1] at hc1
      exact TM2.mem_mulF hS hh (diagODER2TM2_mem hS hh hr2 hc2 hc4) hc1
    have h2 : term2.Mem S h (fun t => if 2 ≤ cur then
        diagODER4 (ΔFun t + 2 * (cur : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
          evenDiagODECoeff (ΔFun t) ℓ (cur - 2) else 0) := by
      dsimp only [term2]
      split_ifs with h2c
      · have hr4 : (ΔTM.add (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 4))).neg.Mem S h
            (fun t => -(ΔFun t + 2 * (cur : ℝ) - 4)) := by
          have := TM2.mem_neg (TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 4)))
          convert this using 1; ext t; push_cast; ring
        have hc2' := hmem 1 (by omega)
        have hi2 : K' - (rem + 1) - 1 = cur - 2 := by omega
        rw [hi2] at hc2'
        have hm := TM2.mem_mulF hS hh (TM2.mem_neg (diagODER2TM2_mem hS hh hr4 hc2 hc4)) hc2'
        convert hm using 1; ext t; unfold diagODER4; rfl
      · exact TM2.mem_zero S h
    have h3 : term3.Mem S h (fun t => if 3 ≤ cur then
        diagODER6 (ΔFun t + 2 * (cur : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) *
          evenDiagODECoeff (ΔFun t) ℓ (cur - 3) else 0) := by
      dsimp only [term3]
      split_ifs with h3c
      · have hr6 : (ΔTM.add (TM2.ofInt S (((2 * cur : ℕ) : ℤ) - 6))).neg.Mem S h
            (fun t => -(ΔFun t + 2 * (cur : ℝ) - 6)) := by
          have := TM2.mem_neg (TM2.mem_add hΔ (TM2.mem_ofInt hS h (((2 * cur : ℕ) : ℤ) - 6)))
          convert this using 1; ext t; push_cast; ring
        have hc3' := hmem 2 (by omega)
        have hi3 : K' - (rem + 1) - 2 = cur - 3 := by omega
        rw [hi3] at hc3'
        have hm := TM2.mem_mulF hS hh (TM2.mem_neg (diagODER0TM2_mem hS hh hr6 hc2 hc4)) hc3'
        convert hm using 1; ext t; unfold diagODER6; rfl
      · exact TM2.mem_zero S h
    have hrhs := TM2.mem_add (TM2.mem_add h1 h2) h3
    have hpiv := diagODEPivotTM2_mem hS hh hΔ ℓ (2 * cur)
    have hck_raw := TM2.mem_divF hS hh (TM2.mem_neg hrhs) hpiv hdiv_ok
    have hck : (rhs.neg.divF S hI piv).1.Mem S h (fun t => evenDiagODECoeff (ΔFun t) ℓ cur) := by
      convert hck_raw using 1
      ext t
      obtain ⟨m, hm⟩ : ∃ m, cur = m + 1 := ⟨cur - 1, by omega⟩
      rw [hm]
      have hs2 : m + 1 - 2 = m - 1 := by omega
      have hs3 : m + 1 - 3 = m - 2 := by omega
      rw [evenDiagODECoeff]
      simp only [Nat.add_sub_cancel, hs2, hs3, Nat.cast_mul, Nat.cast_ofNat]
    cases hd : rhs.neg.divF S hI piv with
    | mk ck ok =>
      rw [hd] at hdiv_ok hck hok
      dsimp only at hdiv_ok hck
      subst hdiv_ok
      simp only [↓reduceIte, TM2.strict_eq] at hok ⊢
      refine ih (by omega) (ck :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero =>
        simpa [cur] using hck
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
        rw [hid] at hj
        simpa using hj

/-- Soundness of `evenDiagODECoeffsTM2`. -/
theorem evenDiagODECoeffsTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {ΔTM twoC2 c4 : TM2} {ΔFun : ℝ → ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hok : (evenDiagODECoeffsTM2 S hI ΔTM twoC2 c4 ℓ K).2 = true) :
    ∀ k < K, ((evenDiagODECoeffsTM2 S hI ΔTM twoC2 c4 ℓ K).1.getD k TM2.zero).Mem S h
      (fun t => evenDiagODECoeff (ΔFun t) ℓ k) := by
  unfold evenDiagODECoeffsTM2 at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K' =>
    have h0 : ∀ i < ([TM2.ofInt S 1] : List TM2).length,
        (([TM2.ofInt S 1] : List TM2).getD i TM2.zero).Mem S h
          (fun t => evenDiagODECoeff (ΔFun t) ℓ (K' - K' - i)) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [evenDiagODECoeff] using TM2.mem_ofInt hS h 1
    have hres := evenDiagODECoeffsTM2_go_mem hS hh ℓ K' hΔ hc2 hc4 K' le_rfl [TM2.ofInt S 1]
      (by simp) h0 hok
    intro k hk
    exact hres.2 k (by omega)

/-- Single-step RHS evaluator of the 7-term odd reflection-positive diagonal ODE in `TM2`
from reversed accumulator `acc` (`acc[0] = c_{n-1}, …, acc[6] = c_{n-7}`). -/
def oddRpDiagODERHSTM2 (S : ℕ) (hI : SInterval) (ΔTM twoC2 c4 PTM : TM2)
    (n : ℕ) (acc : List TM2) : TM2 :=
  let r1 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))
  let r1m1 := r1.sub (TM2.ofInt S 1)
  let c1 := (diagODER0TM2 S hI r1 twoC2 c4).neg.add
    ((PTM.smulInt 16).mulF S hI (r1m1.mulF S hI r1m1))
  let t1 := c1.mulF S hI (acc.getD 0 TM2.zero)
  let t2 := if 2 ≤ n then
    let r2 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))
    let c2 := (diagODER2TM2 S hI r2 twoC2 c4).add
      ((PTM.smulInt 16).mulF S hI ((r2.mulF S hI r2).sub (TM2.ofInt S 1)))
    c2.mulF S hI (acc.getD 1 TM2.zero)
  else TM2.zero
  let t3 := if 3 ≤ n then
    let r3 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))
    let q3 := ((r3.mulF S hI r3).sub r3).add (TM2.ofInt S 2)
    let c3 := (diagODER2TM2 S hI r3 twoC2 c4).neg.sub ((PTM.smulInt 32).mulF S hI q3)
    c3.mulF S hI (acc.getD 2 TM2.zero)
  else TM2.zero
  let t4 := if 4 ≤ n then
    let r4 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))
    let q4 := ((r4.mulF S hI r4).add r4).add (TM2.ofInt S 2)
    let c4' := (diagODER2TM2 S hI r4.neg twoC2 c4).neg.sub ((PTM.smulInt 32).mulF S hI q4)
    c4'.mulF S hI (acc.getD 3 TM2.zero)
  else TM2.zero
  let t5 := if 5 ≤ n then
    let r5 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))
    let c5 := (diagODER2TM2 S hI r5.neg twoC2 c4).add
      ((PTM.smulInt 16).mulF S hI ((r5.mulF S hI r5).sub (TM2.ofInt S 1)))
    c5.mulF S hI (acc.getD 4 TM2.zero)
  else TM2.zero
  let t6 := if 6 ≤ n then
    let r6 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))
    let r6p1 := r6.add (TM2.ofInt S 1)
    let c6 := (diagODER0TM2 S hI r6.neg twoC2 c4).neg.add
      ((PTM.smulInt 16).mulF S hI (r6p1.mulF S hI r6p1))
    c6.mulF S hI (acc.getD 5 TM2.zero)
  else TM2.zero
  let t7 := if 7 ≤ n then
    let r7 := ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))
    (diagODER0TM2 S hI r7.neg twoC2 c4).mulF S hI (acc.getD 6 TM2.zero)
  else TM2.zero
  ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).strict fun r => r

private theorem oddRpDiagODERHSTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM twoC2 c4 PTM : TM2} {ΔFun : ℝ → ℝ} {P : ℝ} {ℓ n : ℕ} (hn : 1 ≤ n)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hP : PTM.Mem S h (fun _ => P))
    {acc : List TM2} {cFun : ℝ → ℕ → ℝ}
    (hacc : ∀ i < 7, i < n → (acc.getD i TM2.zero).Mem S h (fun t => cFun t (n - 1 - i))) :
    (oddRpDiagODERHSTM2 S hI ΔTM twoC2 c4 PTM n acc).Mem S h
      (fun t => oddRpDiagODERHS (ΔFun t) ℓ P (cFun t) n) := by
  unfold oddRpDiagODERHSTM2
  simp only [TM2.strict_eq]
  have hsh : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).Mem S h
      (fun t => ΔFun t + (n : ℝ) - (d : ℝ)) := fun d => by
    have := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((n : ℤ) - (d : ℤ)))
    convert this using 1; ext t; push_cast; ring
  have hshNeg : ∀ d : ℕ, (ΔTM.add (TM2.ofInt S ((n : ℤ) - (d : ℤ)))).neg.Mem S h
      (fun t => -(ΔFun t + (n : ℝ) - (d : ℝ))) := fun d => TM2.mem_neg (hsh d)
  have ht1 : (((diagODER0TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))) twoC2 c4).neg.add
      ((PTM.smulInt 16).mulF S hI
        (((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1)).mulF S hI
          ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 1))).sub (TM2.ofInt S 1))))).mulF S hI
      (acc.getD 0 TM2.zero)).Mem S h
      (fun t => (-diagODER0 (ΔFun t + (n : ℝ) - 1) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) +
        16 * P * (ΔFun t + (n : ℝ) - 1 - 1) ^ 2) * cFun t (n - 1)) := by
    have hr1 := hsh 1
    have hr1m1 := TM2.mem_sub hr1 (TM2.mem_ofInt hS h 1)
    have hsq := TM2.mem_mulF hS hh hr1m1 hr1m1
    have hc1 := TM2.mem_add (TM2.mem_neg (diagODER0TM2_mem hS hh hr1 hc2 hc4))
      (TM2.mem_mulF hS hh (TM2.mem_smulInt 16 hP) hsq)
    have hm := TM2.mem_mulF hS hh hc1 (hacc 0 (by omega) hn)
    convert hm using 1; ext t; simp only [Nat.sub_zero]; push_cast; ring
  have ht2 : (if 2 ≤ n then
      ((diagODER2TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))) twoC2 c4).add
        ((PTM.smulInt 16).mulF S hI
          (((ΔTM.add (TM2.ofInt S ((n : ℤ) - 2))).mulF S hI
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 2)))).sub (TM2.ofInt S 1)))).mulF S hI
        (acc.getD 1 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 2 ≤ n then (diagODER2 (ΔFun t + (n : ℝ) - 2) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * ((ΔFun t + (n : ℝ) - 2) ^ 2 - 1)) * cFun t (n - 2)
        else 0) := by
    split_ifs with h2
    · have hr2 := hsh 2
      have hsq := TM2.mem_sub (TM2.mem_mulF hS hh hr2 hr2) (TM2.mem_ofInt hS h 1)
      have hc := TM2.mem_add (diagODER2TM2_mem hS hh hr2 hc2 hc4)
        (TM2.mem_mulF hS hh (TM2.mem_smulInt 16 hP) hsq)
      have hm := TM2.mem_mulF hS hh hc (hacc 1 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 1 = n - 2 by omega]; push_cast; ring
    · exact TM2.mem_zero S h
  have ht3 : (if 3 ≤ n then
      ((diagODER2TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))) twoC2 c4).neg.sub
        ((PTM.smulInt 32).mulF S hI
          ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 3))).mulF S hI
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).sub
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 3)))).add (TM2.ofInt S 2)))).mulF S hI
        (acc.getD 2 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 3 ≤ n then (-diagODER2 (ΔFun t + (n : ℝ) - 3) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * P * ((ΔFun t + (n : ℝ) - 3) ^ 2 -
        (ΔFun t + (n : ℝ) - 3) + 2)) * cFun t (n - 3) else 0) := by
    split_ifs with h3
    · have hr3 := hsh 3
      have hq := TM2.mem_add (TM2.mem_sub (TM2.mem_mulF hS hh hr3 hr3) hr3) (TM2.mem_ofInt hS h 2)
      have hc := TM2.mem_sub (TM2.mem_neg (diagODER2TM2_mem hS hh hr3 hc2 hc4))
        (TM2.mem_mulF hS hh (TM2.mem_smulInt 32 hP) hq)
      have hm := TM2.mem_mulF hS hh hc (hacc 2 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 2 = n - 3 by omega]; push_cast; ring
    · exact TM2.mem_zero S h
  have ht4 : (if 4 ≤ n then
      ((diagODER2TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).neg twoC2 c4).neg.sub
        ((PTM.smulInt 32).mulF S hI
          ((((ΔTM.add (TM2.ofInt S ((n : ℤ) - 4))).mulF S hI
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 4)))).add (TM2.ofInt S 2)))).mulF S hI
        (acc.getD 3 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 4 ≤ n then (diagODER4 (ΔFun t + (n : ℝ) - 4) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) - 32 * P * ((ΔFun t + (n : ℝ) - 4) ^ 2 +
        (ΔFun t + (n : ℝ) - 4) + 2)) * cFun t (n - 4) else 0) := by
    split_ifs with h4
    · have hr4 := hsh 4
      have hr4n := hshNeg 4
      have hq := TM2.mem_add (TM2.mem_add (TM2.mem_mulF hS hh hr4 hr4) hr4) (TM2.mem_ofInt hS h 2)
      have hc := TM2.mem_sub (TM2.mem_neg (diagODER2TM2_mem hS hh hr4n hc2 hc4))
        (TM2.mem_mulF hS hh (TM2.mem_smulInt 32 hP) hq)
      have hm := TM2.mem_mulF hS hh hc (hacc 3 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 3 = n - 4 by omega]; unfold diagODER4; push_cast; ring
    · exact TM2.mem_zero S h
  have ht5 : (if 5 ≤ n then
      ((diagODER2TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).neg twoC2 c4).add
        ((PTM.smulInt 16).mulF S hI
          (((ΔTM.add (TM2.ofInt S ((n : ℤ) - 5))).mulF S hI
            (ΔTM.add (TM2.ofInt S ((n : ℤ) - 5)))).sub (TM2.ofInt S 1)))).mulF S hI
        (acc.getD 4 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 5 ≤ n then (-diagODER4 (ΔFun t + (n : ℝ) - 5) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * ((ΔFun t + (n : ℝ) - 5) ^ 2 - 1)) * cFun t (n - 5)
        else 0) := by
    split_ifs with h5
    · have hr5 := hsh 5
      have hr5n := hshNeg 5
      have hsq := TM2.mem_sub (TM2.mem_mulF hS hh hr5 hr5) (TM2.mem_ofInt hS h 1)
      have hc := TM2.mem_add (diagODER2TM2_mem hS hh hr5n hc2 hc4)
        (TM2.mem_mulF hS hh (TM2.mem_smulInt 16 hP) hsq)
      have hm := TM2.mem_mulF hS hh hc (hacc 4 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 4 = n - 5 by omega]; unfold diagODER4; push_cast; ring
    · exact TM2.mem_zero S h
  have ht6 : (if 6 ≤ n then
      ((diagODER0TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).neg twoC2 c4).neg.add
        ((PTM.smulInt 16).mulF S hI
          (((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1)).mulF S hI
            ((ΔTM.add (TM2.ofInt S ((n : ℤ) - 6))).add (TM2.ofInt S 1))))).mulF S hI
        (acc.getD 5 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 6 ≤ n then (diagODER6 (ΔFun t + (n : ℝ) - 6) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ) + 16 * P * (ΔFun t + (n : ℝ) - 6 + 1) ^ 2) * cFun t (n - 6)
        else 0) := by
    split_ifs with h6
    · have hr6 := hsh 6
      have hr6n := hshNeg 6
      have hr6p1 := TM2.mem_add hr6 (TM2.mem_ofInt hS h 1)
      have hsq := TM2.mem_mulF hS hh hr6p1 hr6p1
      have hc := TM2.mem_add (TM2.mem_neg (diagODER0TM2_mem hS hh hr6n hc2 hc4))
        (TM2.mem_mulF hS hh (TM2.mem_smulInt 16 hP) hsq)
      have hm := TM2.mem_mulF hS hh hc (hacc 5 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 5 = n - 6 by omega]; unfold diagODER6; push_cast; ring
    · exact TM2.mem_zero S h
  have ht7 : (if 7 ≤ n then
      (diagODER0TM2 S hI (ΔTM.add (TM2.ofInt S ((n : ℤ) - 7))).neg twoC2 c4).mulF S hI
        (acc.getD 6 TM2.zero) else TM2.zero).Mem S h
      (fun t => if 7 ≤ n then (-diagODER6 (ΔFun t + (n : ℝ) - 7) (diagODEC2 (ΔFun t) ℓ)
        (diagODEC4 (ΔFun t) ℓ)) * cFun t (n - 7) else 0) := by
    split_ifs with h7
    · have hr7n := hshNeg 7
      have hm := TM2.mem_mulF hS hh (diagODER0TM2_mem hS hh hr7n hc2 hc4)
        (hacc 6 (by omega) (by omega))
      convert hm using 1; ext t
      rw [show n - 1 - 6 = n - 7 by omega]; unfold diagODER6; push_cast; ring
    · exact TM2.mem_zero S h
  have hall := TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add (TM2.mem_add
    (TM2.mem_add ht1 ht2) ht3) ht4) ht5) ht6) ht7
  exact hall

/-- Recursive loop helper for `oddRpDiagODECoeffsTM2`. -/
def oddRpDiagODECoeffsTM2_go (S : ℕ) (hI : SInterval) (ΔTM twoC2 c4 PTM : TM2)
    (ℓ K' : ℕ) : ℕ → List TM2 → List TM2 × Bool
  | 0, acc => (acc.reverse, true)
  | rem' + 1, acc =>
    let n := K' - rem'
    let rhs := oddRpDiagODERHSTM2 S hI ΔTM twoC2 c4 PTM n acc
    let piv := diagODEPivotTM2 S hI ΔTM ℓ n
    match rhs.neg.divF S hI piv with
    | (cn, ok) =>
      if ok then cn.strict fun cn =>
        oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ K' rem' (cn :: acc)
      else ([], false)

/-- `O(K)` 7-term odd reflection-positive diagonal ODE solver in `TM2` (both non-pole and exact
`(Δ - (ℓ + 1))` pole-cancelled modes!). -/
def oddRpDiagODECoeffsTM2 (S : ℕ) (hI : SInterval) (ΔTM twoC2 c4 PTM : TM2)
    (ℓ K : ℕ) (isPole : Bool) : List TM2 × Bool :=
  if isPole then
    match K with
    | 0 => ([], true)
    | 1 => ([ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))], true)
    | K' + 2 =>
      let u0 := ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      let num1 := (PTM.smulInt (-8)).mulF S hI (ΔTM.sub (TM2.ofInt S 1))
      let den1 := ΔTM.add (TM2.ofInt S (ℓ : ℤ))
      match num1.divF S hI den1 with
      | (u1, ok1) =>
        if ok1 then
          u0.strict fun u0 => u1.strict fun u1 =>
            oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ (K' + 1) K' [u1, u0]
        else ([], false)
  else
    match K with
    | 0 => ([], true)
    | K' + 1 => oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ K' K' [TM2.ofInt S 1]

private theorem oddRpDiagODECoeffsTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM twoC2 c4 PTM : TM2} {ΔFun : ℝ → ℝ} {δ : ℝ} (ℓ K' nMin : ℕ)
    (hnMin : 1 ≤ nMin)
    (cFun : ℝ → ℕ → ℝ)
    (hstep : ∀ t n, nMin ≤ n →
      cFun t n = -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4)) (cFun t) n /
        diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ))
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hP : PTM.Mem S h (fun _ => -(δ ^ 2 / 4))) :
    ∀ (rem : ℕ), rem ≤ K' → nMin ≤ K' - rem + 1 → ∀ (acc : List TM2),
      acc.length = K' - rem + 1 →
      (∀ i < acc.length, (acc.getD i TM2.zero).Mem S h (fun t => cFun t (K' - rem - i))) →
      (oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ K' rem acc).2 = true →
      (oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ K' rem acc).1.length = K' + 1 ∧
      ∀ k ≤ K',
        ((oddRpDiagODECoeffsTM2_go S hI ΔTM twoC2 c4 PTM ℓ K' rem acc).1.getD k TM2.zero).Mem S h
          (fun t => cFun t k) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ acc hlen hmem _
    unfold oddRpDiagODECoeffsTM2_go
    have hlen' : acc.length = K' + 1 := by omega
    refine ⟨by simp [hlen'], fun k hk => ?_⟩
    have hget : acc.reverse.getD k TM2.zero = acc.getD (K' - k) TM2.zero := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen']; omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some, List.getElem_reverse, hlen', Nat.add_sub_cancel]
    rw [hget]
    have hm := hmem (K' - k) (by omega)
    have hid : K' - 0 - (K' - k) = k := by omega
    rwa [hid] at hm
  | succ rem ih =>
    intro hrem hlo acc hlen hmem hok
    unfold oddRpDiagODECoeffsTM2_go at hok ⊢
    dsimp only at hok ⊢
    set n := K' - rem
    have hn_ge : nMin ≤ n := by omega
    have hn_pos : 1 ≤ n := by omega
    set rhs := oddRpDiagODERHSTM2 S hI ΔTM twoC2 c4 PTM n acc
    set piv := diagODEPivotTM2 S hI ΔTM ℓ n
    have hdiv_ok : (rhs.neg.divF S hI piv).2 = true := by
      cases h : rhs.neg.divF S hI piv with
      | mk cn ok =>
        rw [h] at hok; cases ok
        · simp at hok
        · rfl
    have hacc_pre : ∀ i < 7, i < n →
        (acc.getD i TM2.zero).Mem S h (fun t => cFun t (n - 1 - i)) := by
      intro i _ hin
      have hm := hmem i (by omega)
      have hid : K' - (rem + 1) - i = n - 1 - i := by omega
      rwa [hid] at hm
    have hrhs := oddRpDiagODERHSTM2_mem hS hh hn_pos hΔ hc2 hc4 hP hacc_pre
    have hpiv := diagODEPivotTM2_mem hS hh hΔ ℓ n
    have hcn_raw := TM2.mem_divF hS hh (TM2.mem_neg hrhs) hpiv hdiv_ok
    have hcn : (rhs.neg.divF S hI piv).1.Mem S h (fun t => cFun t n) := by
      convert hcn_raw using 1
      ext t
      exact hstep t n hn_ge
    cases hd : rhs.neg.divF S hI piv with
    | mk cn ok =>
      rw [hd] at hdiv_ok hcn hok
      dsimp only at hdiv_ok hcn
      subst hdiv_ok
      simp only [↓reduceIte, TM2.strict_eq] at hok ⊢
      refine ih (by omega) (by omega) (cn :: acc) (by simp [hlen]; omega) ?_ hok
      intro i hi
      cases i with
      | zero => simpa [n] using hcn
      | succ j =>
        have hj := hmem j (by simp at hi; omega)
        have hid : K' - (rem + 1) - j = K' - rem - (j + 1) := by omega
        rw [hid] at hj
        simpa using hj

/-- Soundness of `oddRpDiagODECoeffsTM2` in non-pole mode (`isPole = false`). -/
theorem oddRpDiagODECoeffsTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval} (hh : hI.Mem S h)
    {ΔTM twoC2 c4 PTM : TM2} {ΔFun : ℝ → ℝ} {δ : ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hP : PTM.Mem S h (fun _ => -(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2 S hI ΔTM twoC2 c4 PTM ℓ K false).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsTM2 S hI ΔTM twoC2 c4 PTM ℓ K false).1.getD k TM2.zero).Mem S h
      (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ k) := by
  unfold oddRpDiagODECoeffsTM2 at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K' =>
    have hstep : ∀ t n, 1 ≤ n →
        oddRpDiagODECoeff (ΔFun t) ℓ δ n =
        -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeff (ΔFun t) ℓ δ) n /
          diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
      intro t n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact oddRpDiagODECoeff_succ (ΔFun t) ℓ δ m
    have h0 : ∀ i < ([TM2.ofInt S 1] : List TM2).length,
        (([TM2.ofInt S 1] : List TM2).getD i TM2.zero).Mem S h
          (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ (K' - K' - i)) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [oddRpDiagODECoeff] using TM2.mem_ofInt hS h 1
    have hres := oddRpDiagODECoeffsTM2_go_mem hS hh ℓ K' 1 le_rfl
      (fun t => oddRpDiagODECoeff (ΔFun t) ℓ δ) hstep hΔ hc2 hc4 hP K' le_rfl (by omega)
      [TM2.ofInt S 1] (by simp) h0 hok
    intro k hk
    exact hres.2 k (by omega)

/-- Soundness of `oddRpDiagODECoeffsTM2` in exact pole-cancelled mode (`isPole = true`). -/
theorem oddRpDiagODECoeffsTM2_pole_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM twoC2 c4 PTM : TM2} {ΔFun : ℝ → ℝ} {δ : ℝ} (ℓ K : ℕ)
    (hΔ : ΔTM.Mem S h ΔFun)
    (hc2 : twoC2.Mem S h (fun t => 2 * diagODEC2 (ΔFun t) ℓ))
    (hc4 : c4.Mem S h (fun t => diagODEC4 (ΔFun t) ℓ))
    (hP : PTM.Mem S h (fun _ => -(δ ^ 2 / 4)))
    (hok : (oddRpDiagODECoeffsTM2 S hI ΔTM twoC2 c4 PTM ℓ K true).2 = true) :
    ∀ k < K, ((oddRpDiagODECoeffsTM2 S hI ΔTM twoC2 c4 PTM ℓ K true).1.getD k TM2.zero).Mem S h
      (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ k) := by
  unfold oddRpDiagODECoeffsTM2 at hok ⊢
  simp only [↓reduceIte] at hok ⊢
  cases K with
  | zero => intro k hk; omega
  | succ K1 =>
    cases K1 with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hu0 := TM2.mem_sub hΔ (TM2.mem_ofInt hS h ((ℓ + 1 : ℕ) : ℤ))
      simpa [oddRpDiagODECoeffPole] using hu0
    | succ K' =>
      set u0 := ΔTM.sub (TM2.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      set num1 := (PTM.smulInt (-8)).mulF S hI (ΔTM.sub (TM2.ofInt S 1))
      set den1 := ΔTM.add (TM2.ofInt S (ℓ : ℤ))
      have hd1_ok : (num1.divF S hI den1).2 = true := by
        cases h : num1.divF S hI den1 with
        | mk u1 ok1 =>
          rw [h] at hok; cases ok1
          · simp at hok
          · rfl
      have hu0 : u0.Mem S h (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ 0) := by
        have := TM2.mem_sub hΔ (TM2.mem_ofInt hS h ((ℓ + 1 : ℕ) : ℤ))
        convert this using 1; ext t; unfold oddRpDiagODECoeffPole; push_cast; ring
      have hnum1 : num1.Mem S h (fun t => -8 * (-(δ ^ 2 / 4)) * (ΔFun t - 1)) := by
        have := TM2.mem_mulF hS hh (TM2.mem_smulInt (-8) hP)
          (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 1))
        convert this using 1; ext t; push_cast; ring
      have hden1 : den1.Mem S h (fun t => ΔFun t + (ℓ : ℝ)) := by
        have := TM2.mem_add hΔ (TM2.mem_ofInt hS h (ℓ : ℤ))
        simpa using this
      have hu1 := TM2.mem_divF hS hh hnum1 hden1 hd1_ok
      cases hd : num1.divF S hI den1 with
      | mk u1 ok1 =>
        rw [hd] at hd1_ok hu1 hok
        dsimp only at hd1_ok hu1
        subst hd1_ok
        simp only [↓reduceIte, TM2.strict_eq] at hok ⊢
        have hstep : ∀ t n, 2 ≤ n →
            oddRpDiagODECoeffPole (ΔFun t) ℓ δ n =
            -oddRpDiagODERHS (ΔFun t) ℓ (-(δ ^ 2 / 4)) (oddRpDiagODECoeffPole (ΔFun t) ℓ δ) n /
              diagODER0 (ΔFun t + (n : ℝ)) (diagODEC2 (ΔFun t) ℓ) (diagODEC4 (ΔFun t) ℓ) := by
          intro t n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          exact oddRpDiagODECoeffPole_add_two (ΔFun t) ℓ δ m
        have hgo := oddRpDiagODECoeffsTM2_go_mem hS hh ℓ (K' + 1) 2 (by omega)
          (fun t => oddRpDiagODECoeffPole (ΔFun t) ℓ δ) hstep
          hΔ hc2 hc4 hP K' (Nat.le_succ K') (by omega) [u1, u0] (by simp) ?_ hok
        · intro k hk; exact hgo.2 k (by omega)
        · intro i hi
          have hi2 : i < 2 := by simpa using hi
          cases i with
          | zero =>
            have hid : K' + 1 - K' - 0 = 1 := by omega
            rw [hid]; simpa [oddRpDiagODECoeffPole] using hu1
          | succ i' =>
            have hi'0 : i' = 0 := by omega
            subst hi'0
            have hid : K' + 1 - K' - 1 = 0 := by omega
            rw [hid]; simpa using hu0

end DiagODETM2

/-! ## E. Fast `Λ = 15`-Ready Pure-Kernel Rectangle & Strip Exclusion Certifiers -/

section FastRectCert

/-- Recursive loop helper for `evenHeadMatFastTM2` and `checkIsoFastCell`. -/
def evenHeadMatFastTM2_go (S : ℕ) (hI : SInterval) (ΔTM : TM2) (q11 q12 q22 : List TM2)
    (rho2Pows : List SInterval) (cs : List TM2) : ℕ → TM2 → TM2 → TM2 → TM2 × TM2 × TM2
  | 0, a11, a12, a22 => (a11, a12, a22)
  | k' + 1, a11, a12, a22 =>
    let w := (cs.getD k' TM2.zero).smulIF S (rho2Pows.getD k' SInterval.zero)
    let pTM := ΔTM.add (TM2.ofInt S ((2 * k' : ℕ) : ℤ))
    let v11 := TM2.hornerF S hI q11 pTM
    let v12 := TM2.hornerF S hI q12 pTM
    let v22 := TM2.hornerF S hI q22 pTM
    (a11.add (w.mulF S hI v11)).strict fun a11' =>
    (a12.add (w.mulF S hI v12)).strict fun a12' =>
    (a22.add (w.mulF S hI v22)).strict fun a22' =>
      evenHeadMatFastTM2_go S hI ΔTM q11 q12 q22 rho2Pows cs k' a11' a12' a22'

/-- Fast `O(K · L)` even radial-head `2 × 2` matrix evaluator in `TM2`:
collapses pre-verified `(m11W, m12W, m22W)` in `C` ONCE per box, runs the 3-term even ODE, and
sums `∑_{k < K} c_k ρ^{2k} Q(Δ + 2k)` by degree-`L` 1D Horner evaluation. -/
def evenHeadMatFastTM2 (S L : ℕ) (sqrt2I : SInterval) (m11W m12W m22W : WPolyI)
    (ℓ K : ℕ) (ΔLoN ΔHiN : ℤ) (DΔ : ℕ) : TM2 × TM2 × TM2 × Bool :=
  (SInterval.ofRat S (ΔHiN - ΔLoN) DΔ).strict fun hI =>
  (TM2.var S (SInterval.ofRat S ΔLoN DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun CTM =>
  (diagODEC4TM2 S hI ΔTM ℓ).strict fun c4TM =>
  TM2.strictList (m11W.collapseC_TM2 S L hI CTM) fun q11 =>
  TM2.strictList (m12W.collapseC_TM2 S L hI CTM) fun q12 =>
  TM2.strictList (m22W.collapseC_TM2 S L hI CTM) fun q22 =>
  SInterval.strictList (((SInterval.rhoHalf S sqrt2I).mulF S
      (SInterval.rhoHalf S sqrt2I)).powList S K) fun rho2Pows =>
  match evenDiagODECoeffsTM2 S hI ΔTM CTM c4TM ℓ K with
  | (cs, ok) =>
    if !ok then (TM2.zero, TM2.zero, TM2.zero, false)
    else
      match evenHeadMatFastTM2_go S hI ΔTM q11 q12 q22 rho2Pows cs K
          TM2.zero TM2.zero TM2.zero with
      | (s11, s12, s22) => (s11, s12, s22, true)

private theorem evenHeadMatFastTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun)
    {q11 q12 q22 : List TM2} {f11 f12 f22 : ℝ → ℝ → ℝ} {cFun : ℝ → ℝ}
    (hq11 : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI q11 pTM).Mem S h (fun t => f11 (cFun t) (pF t)))
    (hq12 : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI q12 pTM).Mem S h (fun t => f12 (cFun t) (pF t)))
    (hq22 : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI q22 pTM).Mem S h (fun t => f22 (cFun t) (pF t)))
    {cs : List TM2} {rho2Pows : List SInterval} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2.zero).Mem S h (fun t => evenDiagODECoeff (ΔFun t) ℓ j)) →
      (∀ j < k, (rho2Pows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j))) →
      ∀ (a11 a12 a22 : TM2) (g11 g12 g22 : ℝ → ℝ),
      a11.Mem S h g11 → a12.Mem S h g12 → a22.Mem S h g22 →
      let res := evenHeadMatFastTM2_go S hI ΔTM q11 q12 q22 rho2Pows cs k a11 a12 a22
      res.1.Mem S h (fun t => g11 t + ∑ j ∈ Finset.range k,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f11 (cFun t) (ΔFun t + 2 * (j : ℝ))) ∧
      res.2.1.Mem S h (fun t => g12 t + ∑ j ∈ Finset.range k,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f12 (cFun t) (ΔFun t + 2 * (j : ℝ))) ∧
      res.2.2.Mem S h (fun t => g22 t + ∑ j ∈ Finset.range k,
        evenDiagODECoeff (ΔFun t) ℓ j * rhoCoord (1 / 2) ^ (2 * j) *
          f22 (cFun t) (ΔFun t + 2 * (j : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro _ _ a11 a12 a22 g11 g12 g22 h11 h12 h22
    simpa [evenHeadMatFastTM2_go] using ⟨h11, h12, h22⟩
  | succ k ih =>
    intro hcs hrho a11 a12 a22 g11 g12 g22 h11 h12 h22
    unfold evenHeadMatFastTM2_go
    simp only [TM2.strict_eq]
    have hw := TM2.mem_smulIF hS (hrho k (Nat.lt_succ_self k)) (hcs k (Nat.lt_succ_self k))
    have hpTM : (ΔTM.add (TM2.ofInt S ((2 * k : ℕ) : ℤ))).Mem S h
        (fun t => ΔFun t + 2 * (k : ℝ)) := by
      have := TM2.mem_add hΔ (TM2.mem_ofInt hS h ((2 * k : ℕ) : ℤ))
      convert this using 1; ext t; push_cast; ring
    have h11' := TM2.mem_add h11 (TM2.mem_mulF hS hh hw (hq11 _ _ hpTM))
    have h12' := TM2.mem_add h12 (TM2.mem_mulF hS hh hw (hq12 _ _ hpTM))
    have h22' := TM2.mem_add h22 (TM2.mem_mulF hS hh hw (hq22 _ _ hpTM))
    have hrec := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ _ _ _ _ h11' h12' h22'
    refine ⟨?_, ?_, ?_⟩
    · convert hrec.1 using 1; ext t; rw [Finset.sum_range_succ]; ring
    · convert hrec.2.1 using 1; ext t; rw [Finset.sum_range_succ]; ring
    · convert hrec.2.2 using 1; ext t; rw [Finset.sum_range_succ]; ring

/-- Single-box fast even-head verifier using pre-verified `(m11W, m12W, m22W)`. -/
def checkEvenBoxFastTM2 (S L : ℕ) (sqrt2I : SInterval) (m11W m12W m22W : WPolyI)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : EvenHeadBox) : Bool :=
  let hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + 2 * (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  match evenHeadMatFastTM2 S L sqrt2I m11W m12W m22W ℓ box.K box.loN box.hiN box.DΔ with
  | (s11, s12, s22, ok) => ok && TM2.isPsdF S hI s11 s12 s22

/-- Per-spin fast even box-chain checker. -/
def checkEvenSpinBoxesFastTM2 (S L : ℕ) (sqrt2I : SInterval) (m11W m12W m22W : WPolyI)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) : ℤ → ℕ → List EvenHeadBox → Bool
  | curN, curD, [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | curN, curD, box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkEvenBoxFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp box &&
    checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp box.hiN box.DΔ rest

/-- Per-box decomposition lemma for parallel low-RAM pure-kernel `decide +kernel` proofs. -/
theorem checkEvenSpinBoxesFastTM2_cons {S L : ℕ} {sqrt2I : SInterval} {m11W m12W m22W : WPolyI}
    {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ} {box : EvenHeadBox}
    {rest : List EvenHeadBox}
    (hmeta : (decide (0 < box.DΔ) &&
      decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))) = true)
    (hbox : checkEvenBoxFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp box = true)
    (hrest : checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp
      box.hiN box.DΔ rest = true) :
    checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp curN curD
      (box :: rest) = true := by
  unfold checkEvenSpinBoxesFastTM2
  rw [hmeta, hbox, hrest]
  rfl

/-- All-even-spins fast continuum checker up to `2 * evenSpins.length`. -/
def checkEvenContinuumFastTM2 (S L : ℕ) (sqrt2I : SInterval) (m11W m12W m22W : WPolyI)
    (p0N : ℤ) (Dp : ℕ) (evenSpins : List (List EvenHeadBox)) : Bool :=
  decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range evenSpins.length).all fun idx =>
    let ℓ := 2 * idx
    let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
    checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp dMin 1 (evenSpins.getD idx [])

theorem checkEvenContinuumFastTM2_of_spins {S L : ℕ} {sqrt2I : SInterval}
    {m11W m12W m22W : WPolyI} {p0N : ℤ} {Dp : ℕ} {evenSpins : List (List EvenHeadBox)}
    (hcut : decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hspins : ∀ idx < evenSpins.length,
      let ℓ := 2 * idx
      let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
      checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp dMin 1
        (evenSpins.getD idx []) = true) :
    checkEvenContinuumFastTM2 S L sqrt2I m11W m12W m22W p0N Dp evenSpins = true := by
  unfold checkEvenContinuumFastTM2
  simp only [hcut, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hspins

/-- Recursive loop helper for `oddHeadValFastTM2` and `checkIsoFastCell`. -/
def oddHeadValFastTM2_go (S : ℕ) (hI : SInterval) (ΔTM : TM2) (ℓ : ℕ)
    (qPos qNeg : List TM2) (rhoPows : List SInterval) (cs : List TM2) : ℕ → TM2 → TM2
  | 0, acc => acc
  | k' + 1, acc =>
    let w := (cs.getD k' TM2.zero).smulIF S (rhoPows.getD k' SInterval.zero)
    let pTM := ΔTM.add (TM2.ofInt S (k' : ℤ))
    let v := if (ℓ + k') % 2 = 0 then TM2.hornerF S hI qPos pTM
             else TM2.hornerF S hI qNeg pTM
    (acc.add (w.mulF S hI v)).strict fun acc' =>
      oddHeadValFastTM2_go S hI ΔTM ℓ qPos qNeg rhoPows cs k' acc'

/-- Fast `O(K · L)` odd radial-head scalar evaluator in `TM2`:
collapses pre-verified `(pPosW, pNegW)` in `C` ONCE per box, runs the 7-term odd diagonal ODE
(with exact `(Δ - (ℓ + 1))` pole cancellation when `isPole = true`), and sums by 1D Horner! -/
def oddHeadValFastTM2 (S L : ℕ) (sqrt2I : SInterval) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (ℓ K : ℕ) (ΔLoN ΔHiN : ℤ) (DΔ : ℕ) (isPole : Bool) : TM2 × Bool :=
  (SInterval.ofRat S (ΔHiN - ΔLoN) DΔ).strict fun hI =>
  (if isPole then TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
    else TM2.var S (SInterval.ofRat S ΔLoN DΔ)).strict fun ΔTM =>
  (casimir3dTM2F S hI ΔTM ℓ).strict fun CTM =>
  (diagODEC4TM2 S hI ΔTM ℓ).strict fun c4TM =>
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  (deI.sub dsI).strict fun δI =>
  (((δI.mulF S δI).divNat 4).neg).strict fun pValI =>
  (TM2.const pValI).strict fun PTM =>
  TM2.strictList (pPosW.collapseC_TM2 S L hI CTM) fun qPos =>
  TM2.strictList (pNegW.collapseC_TM2 S L hI CTM) fun qNeg =>
  SInterval.strictList ((SInterval.rhoHalf S sqrt2I).powList S K) fun rhoPows =>
  match oddRpDiagODECoeffsTM2 S hI ΔTM CTM c4TM PTM ℓ K isPole with
  | (cs, ok) =>
    if !ok then (TM2.zero, false)
    else (oddHeadValFastTM2_go S hI ΔTM ℓ qPos qNeg rhoPows cs K TM2.zero, true)

private theorem oddHeadValFastTM2_go_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {hI : SInterval}
    (hh : hI.Mem S h) {ΔTM : TM2} {ΔFun : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔFun)
    {qPos qNeg : List TM2} {fPos fNeg : ℝ → ℝ → ℝ} {cFun : ℝ → ℝ}
    (hqp : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI qPos pTM).Mem S h (fun t => fPos (cFun t) (pF t)))
    (hqn : ∀ pTM pF, pTM.Mem S h pF →
      (TM2.hornerF S hI qNeg pTM).Mem S h (fun t => fNeg (cFun t) (pF t)))
    {cs : List TM2} {rhoPows : List SInterval} {cSeq : ℝ → ℕ → ℝ} (ℓ : ℕ) :
    ∀ (k : ℕ),
      (∀ j < k, (cs.getD j TM2.zero).Mem S h (fun t => cSeq t j)) →
      (∀ j < k, (rhoPows.getD j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ j)) →
      ∀ (acc : TM2) (g : ℝ → ℝ), acc.Mem S h g →
      (oddHeadValFastTM2_go S hI ΔTM ℓ qPos qNeg rhoPows cs k acc).Mem S h
        (fun t => g t + ∑ j ∈ Finset.range k,
          cSeq t j * rhoCoord (1 / 2) ^ j *
            (if (ℓ + j) % 2 = 0 then fPos (cFun t) (ΔFun t + (j : ℝ))
             else fNeg (cFun t) (ΔFun t + (j : ℝ)))) := by
  intro k
  induction k with
  | zero =>
    intro _ _ acc g hacc
    simpa [oddHeadValFastTM2_go] using hacc
  | succ k ih =>
    intro hcs hrho acc g hacc
    unfold oddHeadValFastTM2_go
    simp only [TM2.strict_eq]
    have hw := TM2.mem_smulIF hS (hrho k (Nat.lt_succ_self k)) (hcs k (Nat.lt_succ_self k))
    have hpTM : (ΔTM.add (TM2.ofInt S (k : ℤ))).Mem S h (fun t => ΔFun t + (k : ℝ)) := by
      have := TM2.mem_add hΔ (TM2.mem_ofInt hS h (k : ℤ))
      simpa using this
    have hv : (if (ℓ + k) % 2 = 0 then TM2.hornerF S hI qPos (ΔTM.add (TM2.ofInt S (k : ℤ)))
        else TM2.hornerF S hI qNeg (ΔTM.add (TM2.ofInt S (k : ℤ)))).Mem S h
        (fun t => if (ℓ + k) % 2 = 0 then fPos (cFun t) (ΔFun t + (k : ℝ))
          else fNeg (cFun t) (ΔFun t + (k : ℝ))) := by
      split_ifs
      · exact hqp _ _ hpTM
      · exact hqn _ _ hpTM
    have hacc' := TM2.mem_add hacc (TM2.mem_mulF hS hh hw hv)
    have hrec := ih (fun j hj => hcs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hrho j (Nat.lt_succ_of_lt hj)) _ _ hacc'
    convert hrec using 1
    ext t; rw [Finset.sum_range_succ]; ring

/-- Single-box fast odd-head verifier using pre-verified `(pPosW, pNegW)`. -/
def checkOddBoxFastTM2 (S L : ℕ) (sqrt2I : SInterval) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) (box : OddHeadBox) : Bool :=
  let hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  decide (0 < box.DΔ) && decide (box.loN ≤ box.hiN) &&
  decide (p0N * (box.DΔ : ℤ) ≤ (box.loN + (box.K : ℤ) * (box.DΔ : ℤ)) * (Dp : ℤ)) &&
  (!box.isPole || (decide (1 ≤ ℓ) && decide (box.loN = ((ℓ + 1 : ℕ) : ℤ) * (box.DΔ : ℤ)))) &&
  match oddHeadValFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ box.K box.loN box.hiN box.DΔ box.isPole with
  | (v, ok) => ok && v.isNonnegF S hI

/-- Per-spin fast odd box-chain checker. -/
def checkOddSpinBoxesFastTM2 (S L : ℕ) (sqrt2I : SInterval) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (ℓ : ℕ) (p0N : ℤ) (Dp : ℕ) : ℤ → ℕ → List OddHeadBox → Bool
  | curN, curD, [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | curN, curD, box :: rest =>
    decide (0 < box.DΔ) &&
    decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ)) &&
    checkOddBoxFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box &&
    checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box.hiN box.DΔ rest

theorem checkOddSpinBoxesFastTM2_cons {S L : ℕ} {sqrt2I : SInterval} {pPosW pNegW : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} {curN : ℤ} {curD : ℕ}
    {box : OddHeadBox} {rest : List OddHeadBox}
    (hmeta : (decide (0 < box.DΔ) && decide (box.loN * (curD : ℤ) ≤ curN * (box.DΔ : ℤ))) = true)
    (hbox : checkOddBoxFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box = true)
    (hrest : checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp box.hiN box.DΔ rest = true) :
    checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp curN curD (box :: rest) = true := by
  unfold checkOddSpinBoxesFastTM2
  rw [hmeta, hbox, hrest]
  rfl

/-- All-odd-spins fast continuum checker up to `oddSpins.length`. -/
def checkOddContinuumFastTM2 (S L : ℕ) (sqrt2I : SInterval) (pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (p0N : ℤ) (Dp : ℕ) (oddSpins : List (List OddHeadBox)) : Bool :=
  decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range oddSpins.length).all fun ℓ =>
    let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
    checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      ℓ p0N Dp dMin 1 (oddSpins.getD ℓ [])

theorem checkOddContinuumFastTM2_of_spins {S L : ℕ} {sqrt2I : SInterval} {pPosW pNegW : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {oddSpins : List (List OddHeadBox)}
    (hcut : decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hspins : ∀ ℓ < oddSpins.length,
      let dMin : ℤ := if ℓ = 0 then 3 else (ℓ + 1 : ℕ)
      checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp dMin 1 (oddSpins.getD ℓ []) = true) :
    checkOddContinuumFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true := by
  unfold checkOddContinuumFastTM2
  simp only [hcut, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hspins

/-- Fast isolated `(ε, σ)` `2 × 2` PSD checker on `[sLo, sHi] × [eLo, eHi]` using the 1D diagonal
ODE in `TM2` (`h = 0` constant interval mode via `TM2.const`) and pre-verified `WPolyI`s
`(m11W, m12W, m22W, pPosW, pNegW)` — ZERO 2D tables! -/
def checkIsoFastCell (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11W m12W m22W pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp Keps Ksig : ℕ) : Bool :=
  decide (sHiN ≤ eLoN) &&
  decide (Dr < 2 * sLoN) &&
  decide (sHiN < Dr) &&
  decide (Dr < 2 * eLoN) &&
  decide (p0N * (Dr : ℤ) ≤ (eLoN + 2 * (Keps : ℤ) * (Dr : ℤ)) * (Dp : ℤ)) &&
  decide (p0N * (Dr : ℤ) ≤ (sLoN + (Ksig : ℤ) * (Dr : ℤ)) * (Dp : ℤ)) &&
  let hZero : SInterval := SInterval.zero
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  let dsTM := TM2.const dsI
  let deTM := TM2.const deI
  let cEpsTM := casimir3dTM2F S hZero deTM 0
  let cSigTM := casimir3dTM2F S hZero dsTM 0
  let z4 := TM2.zero
  let δI := deI.sub dsI
  let pValI := ((δI.mulF S δI).divNat 4).neg
  let PTM := TM2.const pValI
  let kapI := isoKappaI S M roots sLoN sHiN eLoN eHiN Dr
  let rhoI := SInterval.rhoHalf S sqrt2I
  let rho2Pows := (rhoI.mulF S rhoI).powList S Keps
  let rhoPows := rhoI.powList S Ksig
  let q11 := m11W.collapseC_TM2 S L hZero cEpsTM
  let q12 := m12W.collapseC_TM2 S L hZero cEpsTM
  let q22 := m22W.collapseC_TM2 S L hZero cEpsTM
  let qPos := pPosW.collapseC_TM2 S L hZero cSigTM
  let qNeg := pNegW.collapseC_TM2 S L hZero cSigTM
  match evenDiagODECoeffsTM2 S hZero deTM cEpsTM z4 0 Keps,
        oddRpDiagODECoeffsTM2 S hZero dsTM cSigTM z4 PTM 0 Ksig false with
  | (csE, okE), (csS, okS) =>
    if !(okE && okS) then false
    else
      match evenHeadMatFastTM2_go S hZero deTM q11 q12 q22 rho2Pows csE Keps
          TM2.zero TM2.zero TM2.zero with
      | (e11, e12, e22) =>
        let sVal := oddHeadValFastTM2_go S hZero dsTM 0 qPos qNeg rhoPows csS Ksig TM2.zero
        let a11 := e11.add (sVal.smulIF S kapI)
        TM2.isPsdF S hZero a11 e12 e22

/-- Sub-grid isolated checker: verifies `checkIsoFastCell` on every `(i, j)` cell of an
`nS × nE` subdivision of `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`, reusing the SAME
`(m11W, m12W, m22W, pPosW, pNegW)`! -/
def checkIsoFastSubGrid (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (m11W m12W m22W pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp Keps Ksig nS nE : ℕ) : Bool :=
  decide (0 < nS) && decide (0 < nE) &&
  (List.range nS).all fun i =>
    let s0 := sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)
    let s1 := sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)
    (List.range nE).all fun j =>
      let e0 := eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)
      let e1 := eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)
      -- Common denominator Dr * nS * nE
      checkIsoFastCell S L M sqrt2I roots m11W m12W m22W pPosW pNegW
        (s0 * (nE : ℤ)) (s1 * (nE : ℤ)) (e0 * (nS : ℤ)) (e1 * (nS : ℤ))
        (Dr * nS * nE) p0N Dp Keps Ksig

/-! ### E.1. Soundness Theorems for Fast Even, Odd, and Isolated Verifiers -/

private theorem derivKeysOdd_le_local (L : ℕ) :
    ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

private theorem derivKeysEven_le_local (L : ℕ) :
    ∀ nm ∈ derivKeysEven L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysEven at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

/-- Exact extraction of `(m11W, m12W, m22W)` `WPolyEncloses` from `checkEvenMatW`. -/
theorem checkEvenMatW_encloses {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (m11W m12W m22W : WPolyI)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hmat : checkEvenMatW S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11W m12W m22W = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ∃ f11 f12 f22 : ℝ → ℝ → ℝ,
      WPolyEncloses S L m11W f11 ∧
      WPolyEncloses S L m12W f12 ∧
      WPolyEncloses S L m22W f22 ∧
      ∀ C p x y : ℝ,
        (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
          f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2 := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  unfold checkEvenMatW at hmat
  simp only [Bool.and_eq_true] at hmat
  have hm11 := (channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le_local L) (αList 0)
    hdsI heqT).of_checkEncloses hS hmat.1.1
  have hm22 := (channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le_local L) (αList 1)
    hdeI heqT).of_checkEncloses hS hmat.2
  have he3 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le_local L) (αList 3)
    hsigI heqT
  have he4 := channelPairFlatI_encloses hS (derivKeysEven L) (derivKeysEven_le_local L) (αList 4)
    hsigI heqT
  have hm12 := (WPolyEncloses.divNat hS (WPolyEncloses.add he3 he4)
    (by decide : 0 < 2)).of_checkEncloses hS hmat.1.2
  refine ⟨_, _, _, hm11, hm12, hm22, fun C p x y => ?_⟩
  have hDα_ne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  unfold evenQuadL mixedPairL evenTermVecL mixedVecOfIntList oddCrossingVecL evenCrossingVecL
  simp only [Fin.sum_univ_five, Fin.isValue, mul_zero, Finset.sum_const_zero, add_zero]
  have hdiv : ∀ (s : List ℤ) (g : Fin (nCompL L) → ℝ) (c : ℝ),
      (Dα : ℝ) * ∑ j : Fin (nCompL L), (((s.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)) * (c * g j) =
        c * ∑ j : Fin (nCompL L), ((s.getD j.1 0 : ℤ) : ℝ) * g j := by
    intro s g c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hDα_ne]
  have h0 := hdiv (αList 0) (fun j => crossingDeriv ds
    (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
    ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) (x ^ 2)
  have h1 := hdiv (αList 1) (fun j => crossingDeriv de
    (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
    ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) (y ^ 2)
  have h3 := hdiv (αList 3) (fun j => crossingDeriv ((ds + de) / 2)
    (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
    ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) (x * y)
  have h4 := hdiv (αList 4) (fun j => crossingDeriv ((ds + de) / 2)
    (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
    ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
    ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) (x * y)
  have hsum4 : (∑ j : Fin (nCompL L), (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
      ∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2 :=
    Finset.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) (by simp) (fun _ _ => rfl)
  rw [mul_add, mul_add, mul_add, h0, h1, h3, h4, hsum4]
  change _ = _
  dsimp only [nCompL]
  ring

/-- Exact extraction of `(pPosW, pNegW)` `WPolyEncloses` from `checkOddPsiW`. -/
theorem checkOddPsiW_encloses {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (pmTableW rpTableW : List (List WPolyI))
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (pPosW pNegW : WPolyI)
    (hpsi : checkOddPsiW S L sLoN sHiN eLoN eHiN Dr αList pmTableW rpTableW pPosW pNegW = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((pmTableW.getD n []).getD m WPolyI.zero)
        (fun C p => pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((rpTableW.getD n []).getD m WPolyI.zero)
        (fun C p => rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m)) :
    WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p) ∧
    WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  have ho2 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le_local L) (αList 2)
    hsigI hpmT
  have ho3 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le_local L) (αList 3)
    hsigI hrpT
  have ho4 := channelPairFlatI_encloses hS (derivKeysEven L) (derivKeysEven_le_local L) (αList 4)
    hsigI hrpT
  have hrpDiff := WPolyEncloses.sub ho3 ho4
  unfold checkOddPsiW at hpsi
  simp only [Bool.and_eq_true] at hpsi
  have hpos := (WPolyEncloses.add ho2 hrpDiff).of_checkEncloses hS hpsi.1
  have hneg := (WPolyEncloses.sub hrpDiff ho2).of_checkEncloses hS hpsi.2
  have hDα_ne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  have hkey : ∀ (s : ℝ) (C p : ℝ),
      (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C s p =
      s * (∑ j : Fin (derivKeysOdd L).length, (((αList 2).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      ((∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) -
       (∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2)) := by
    intro s C p
    unfold oddPsiL mixedPairL oddTermVecL mixedVecOfIntList oddCrossingVecL evenCrossingVecL
    simp only [Fin.sum_univ_five, Fin.isValue, mul_zero, Finset.sum_const_zero, zero_add]
    rw [mul_add, mul_add]
    have h1 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 2).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          (s * crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) =
        s * ∑ j : Fin (derivKeysOdd L).length, (((αList 2).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      dsimp only [nCompL]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hDα_ne]
    have h2 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 3).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 =
        ∑ j : Fin (derivKeysOdd L).length, (((αList 3).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
      dsimp only [nCompL]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hDα_ne]
    have h3 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
        (((αList 4).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
          -crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
        -(∑ j : Fin (derivKeysEven L).length, (((αList 4).getD j.1 0 : ℤ) : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
      have hcongr : (Dα : ℝ) * ∑ j : Fin (nCompL L),
          (((αList 4).getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ) *
            -crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
          -(∑ j : Fin (nCompL L), (((αList 4).getD j.1 0 : ℤ) : ℝ) *
            crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
              ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hDα_ne]
      rw [hcongr]
      congr 1
      exact Finset.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) (by simp)
        (fun _ _ => rfl)
    rw [h1, h2, h3]; ring
  constructor
  · convert hpos using 1; funext C p; rw [hkey 1 C p]; ring
  · convert hneg using 1; funext C p; rw [hkey (-1) C p]; ring

private theorem evenBoxFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11W m12W m22W : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    (hm11 : WPolyEncloses S L m11W f11) (hm12 : WPolyEncloses S L m12W f12)
    (hm22 : WPolyEncloses S L m22W f22)
    {ds de : ℝ}
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {box : EvenHeadBox}
    (hbox : checkEvenBoxFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔ0 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔ1 : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  unfold checkEvenBoxFastTM2 at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨hDΔ, hle⟩, hcut⟩, hmat_ok⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  set h : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ box.hiN - box.loN by omega))
    hDΔR.le
  set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  have hhI : hI.Mem S h := SInterval.mem_ofRat hS _ hDΔ
  set t : ℝ := Δ - (box.loN : ℝ) / (box.DΔ : ℝ)
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ h := by
    have : h = (box.hiN : ℝ) / (box.DΔ : ℝ) - (box.loN : ℝ) / (box.DΔ : ℝ) := by
      simp only [h, Int.cast_sub]; ring
    linarith
  have hΔ_eq : (box.loN : ℝ) / (box.DΔ : ℝ) + t = Δ := by simp [t]
  have hΔTM : (TM2.var S (SInterval.ofRat S box.loN box.DΔ)).Mem S h
      (fun u => (box.loN : ℝ) / (box.DΔ : ℝ) + u) :=
    TM2.mem_var hS h (SInterval.mem_ofRat hS box.loN hDΔ)
  have hCTM := casimir3dTM2F_mem hS hhI hΔTM ℓ
  have hc4TM := diagODEC4TM2_mem hS hhI hΔTM ℓ
  have hCTM2 : (casimir3dTM2F S hI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ).Mem S h
      (fun u => 2 * diagODEC2 ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ) := by
    convert hCTM using 1; ext u; unfold diagODEC2; ring
  have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
      (rhoCoord (1 / 2) ^ 2) := by
    have hr := SInterval.mem_rhoHalf hS h2
    simpa [sq] using SInterval.mem_mulF hS hr hr
  have hrho2P : ∀ j < box.K,
      ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powList S box.K).getD
        j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := by
    intro j hj
    have hm := SInterval.powList_mem hS hrho2 box.K j (by omega)
    simpa [pow_mul] using hm
  unfold evenHeadMatFastTM2 at hmat_ok
  simp only [SInterval.strict_eq, TM2.strict_eq, TM2.strictList_eq,
    SInterval.strictList_eq] at hmat_ok
  cases hodeC : evenDiagODECoeffsTM2 S hI (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
      (casimir3dTM2F S hI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ)
      (diagODEC4TM2 S hI (TM2.var S (SInterval.ofRat S box.loN box.DΔ)) ℓ) ℓ box.K with
  | mk cs ok =>
    rw [hodeC] at hmat_ok
    cases ok
    · simp at hmat_ok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmat_ok
      have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S h
          (fun u => evenDiagODECoeff ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ j) := by
        have h := evenDiagODECoeffsTM2_mem hS hhI ℓ box.K hΔTM hCTM2 hc4TM
          (by rw [hodeC])
        simpa [hodeC] using h
      have hgo := evenHeadMatFastTM2_go_mem hS hhI hΔTM
        (fun pTM pF hp => hm11.evalCollapsed_mem hS hhI hCTM hp)
        (fun pTM pF hp => hm12.evalCollapsed_mem hS hhI hCTM hp)
        (fun pTM pF hp => hm22.evalCollapsed_mem hS hhI hCTM hp)
        ℓ box.K hcs hrho2P TM2.zero TM2.zero TM2.zero (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (TM2.mem_zero S h) (TM2.mem_zero S h) (TM2.mem_zero S h)
      cases hgr : evenHeadMatFastTM2_go S hI (TM2.var S (SInterval.ofRat S box.loN box.DΔ))
          (m11W.collapseC_TM2 S L hI _) (m12W.collapseC_TM2 S L hI _) (m22W.collapseC_TM2 S L hI _)
          (((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powList S box.K)
          cs box.K TM2.zero TM2.zero TM2.zero with
      | mk s11 s12s22 =>
        rcases s12s22 with ⟨s12, s22⟩
        rw [hgr] at hmat_ok hgo
        have hpsd := TM2.quadForm_nonneg_of_isPsdF hS hhI hh_nn hgo.1 hgo.2.1 hgo.2.2 hmat_ok.2
          ht0 ht1 x y
        simp only [zero_add, hΔ_eq] at hpsd
        refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) box.K x y ?_ ?_
        · have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
          have hmul : 0 ≤ (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
              evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  (Δ + 2 * k) x y := by
            rw [Finset.mul_sum]
            have heq : (∑ k ∈ Finset.range box.K,
                (Dα : ℝ) * (evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                    (Δ + 2 * k) x y)) =
                (∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                  f11 (casimir3d Δ ℓ) (Δ + 2 * k)) * x ^ 2 +
                2 * (∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                  f12 (casimir3d Δ ℓ) (Δ + 2 * k)) * x * y +
                (∑ k ∈ Finset.range box.K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                  f22 (casimir3d Δ ℓ) (Δ + 2 * k)) * y ^ 2 := by
              simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hq := hquad (casimir3d Δ ℓ) (Δ + 2 * k) x y
              calc (Dα : ℝ) * (evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                    evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                      (Δ + 2 * k) x y)
                  = evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                    ((Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                      (Δ + 2 * k) x y) := by ring
                _ = evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
                    (f11 (casimir3d Δ ℓ) (Δ + 2 * k) * x ^ 2 +
                      2 * f12 (casimir3d Δ ℓ) (Δ + 2 * k) * x * y +
                      f22 (casimir3d Δ ℓ) (Δ + 2 * k) * y ^ 2) := by rw [hq]
                _ = _ := by ring
            rw [heq]; exact hpsd
          exact nonneg_of_mul_nonneg_right hmul hDα_pos
        · intro k hk
          have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by
            have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
                ((box.loN : ℝ) + 2 * (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by
              exact_mod_cast hcut
            rw [div_le_iff₀ hDpR]
            have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hΔ0
            have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
              mul_le_mul_of_nonneg_right hkR hDΔR.le
            nlinarith [mul_le_mul_of_nonneg_right h1 hDpR.le,
              mul_le_mul_of_nonneg_right h2' hDpR.le]
          have hw_le_m94 :
              2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
            have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
              exact_mod_cast hbound
            have hp_pos : 0 ≤ (p0N : ℝ) / (Dp : ℝ) := div_nonneg hp0R.le hDpR.le
            have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hp_pos hp_ge 2
            have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤
                2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 :=
              mul_le_mul_of_nonpos_left hsq (by
                exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
                  (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            have h2' :
                2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
              have hden : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
              rw [show 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 =
                  (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) by
                    field_simp [hDwR.ne', hDpR.ne']; ring]
              rw [div_le_iff₀ hden]
              linarith
            exact h1.trans h2'
          have hC_lo :
              2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
            have hcm : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
              unfold casimir3d
              have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
              nlinarith [sq_nonneg (Δ - 3 / 2)]
            exact hw_le_m94.trans hcm
          have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
            rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hℓ2, _, hΔ⟩
            · unfold casimir3d; simp; nlinarith [Nat.cast_nonneg (α := ℝ) k]
            · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
              unfold casimir3d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_ge hC_lo hC_hi x y

/-- Soundness of fast even box-chain checker (`checkEvenSpinBoxesFastTM2`), working uniformly for
any starting dimension `curN / curD` (both continuum `Δ ≥ 3` and single-correlator `Δ ≥ eCut`). -/
theorem evenSpinBoxesFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11W m12W m22W : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    (hm11 : WPolyEncloses S L m11W f11) (hm12 : WPolyEncloses S L m12W f12)
    (hm22 : WPolyEncloses S L m22W f22)
    {ds de : ℝ}
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2)
    {ℓ : ℕ} {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y) :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkEvenSpinBoxesFastTM2 S L sqrt2I m11W m12W m22W ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFastTM2 at hok
    simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    have hw_nonpos : (wStart : ℝ) ≤ 0 := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      by_contra hpos; push Not at hpos
      have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
      have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
        nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
      linarith
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have hokR : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hok
      rw [div_le_iff₀ hDpR]
      have h1 : (curN : ℝ) ≤ Δ * (curD : ℝ) := (div_le_iff₀ hcurDR).mp hΔ
      nlinarith
    refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hp_k : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (k : ℝ) := by linarith
    have hw_le_m94 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      have hp_pos : 0 ≤ (p0N : ℝ) / (Dp : ℝ) := div_nonneg hp0R.le hDpR.le
      have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ (Δ + 2 * (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hp_pos hp_k 2
      have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤
          2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 :=
        mul_le_mul_of_nonpos_left hsq (by
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
      have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
        have hden : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
        rw [show 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 =
            (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) by
              field_simp [hDwR.ne', hDpR.ne']; ring]
        rw [div_le_iff₀ hden]; linarith
      exact h1.trans h2'
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hcm : -(9 / 4 : ℝ) ≤ casimir3d Δ ℓ := by
        unfold casimir3d
        have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg (Δ - 3 / 2)]
      exact hw_le_m94.trans hcm
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, hΔu⟩ | ⟨hℓ2, _, hΔu⟩
      · unfold casimir3d; simp; nlinarith
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith
    exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) hp_k hC_lo hC_hi x y
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ B hode x y
    unfold checkEvenSpinBoxesFastTM2 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · have hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ := by
        have hlinkR : (box.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (box.DΔ : ℝ) := by
          exact_mod_cast hlink
        have h1 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
          rw [div_le_div_iff₀ hDΔR hcurDR]; exact hlinkR
        exact h1.trans hΔ
      exact evenBoxFast_nonneg hL hS h2 hDα αList hm11 hm12 hm22 hquad hDw hDp hp0 hbound hbox
        hlo hle B hode hconeE x y
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) B hode x y

/-- Soundness of all-even-spins fast continuum checker (`checkEvenContinuumFastTM2`). -/
theorem evenContinuumFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11W m12W m22W : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    (hm11 : WPolyEncloses S L m11W f11) (hm12 : WPolyEncloses S L m12W f12)
    (hm22 : WPolyEncloses S L m22W f22)
    {ds de : ℝ}
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (evenSpins : List (List EvenHeadBox))
    (hE : checkEvenContinuumFastTM2 S L sqrt2I m11W m12W m22W p0N Dp evenSpins = true)
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hode : EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k))) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  unfold checkEvenContinuumFastTM2 at hE
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
  rcases hE with ⟨hcut, hspins⟩
  have hev : Even ℓ := B.even_spin
  obtain ⟨idx, hℓeq⟩ : ∃ idx, ℓ = 2 * idx := ⟨ℓ / 2, by
    obtain ⟨m, rfl⟩ := hev; omega⟩
  by_cases hidx : idx < evenSpins.length
  · have hsp := hspins idx hidx
    rw [← hℓeq] at hsp
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    have hΔ0 : (dMin : ℝ) / (1 : ℕ) ≤ Δ := by
      simp only [dMin, Nat.cast_one, div_one]
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, hΔ⟩
      · simp only [↓reduceIte, Int.cast_ofNat]; exact hgap rfl
      · have hne : ℓ ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; push_cast; exact hΔ
    exact evenSpinBoxesFast_nonneg hL hS h2 hDα αList hm11 hm12 hm22 hquad hDw hDp hp0 hbound
      hconeE (evenSpins.getD idx []) dMin 1 (by decide) hsp hΔ0 B hode x y
  · have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    have hcutR : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
      exact_mod_cast hcut
    have hℓ_ge : 2 * evenSpins.length ≤ ℓ := by omega
    have hΔ_ge : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ Δ := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨_, _, hΔ⟩
      · have : evenSpins.length = 0 := by omega
        rw [this]; simp only [mul_zero, zero_add, Nat.cast_one]; linarith [hgap rfl]
      · have h1 : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast
          (show 2 * evenSpins.length + 1 ≤ ℓ + 1 by omega)
        linarith
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      rw [div_le_iff₀ hDpR]; nlinarith
    refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hw_nonpos : (wStart : ℝ) ≤ 0 := by
      have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
        exact_mod_cast hbound
      by_contra hpos; push Not at hpos
      have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
      have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
        nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
      linarith
    have hC0 : 0 ≤ casimir3d Δ ℓ := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, hΔ⟩
      · unfold casimir3d; simp; nlinarith [hgap rfl]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith
    have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
      have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
          (sq_nonneg _)
      linarith
    have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, hΔ⟩
      · unfold casimir3d; simp; nlinarith [hgap rfl]
      · have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        unfold casimir3d; nlinarith
    exact hconeE (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi x y

private theorem oddBoxFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosW pNegW : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) {box : OddHeadBox}
    (hbox : checkOddBoxFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr ℓ p0N Dp box = true)
    {Δ : ℝ} (hΔ0 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ)
    (hΔ1 : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ))
    (hgap : ℓ = 0 → 3 ≤ Δ)
    (B : MixedOddBlockDataL L hL ds de Δ ℓ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n))
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  unfold checkOddBoxFastTM2 at hbox
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨⟨hDΔ, hle⟩, hcut⟩, hpoleMeta⟩, hval_ok⟩
  have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  set h : ℝ := ((box.hiN - box.loN : ℤ) : ℝ) / (box.DΔ : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ box.hiN - box.loN by omega))
    hDΔR.le
  set hI := SInterval.ofRat S (box.hiN - box.loN) box.DΔ
  have hhI : hI.Mem S h := SInterval.mem_ofRat hS _ hDΔ
  set t : ℝ := Δ - (box.loN : ℝ) / (box.DΔ : ℝ)
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ h := by
    have : h = (box.hiN : ℝ) / (box.DΔ : ℝ) - (box.loN : ℝ) / (box.DΔ : ℝ) := by
      simp only [h, Int.cast_sub]; ring
    linarith
  have hΔ_eq : (box.loN : ℝ) / (box.DΔ : ℝ) + t = Δ := by simp [t]
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hδI : ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).Mem S (de - ds) :=
    SInterval.mem_sub hdeI hdsI
  have hPI : ((((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).mulF S
      ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr))).divNat 4).neg.Mem S
      (-((de - ds) ^ 2 / 4)) := by
    have hsq : (((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).mulF S
        ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr))).Mem S ((de - ds) ^ 2) := by
      simpa [sq] using SInterval.mem_mulF hS hδI hδI
    have hdiv := SInterval.mem_divNat hS hsq (by decide : 0 < 4)
    simpa [Nat.cast_ofNat] using SInterval.mem_neg hdiv
  have hPTM : (TM2.const ((((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).mulF S
      ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr))).divNat 4).neg).Mem S h
      (fun _ => -((de - ds) ^ 2 / 4)) := TM2.mem_const h hPI
  have hrhoP : ∀ j < box.K,
      (((SInterval.rhoHalf S sqrt2I).powList S box.K).getD j SInterval.zero).Mem S
        (rhoCoord (1 / 2) ^ j) := fun j hj =>
    SInterval.powList_mem hS (SInterval.mem_rhoHalf hS h2) box.K j (by omega)
  have htail : ∀ k : ℕ, box.K ≤ k →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
        ((-1) ^ (ℓ + k)) (Δ + k) := by
    intro k hk
    have hkR : (box.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + (k : ℝ) := by
      have hcutR : (p0N : ℝ) * (box.DΔ : ℝ) ≤
          ((box.loN : ℝ) + (box.K : ℝ) * (box.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcut
      rw [div_le_iff₀ hDpR]
      have h1 : (box.loN : ℝ) ≤ Δ * (box.DΔ : ℝ) := (div_le_iff₀ hDΔR).mp hΔ0
      have h2' : (box.K : ℝ) * (box.DΔ : ℝ) ≤ (k : ℝ) * (box.DΔ : ℝ) :=
        mul_le_mul_of_nonneg_right hkR hDΔR.le
      nlinarith
    have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · unfold casimir3d; simp; constructor <;> nlinarith [hgap rfl, Nat.cast_nonneg (α := ℝ) k]
      · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        unfold casimir3d; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) hp_ge hC_bounds.1 hC_bounds.2
    rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
    · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2
  have hsgn_ite : ∀ (j : ℕ) (p : ℝ),
      (if (ℓ + j) % 2 = 0 then
        (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) 1 p
      else
        (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (-1) p) =
      (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
        ((-1) ^ (ℓ + j)) p := by
    intro j p
    rcases Nat.even_or_odd (ℓ + j) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hmod : (ℓ + j) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    · have hmod : ¬ (ℓ + j) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  unfold oddHeadValFastTM2 at hval_ok
  simp only [SInterval.strict_eq, TM2.strict_eq, TM2.strictList_eq,
    SInterval.strictList_eq] at hval_ok
  cases hPole : box.isPole
  · -- Non-pole mode (`box.isPole = false`)
    rw [hPole] at hval_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hval_ok
    set ΔTM := TM2.var S (SInterval.ofRat S box.loN box.DΔ)
    have hΔTM : ΔTM.Mem S h (fun u => (box.loN : ℝ) / (box.DΔ : ℝ) + u) :=
      TM2.mem_var hS h (SInterval.mem_ofRat hS box.loN hDΔ)
    have hCTM := casimir3dTM2F_mem hS hhI hΔTM ℓ
    have hc4TM := diagODEC4TM2_mem hS hhI hΔTM ℓ
    have hCTM2 : (casimir3dTM2F S hI ΔTM ℓ).Mem S h
        (fun u => 2 * diagODEC2 ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ) := by
      convert hCTM using 1; ext u; unfold diagODEC2; ring
    cases hodeC : oddRpDiagODECoeffsTM2 S hI ΔTM (casimir3dTM2F S hI ΔTM ℓ)
        (diagODEC4TM2 S hI ΔTM ℓ) _ ℓ box.K false with
    | mk cs ok =>
      rw [hodeC] at hval_ok
      cases ok
      · simp at hval_ok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval_ok
        have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S h
            (fun u => oddRpDiagODECoeff ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ (de - ds) j) := by
          have h := oddRpDiagODECoeffsTM2_mem hS hhI ℓ box.K hΔTM hCTM2 hc4TM hPTM
            (by rw [hodeC])
          simpa [hodeC] using h
        have hgo := oddHeadValFastTM2_go_mem hS hhI hΔTM
          (fPos := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p)
          (fNeg := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
          (cFun := fun u => casimir3d ((box.loN : ℝ) / (box.DΔ : ℝ) + u) ℓ)
          (fun pTM pF hp => hPos.evalCollapsed_mem hS hhI hCTM hp)
          (fun pTM pF hp => hNeg.evalCollapsed_mem hS hhI hCTM hp)
          ℓ box.K hcs hrhoP TM2.zero (fun _ => 0) (TM2.mem_zero S h)
        have hnn := TM2.nonneg_of_isNonnegF hS hhI hh_nn hgo hval_ok.2 ht0 ht1
        simp only [zero_add, hΔ_eq] at hnn
        have hpiv : ∀ n : ℕ, 1 ≤ n →
            diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
          intro n hn
          rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
          · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
          · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
        refine B.pair_nonneg_of_diagODE hode hpiv (mixedVecOfIntList L Dα αList) box.K ?_ htail
        have hmul : 0 ≤ (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
            oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                ((-1) ^ (ℓ + k)) (Δ + k) := by
          rw [Finset.mul_sum]
          convert hnn using 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsgn_ite k (Δ + k)]; ring
        exact nonneg_of_mul_nonneg_right hmul hDα_pos
  · -- Pole-cancelled mode (`box.isPole = true`, `1 ≤ ℓ`, `box.loN = (ℓ + 1) * box.DΔ`)
    rw [hPole] at hpoleMeta hval_ok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      ↓reduceIte] at hpoleMeta hval_ok
    rcases hpoleMeta with ⟨hℓ1, hlo_eq⟩
    have hΔ_gt : (ℓ : ℝ) + 1 < Δ := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hΔu⟩
      · omega
      · exact hΔu
    have hlo_div : (box.loN : ℝ) / (box.DΔ : ℝ) = (ℓ : ℝ) + 1 := by
      rw [hlo_eq]; push_cast; field_simp [hDΔR.ne']
    have hΔ_eq' : ((ℓ + 1 : ℕ) : ℝ) + t = Δ := by
      have : ((ℓ + 1 : ℕ) : ℝ) = (box.loN : ℝ) / (box.DΔ : ℝ) := by
        rw [hlo_div]; push_cast; rfl
      linarith
    set ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
    have hΔTM : ΔTM.Mem S h (fun u => ((ℓ + 1 : ℕ) : ℝ) + u) := by
      have := TM2.mem_var hS h (SInterval.mem_ofInt hS ((ℓ + 1 : ℕ) : ℤ))
      dsimp only [ΔTM]
      simpa using this
    have hCTM := casimir3dTM2F_mem hS hhI hΔTM ℓ
    have hc4TM := diagODEC4TM2_mem hS hhI hΔTM ℓ
    have hCTM2 : (casimir3dTM2F S hI ΔTM ℓ).Mem S h
        (fun u => 2 * diagODEC2 (((ℓ + 1 : ℕ) : ℝ) + u) ℓ) := by
      convert hCTM using 1; ext u; unfold diagODEC2; ring
    cases hodeC : oddRpDiagODECoeffsTM2 S hI ΔTM (casimir3dTM2F S hI ΔTM ℓ)
        (diagODEC4TM2 S hI ΔTM ℓ) _ ℓ box.K true with
    | mk cs ok =>
      rw [hodeC] at hval_ok
      cases ok
      · simp at hval_ok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval_ok
        have hcs : ∀ j < box.K, (cs.getD j TM2.zero).Mem S h
            (fun u => oddRpDiagODECoeffPole (((ℓ + 1 : ℕ) : ℝ) + u) ℓ (de - ds) j) := by
          have h := oddRpDiagODECoeffsTM2_pole_mem hS hhI ℓ box.K hΔTM hCTM2 hc4TM hPTM
            (by rw [hodeC])
          simpa [hodeC] using h
        have hgo := oddHeadValFastTM2_go_mem hS hhI hΔTM
          (fPos := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p)
          (fNeg := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
          (cFun := fun u => casimir3d (((ℓ + 1 : ℕ) : ℝ) + u) ℓ)
          (fun pTM pF hp => hPos.evalCollapsed_mem hS hhI hCTM hp)
          (fun pTM pF hp => hNeg.evalCollapsed_mem hS hhI hCTM hp)
          ℓ box.K hcs hrhoP TM2.zero (fun _ => 0) (TM2.mem_zero S h)
        have hnn := TM2.nonneg_of_isNonnegF hS hhI hh_nn hgo hval_ok.2 ht0 ht1
        simp only [zero_add, hΔ_eq'] at hnn
        refine B.pair_nonneg_of_diagODE_pole hℓ1 hΔ_gt hode (mixedVecOfIntList L Dα αList)
          box.K ?_ htail
        have hmul : 0 ≤ (Dα : ℝ) * ∑ k ∈ Finset.range box.K,
            oddRpDiagODECoeffPole Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                ((-1) ^ (ℓ + k)) (Δ + k) := by
          rw [Finset.mul_sum]
          convert hnn using 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsgn_ite k (Δ + k)]; ring
        exact nonneg_of_mul_nonneg_right hmul hDα_pos

/-- Soundness of fast odd box-chain checker (`checkOddSpinBoxesFastTM2`). -/
theorem oddSpinBoxesFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosW pNegW : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    {ℓ : ℕ} {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) :
    ∀ (boxes : List OddHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      checkOddSpinBoxesFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
        ℓ p0N Dp curN curD boxes = true →
      ∀ {Δ : ℝ}, (curN : ℝ) / (curD : ℝ) ≤ Δ → (ℓ = 0 → 3 ≤ Δ) →
      ∀ (B : MixedOddBlockDataL L hL ds de Δ ℓ),
        OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n) →
        0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hok Δ hΔ hgap B hode
    unfold checkOddSpinBoxesFastTM2 at hok
    simp only [decide_eq_true_eq] at hok
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      have hokR : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by exact_mod_cast hok
      rw [div_le_iff₀ hDpR]
      have h1 : (curN : ℝ) ≤ Δ * (curD : ℝ) := (div_le_iff₀ hcurDR).mp hΔ
      nlinarith
    have hpiv : ∀ n : ℕ, 1 ≤ n →
        diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
      intro n hn
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
      · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
    refine B.pair_nonneg_of_diagODE hode hpiv (mixedVecOfIntList L Dα αList) 0 (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · unfold casimir3d; simp; constructor <;> nlinarith [hgap rfl]
      · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        unfold casimir3d; constructor <;> nlinarith
    have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) (by linarith) hC_bounds.1 hC_bounds.2
    rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
    · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2
  | cons box rest ih =>
    intro curN curD hcurD hok Δ hΔ hgap B hode
    unfold checkOddSpinBoxesFastTM2 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hDΔ, hlink⟩, hbox⟩, hrest⟩
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hDΔR : (0 : ℝ) < (box.DΔ : ℝ) := by exact_mod_cast hDΔ
    by_cases hle : Δ ≤ (box.hiN : ℝ) / (box.DΔ : ℝ)
    · have hlo : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ Δ := by
        have hlinkR : (box.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (box.DΔ : ℝ) := by
          exact_mod_cast hlink
        have h1 : (box.loN : ℝ) / (box.DΔ : ℝ) ≤ (curN : ℝ) / (curD : ℝ) := by
          rw [div_le_div_iff₀ hDΔR hcurDR]; exact hlinkR
        exact h1.trans hΔ
      exact oddBoxFast_nonneg hL hS h2 hDα αList hDr hs0 hs1 he0 he1 hPos hNeg hDp hbox
        hlo hle hgap B hode hconeO
    · exact ih box.hiN box.DΔ hDΔ hrest (le_of_not_ge hle) hgap B hode

/-- Soundness of all-odd-spins fast continuum checker (`checkOddContinuumFastTM2`). -/
theorem oddContinuumFast_nonneg {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {pPosW pNegW : WPolyI}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (oddSpins : List (List OddHeadBox))
    (hO : checkOddContinuumFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hode : OddRpDiagODE Δ ℓ (de - ds) (fun n => B.F.rpCoeff n)) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  unfold checkOddContinuumFastTM2 at hO
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hO
  rcases hO with ⟨hcut, hspins⟩
  by_cases hℓ : ℓ < oddSpins.length
  · have hsp := hspins ℓ hℓ
    let dMin : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    have hΔ0 : (dMin : ℝ) / (1 : ℕ) ≤ Δ := by
      simp only [dMin, Nat.cast_one, div_one]
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔ⟩
      · simp only [↓reduceIte, Int.cast_ofNat]; exact hgap rfl
      · have hne : ℓ ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; push_cast; exact hΔ.le
    exact oddSpinBoxesFast_nonneg hL hS h2 hDα αList hDr hs0 hs1 he0 he1 hPos hNeg hDp hconeO
      (oddSpins.getD ℓ []) dMin 1 (by decide) hsp hΔ0 hgap B hode
  · have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hcutR : (p0N : ℝ) ≤ ((oddSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
      exact_mod_cast hcut
    have hΔ_ge : ((oddSpins.length + 1 : ℕ) : ℝ) ≤ Δ := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hΔ⟩
      · have : oddSpins.length = 0 := by omega
        rw [this]; simp only [zero_add, Nat.cast_one]; linarith [hgap rfl]
      · have h1 : ((oddSpins.length + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by
          exact_mod_cast (show oddSpins.length + 1 ≤ ℓ + 1 by omega)
        linarith
    have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by
      rw [div_le_iff₀ hDpR]; nlinarith
    have hpiv : ∀ n : ℕ, 1 ≤ n →
        diagODER0 (Δ + (n : ℝ)) (diagODEC2 Δ ℓ) (diagODEC4 Δ ℓ) ≠ 0 := by
      intro n hn
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · exact (oddDiagODEPivot_pos (Or.inl ⟨rfl, hgap rfl⟩) hn).ne'
      · exact (oddDiagODEPivot_pos (Or.inr ⟨hℓ1, hΔu⟩) hn).ne'
    refine B.pair_nonneg_of_diagODE hode hpiv (mixedVecOfIntList L Dα αList) 0 (by simp) ?_
    intro k _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hC_bounds : 0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * (Δ + (k : ℝ)) ^ 2 := by
      rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔu⟩
      · unfold casimir3d; simp; constructor <;> nlinarith [hgap rfl]
      · have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        unfold casimir3d; constructor <;> nlinarith
    have hc := hconeO (casimir3d Δ ℓ) (Δ + (k : ℝ)) (by linarith) hC_bounds.1 hC_bounds.2
    rcases Nat.even_or_odd (ℓ + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
    · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2

/-- Soundness of fast isolated cell checker (`checkIsoFastCell`). -/
theorem isoFastCell_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11W m12W m22W pPosW pNegW : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {Keps Ksig : ℕ}
    (hiso : checkIsoFastCell S L M sqrt2I roots m11W m12W m22W pPosW pNegW
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hm11 : WPolyEncloses S L m11W f11) (hm12 : WPolyEncloses S L m12W f12)
    (hm22 : WPolyEncloses S L m22W f22)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2)
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (Sol.epsBlock.vec x y) +
        x ^ 2 * mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec := by
  unfold checkIsoFastCell at hiso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiso
  rcases hiso with ⟨⟨⟨⟨⟨⟨hse, hs_half⟩, hs_one⟩, he_half⟩, hcutE⟩, hcutS⟩, hmat_ok⟩
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hds_gt : 1 / 2 < ds := by
    have h1 : (Dr : ℝ) < 2 * (sLoN : ℝ) := by exact_mod_cast hs_half
    have h2' : (1 / 2 : ℝ) < (sLoN : ℝ) / (Dr : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hDrR]; linarith
    linarith
  have hds_lt : ds < 1 := by
    have h1 : (sHiN : ℝ) < (Dr : ℝ) := by exact_mod_cast hs_one
    have h2' : (sHiN : ℝ) / (Dr : ℝ) < 1 := (div_lt_one hDrR).mpr h1
    linarith
  have hde_gt : 1 / 2 < de := by
    have h1 : (Dr : ℝ) < 2 * (eLoN : ℝ) := by exact_mod_cast he_half
    have h2' : (1 / 2 : ℝ) < (eLoN : ℝ) / (Dr : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hDrR]; linarith
    linarith
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hC0_le : ∀ Δ p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 := by
    intro Δ p hp
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    have hsq : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hp0R.le hDpR.le) hp 2
    have h1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤
        2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
    have h2' : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
      have hden : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
      rw [show 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 =
          (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) by
            field_simp [hDwR.ne', hDpR.ne']; ring]
      rw [div_le_iff₀ hden]; linarith
    have hcm : -(9 / 4 : ℝ) ≤ casimir3d Δ 0 := by
      unfold casimir3d; simp; nlinarith [sq_nonneg (Δ - 3 / 2)]
    exact (h1.trans h2').trans hcm
  set α := mixedVecOfIntList L Dα αList
  have hrho_pos : 0 < rhoCoord (1 / 2) := by have := four_rhoCoord_half_pos; linarith
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hh0 : SInterval.zero.Mem S 0 := SInterval.mem_zero S
  have hdsTM : (TM2.const (rectSideI S sLoN sHiN Dr)).Mem S 0 (fun _ => ds) := TM2.mem_const 0 hdsI
  have hdeTM : (TM2.const (rectSideI S eLoN eHiN Dr)).Mem S 0 (fun _ => de) := TM2.mem_const 0 hdeI
  have hcEps := casimir3dTM2F_mem hS hh0 hdeTM 0
  have hcSig := casimir3dTM2F_mem hS hh0 hdsTM 0
  have hcEps2 : (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S eLoN eHiN Dr)) 0).Mem S 0
      (fun _ => 2 * diagODEC2 de 0) := by convert hcEps using 1; ext _; unfold diagODEC2; ring
  have hcSig2 : (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S sLoN sHiN Dr)) 0).Mem S 0
      (fun _ => 2 * diagODEC2 ds 0) := by convert hcSig using 1; ext _; unfold diagODEC2; ring
  have hz4E : TM2.zero.Mem S 0 (fun _ => diagODEC4 de 0) := by
    simpa [diagODEC4] using TM2.mem_zero S 0
  have hz4S : TM2.zero.Mem S 0 (fun _ => diagODEC4 ds 0) := by
    simpa [diagODEC4] using TM2.mem_zero S 0
  have hδI : ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).Mem S (de - ds) :=
    SInterval.mem_sub hdeI hdsI
  have hPI : ((((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).mulF S
      ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr))).divNat 4).neg.Mem S
      (-((de - ds) ^ 2 / 4)) := by
    have hsq : (((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).mulF S
        ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr))).Mem S ((de - ds) ^ 2) := by
      simpa [sq] using SInterval.mem_mulF hS hδI hδI
    simpa [Nat.cast_ofNat] using SInterval.mem_neg (SInterval.mem_divNat hS hsq (by decide : 0 < 4))
  have hPTM := TM2.mem_const 0 hPI
  have hkapI := isoKappaI_mem hS h2 hroots hDr hse hs0 hs1 he0 he1
  have hrhoI := SInterval.mem_rhoHalf hS h2
  have hrho2 : ((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).Mem S
      (rhoCoord (1 / 2) ^ 2) := by simpa [sq] using SInterval.mem_mulF hS hrhoI hrhoI
  cases heC : evenDiagODECoeffsTM2 S SInterval.zero (TM2.const (rectSideI S eLoN eHiN Dr))
      (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S eLoN eHiN Dr)) 0) TM2.zero 0 Keps with
  | mk csE okE =>
    cases hsC : oddRpDiagODECoeffsTM2 S SInterval.zero (TM2.const (rectSideI S sLoN sHiN Dr))
        (casimir3dTM2F S SInterval.zero (TM2.const (rectSideI S sLoN sHiN Dr)) 0) TM2.zero
        (TM2.const _) 0 Ksig false with
    | mk csS okS =>
      rw [heC, hsC] at hmat_ok
      dsimp only at hmat_ok
      have hoks : okE = true ∧ okS = true := by
        cases okE <;> cases okS <;> simp_all
      rcases hoks with ⟨rfl, rfl⟩
      simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmat_ok
      have hcsE : ∀ j < Keps, (csE.getD j TM2.zero).Mem S 0 (fun _ => evenDiagODECoeff de 0 j) := by
        have h := evenDiagODECoeffsTM2_mem hS hh0 0 Keps hdeTM hcEps2 hz4E (by rw [heC])
        simpa [heC] using h
      have hcsS : ∀ j < Ksig,
          (csS.getD j TM2.zero).Mem S 0 (fun _ => oddRpDiagODECoeff ds 0 (de - ds) j) := by
        have h := oddRpDiagODECoeffsTM2_mem hS hh0 0 Ksig hdsTM hcSig2 hz4S hPTM (by rw [hsC])
        simpa [hsC] using h
      have hrho2P : ∀ j < Keps,
          ((((SInterval.rhoHalf S sqrt2I).mulF S (SInterval.rhoHalf S sqrt2I)).powList S Keps).getD
            j SInterval.zero).Mem S (rhoCoord (1 / 2) ^ (2 * j)) := fun j hj => by
        simpa [pow_mul] using SInterval.powList_mem hS hrho2 Keps j (by omega)
      have hrhoP : ∀ j < Ksig,
          (((SInterval.rhoHalf S sqrt2I).powList S Ksig).getD j SInterval.zero).Mem S
            (rhoCoord (1 / 2) ^ j) := fun j hj =>
        SInterval.powList_mem hS hrhoI Ksig j (by omega)
      have hgoE := evenHeadMatFastTM2_go_mem hS hh0 hdeTM
        (fun pTM pF hp => hm11.evalCollapsed_mem hS hh0 hcEps hp)
        (fun pTM pF hp => hm12.evalCollapsed_mem hS hh0 hcEps hp)
        (fun pTM pF hp => hm22.evalCollapsed_mem hS hh0 hcEps hp)
        0 Keps hcsE hrho2P TM2.zero TM2.zero TM2.zero (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (TM2.mem_zero S 0) (TM2.mem_zero S 0) (TM2.mem_zero S 0)
      have hgoS := oddHeadValFastTM2_go_mem hS hh0 hdsTM
        (fPos := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p)
        (fNeg := fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
        (cFun := fun _ => casimir3d ds 0)
        (fun pTM pF hp => hPos.evalCollapsed_mem hS hh0 hcSig hp)
        (fun pTM pF hp => hNeg.evalCollapsed_mem hS hh0 hcSig hp)
        0 Ksig hcsS hrhoP TM2.zero (fun _ => 0) (TM2.mem_zero S 0)
      cases hgrE : evenHeadMatFastTM2_go S SInterval.zero (TM2.const (rectSideI S eLoN eHiN Dr))
          (m11W.collapseC_TM2 S L SInterval.zero _) (m12W.collapseC_TM2 S L SInterval.zero _)
          (m22W.collapseC_TM2 S L SInterval.zero _) _ csE Keps TM2.zero TM2.zero TM2.zero with
      | mk e11 e12e22 =>
        rcases e12e22 with ⟨e12, e22⟩
        rw [hgrE] at hmat_ok hgoE
        dsimp only at hmat_ok hgoE
        have ha11 := TM2.mem_add hgoE.1 (TM2.mem_smulIF hS hkapI hgoS)
        have hpsd := TM2.quadForm_nonneg_of_isPsdF hS hh0 le_rfl ha11 hgoE.2.1 hgoE.2.2 hmat_ok
          le_rfl le_rfl x y
        simp only [zero_add] at hpsd
        clear hmat_ok hgrE hgoE hgoS ha11 heC hsC hcsE hcsS hrho2P hrhoP
        -- Decompose epsBlock.vec and sigBlock.vec into head + tail using ODE uniqueness:
        set fE : ℕ → ℝ := fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0 *
          evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y
        obtain ⟨hsfE, heqE⟩ := mixedPairL_tsum α
          (fun k => Sol.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0)
          (fun k => evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * k) x y)
          (Sol.epsBlock.hsumm x y)
        set fS : ℕ → ℝ := fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0 *
          oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)
        obtain ⟨hsfS, heqS⟩ := mixedPairL_tsum α
          (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
          (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
          Sol.sigBlock.hsumm
        rw [show mixedPairL α (Sol.epsBlock.vec x y) = ∑' k, fE k from heqE,
          show mixedPairL α Sol.sigBlock.vec = ∑' k, fS k from heqS,
          ← (show Summable fE from hsfE).sum_add_tsum_nat_add Keps,
          ← (show Summable fS from hsfS).sum_add_tsum_nat_add Ksig]
        have htailE : 0 ≤ ∑' k, fE (k + Keps) := tsum_nonneg fun k => by
          refine mul_nonneg (mul_nonneg (Sol.epsBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
          have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ de + 2 * ((k + Keps : ℕ) : ℝ) := by
            have hcutR : (p0N : ℝ) * (Dr : ℝ) ≤
                ((eLoN : ℝ) + 2 * (Keps : ℝ) * (Dr : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutE
            have h1 : (eLoN : ℝ) ≤ de * (Dr : ℝ) := (div_le_iff₀ hDrR).mp he0
            have hkR : (Keps : ℝ) ≤ ((k + Keps : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left Keps k
            have h2' : (Keps : ℝ) * (Dr : ℝ) ≤ ((k + Keps : ℕ) : ℝ) * (Dr : ℝ) :=
              mul_le_mul_of_nonneg_right hkR hDrR.le
            rw [div_le_iff₀ hDpR]
            have h3 : ((eLoN : ℝ) + 2 * (Keps : ℝ) * (Dr : ℝ)) * (Dp : ℝ) ≤
                (de * (Dr : ℝ) + 2 * (((k + Keps : ℕ) : ℝ) * (Dr : ℝ))) * (Dp : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hDpR.le
            have h4 : (p0N : ℝ) * (Dr : ℝ) ≤
                ((de + 2 * ((k + Keps : ℕ) : ℝ)) * (Dp : ℝ)) * (Dr : ℝ) := by
              nlinarith
            exact le_of_mul_le_mul_right h4 hDrR
          exact hconeE (casimir3d de 0) _ hp_ge (hC0_le de _ hp_ge)
            (by
              unfold casimir3d
              simp only [Nat.cast_zero]
              nlinarith [hde_gt, Nat.cast_nonneg (α := ℝ) (k + Keps)])
            x y
        have htailS : 0 ≤ ∑' k, fS (k + Ksig) := tsum_nonneg fun k => by
          refine mul_nonneg (mul_nonneg (Sol.sigBlock.hc_nonneg _) (radialPow_zero_pos _).le) ?_
          have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ ds + ((k + Ksig : ℕ) : ℝ) := by
            have hcutR : (p0N : ℝ) * (Dr : ℝ) ≤
                ((sLoN : ℝ) + (Ksig : ℝ) * (Dr : ℝ)) * (Dp : ℝ) := by exact_mod_cast hcutS
            have h1 : (sLoN : ℝ) ≤ ds * (Dr : ℝ) := (div_le_iff₀ hDrR).mp hs0
            have hkR : (Ksig : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left Ksig k
            have h2' : (Ksig : ℝ) * (Dr : ℝ) ≤ ((k + Ksig : ℕ) : ℝ) * (Dr : ℝ) :=
              mul_le_mul_of_nonneg_right hkR hDrR.le
            rw [div_le_iff₀ hDpR]
            have h3 : ((sLoN : ℝ) + (Ksig : ℝ) * (Dr : ℝ)) * (Dp : ℝ) ≤
                (ds * (Dr : ℝ) + ((k + Ksig : ℕ) : ℝ) * (Dr : ℝ)) * (Dp : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hDpR.le
            have h4 : (p0N : ℝ) * (Dr : ℝ) ≤
                ((ds + ((k + Ksig : ℕ) : ℝ)) * (Dp : ℝ)) * (Dr : ℝ) := by
              nlinarith
            exact le_of_mul_le_mul_right h4 hDrR
          have hc := hconeO (casimir3d ds 0) _ hp_ge (hC0_le ds _ hp_ge)
            (by
              unfold casimir3d
              simp only [Nat.cast_zero]
              nlinarith [hds_gt, Nat.cast_nonneg (α := ℝ) (k + Ksig)])
          rcases Nat.even_or_odd (0 + (k + Ksig)) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]; exact hc.1
          · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact hc.2
        -- Head scaling: c_0(ε) r^{de} = (4 ρ(1/2))^{de}, c_0(σ) r^{ds} = kap * (4 ρ)^{de}
        have h4r_pos : 0 < 4 * rhoCoord (1 / 2) := four_rhoCoord_half_pos
        have hprefE : Sol.epsBlock.F.levelSum 0 * radialPow de 0 = (4 * rhoCoord (1 / 2)) ^ de := by
          rw [Sol.heps_norm]; unfold radialPow; simp only [add_zero]
          rw [Real.mul_rpow (by positivity) hrho_pos.le]
        have hprefS : Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0 =
            (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
          rw [Sol.hsig_norm]; unfold radialPow; simp only [add_zero]
          rw [← Real.mul_rpow (by positivity) hrho_pos.le, ← Real.rpow_add h4r_pos, add_sub_cancel]
        have hratE := Sol.heps_ode.eq_mul_coeff
          (fun k hk => (evenDiagODEPivot_pos (Or.inl ⟨rfl, hde_gt⟩) hk).ne')
        have hratS := Sol.hsig_ode.eq_mul_coeff
          (fun n hn => oddDiagODEPivot_ne_zero_sig hds_gt hds_lt hn)
        have hheadE : ∑ k ∈ Finset.range Keps, fE k =
            (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
              evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y := by
          rw [← hprefE, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : radialPow (de + 2 * k) 0 = radialPow de 0 * rhoCoord (1 / 2) ^ (2 * k) := by
            simp only [radialPow, add_zero]
            rw [Real.rpow_add hrho_pos,
              show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          simp only [fE, hratE k, hpow]; ring
        have hheadS : ∑ k ∈ Finset.range Ksig, fS k =
            (4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
              ∑ k ∈ Finset.range Ksig,
                oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k)) := by
          rw [← mul_assoc, ← hprefS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : radialPow (ds + k) 0 = radialPow ds 0 * rhoCoord (1 / 2) ^ k := by
            simp only [radialPow, add_zero]
            rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
          simp only [fS, hratS k, hpow]; ring
        have hhead_comb : 0 ≤ (Dα : ℝ) * (∑ k ∈ Finset.range Keps,
              evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
            x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
              oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by
          have heq : (Dα : ℝ) * (∑ k ∈ Finset.range Keps,
                evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
              x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
              ((∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f11 (casimir3d de 0) (de + 2 * j)) +
                (4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ j ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                    (if (0 + j) % 2 = 0 then
                      (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                     else
                      (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j))) * x ^ 2 +
              2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f12 (casimir3d de 0) (de + 2 * j)) * x * y +
              (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f22 (casimir3d de 0) (de + 2 * j)) * y ^ 2 := by
            have hE_sum : (Dα : ℝ) * ∑ j ∈ Finset.range Keps,
                  evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y =
                (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f11 (casimir3d de 0) (de + 2 * j)) * x ^ 2 +
                2 * (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f12 (casimir3d de 0) (de + 2 * j)) * x * y +
                (∑ j ∈ Finset.range Keps, evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                  f22 (casimir3d de 0) (de + 2 * j)) * y ^ 2 := by
              rw [Finset.mul_sum]
              simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hq := hquad (casimir3d de 0) (de + 2 * j) x y
              calc (Dα : ℝ) * (evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y)
                  = evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    ((Dα : ℝ) * evenQuadL hL α ds de (casimir3d de 0) (de + 2 * j) x y) := by ring
                _ = evenDiagODECoeff de 0 j * rhoCoord (1 / 2) ^ (2 * j) *
                    (f11 (casimir3d de 0) (de + 2 * j) * x ^ 2 +
                      2 * f12 (casimir3d de 0) (de + 2 * j) * x * y +
                      f22 (casimir3d de 0) (de + 2 * j) * y ^ 2) := by rw [hq]
                _ = _ := by ring
            have hS_sum : (Dα : ℝ) * ∑ j ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j) =
                ∑ j ∈ Finset.range Ksig,
                  oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                    (if (0 + j) % 2 = 0 then
                      (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) 1 (ds + j)
                     else
                      (Dα : ℝ) * oddPsiL hL α ds de (casimir3d ds 0) (-1) (ds + j)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases Nat.even_or_odd (0 + j) with ⟨m, hm⟩ | ⟨m, hm⟩
              · have hmod : (0 + j) % 2 = 0 := by omega
                simp only [hmod, ↓reduceIte]
                rw [hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
                ring
              · have hmod : ¬ (0 + j) % 2 = 0 := by omega
                simp only [hmod, ↓reduceIte]
                rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
                ring
            rw [mul_add, hE_sum]
            have hS_mul : (Dα : ℝ) * (x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j * rhoCoord (1 / 2) ^ j *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) =
                ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                  ((Dα : ℝ) * ∑ j ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) j *
                    rhoCoord (1 / 2) ^ j *
                    oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + j)) (ds + j))) *
                  x ^ 2 := by ring
            rw [hS_mul, hS_sum]; ring
          rw [heq]; simp only [zero_add]; exact hpsd
        have hhead_nn := nonneg_of_mul_nonneg_right hhead_comb hDα_pos
        have hhead_tot :
            0 ≤ ∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k := by
          rw [hheadE, hheadS]
          have : (4 * rhoCoord (1 / 2)) ^ de * (∑ k ∈ Finset.range Keps,
                evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
              x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
                oddRpDiagODECoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) =
              (4 * rhoCoord (1 / 2)) ^ de * ∑ k ∈ Finset.range Keps,
                evenDiagODECoeff de 0 k * rhoCoord (1 / 2) ^ (2 * k) *
                  evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
              x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ de * ((4 * rhoCoord (1 / 2)) ^ (ds - de) *
                ∑ k ∈ Finset.range Ksig, oddRpDiagODECoeff ds 0 (de - ds) k *
                  rhoCoord (1 / 2) ^ k *
                  oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))) := by ring
          rw [← this]
          exact mul_nonneg (Real.rpow_pos_of_pos h4r_pos de).le hhead_nn
        have htail_tot : 0 ≤ x ^ 2 * ∑' k, fS (k + Ksig) := mul_nonneg (sq_nonneg x) htailS
        have htot : (∑ k ∈ Finset.range Keps, fE k + ∑' k, fE (k + Keps)) +
            x ^ 2 * (∑ k ∈ Finset.range Ksig, fS k + ∑' k, fS (k + Ksig)) =
            (∑ k ∈ Finset.range Keps, fE k + x ^ 2 * ∑ k ∈ Finset.range Ksig, fS k) +
              ∑' k, fE (k + Keps) + x ^ 2 * ∑' k, fS (k + Ksig) := by ring
        rw [htot]
        exact add_nonneg (add_nonneg hhead_tot htailE) htail_tot

private theorem exists_subgrid_idx {lo hi x : ℝ} {n : ℕ} (hn : 0 < n) (h0 : lo ≤ x) (h1 : x ≤ hi) :
    ∃ i < n, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
      x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  suffices ∀ k ≤ n, x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ) → 0 < k →
      ∃ i < k, lo + (i : ℝ) * (hi - lo) / (n : ℝ) ≤ x ∧
        x ≤ lo + ((i + 1 : ℕ) : ℝ) * (hi - lo) / (n : ℝ) by
    refine this n le_rfl ?_ hn
    have : lo + (n : ℝ) * (hi - lo) / (n : ℝ) = hi := by field_simp [hnR.ne']; ring
    linarith
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro hkn hx _
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨0, Nat.zero_lt_one, by simpa using h0, hx⟩
    · by_cases hmid : x ≤ lo + (k : ℝ) * (hi - lo) / (n : ℝ)
      · obtain ⟨i, hik, ha, hb⟩ := ih (by omega) hmid (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, ha, hb⟩
      · exact ⟨k, Nat.lt_succ_self k, le_of_not_ge hmid, hx⟩

/-- Soundness of the `nS × nE` sub-grid isolated checker (`checkIsoFastSubGrid`). -/
theorem isoFastSubGrid_nonneg.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {m11W m12W m22W pPosW pNegW : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {wStart p0N : ℤ} {Dw Dp : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hp0 : 0 < p0N) (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {Keps Ksig nS nE : ℕ}
    (hiso : checkIsoFastSubGrid S L M sqrt2I roots m11W m12W m22W pPosW pNegW
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hm11 : WPolyEncloses S L m11W f11) (hm12 : WPolyEncloses S L m12W f12)
    (hm22 : WPolyEncloses S L m22W f22)
    (hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2)
    (hPos : WPolyEncloses S L pPosW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p))
    (hNeg : WPolyEncloses S L pNegW
      (fun C p => (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (Sol.epsBlock.vec x y) +
        x ^ 2 * mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec := by
  unfold checkIsoFastSubGrid at hiso
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hiso
  rcases hiso with ⟨⟨hnS, hnE⟩, hcells⟩
  obtain ⟨i, hi, his0, his1⟩ := exists_subgrid_idx hnS hs0 hs1
  obtain ⟨j, hj, hje0, hje1⟩ := exists_subgrid_idx hnE he0 he1
  have hcell := hcells i hi j hj
  have hDr_sub : 0 < Dr * nS * nE := Nat.mul_pos (Nat.mul_pos hDr hnS) hnE
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hnSR : (0 : ℝ) < (nS : ℝ) := by exact_mod_cast hnS
  have hnER : (0 : ℝ) < (nE : ℝ) := by exact_mod_cast hnE
  have hs0' : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
      ((Dr * nS * nE : ℕ) : ℝ) ≤ ds := by
    have : (((sLoN * (nS : ℤ) + (i : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) =
        (sLoN : ℝ) / (Dr : ℝ) + (i : ℝ) * ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) /
          (nS : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
    linarith
  have hs1' : ds ≤ (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
      ((Dr * nS * nE : ℕ) : ℝ) := by
    have : (((sLoN * (nS : ℤ) + ((i + 1 : ℕ) : ℤ) * (sHiN - sLoN)) * (nE : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) =
        (sLoN : ℝ) / (Dr : ℝ) + ((i + 1 : ℕ) : ℝ) *
          ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) / (nS : ℝ) := by
      push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
    linarith
  have he0' : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
      ((Dr * nS * nE : ℕ) : ℝ) ≤ de := by
    have : (((eLoN * (nE : ℤ) + (j : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) =
        (eLoN : ℝ) / (Dr : ℝ) + (j : ℝ) * ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) /
          (nE : ℝ) := by push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
    linarith
  have he1' : de ≤ (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
      ((Dr * nS * nE : ℕ) : ℝ) := by
    have : (((eLoN * (nE : ℤ) + ((j + 1 : ℕ) : ℤ) * (eHiN - eLoN)) * (nS : ℤ) : ℤ) : ℝ) /
        ((Dr * nS * nE : ℕ) : ℝ) =
        (eLoN : ℝ) / (Dr : ℝ) + ((j + 1 : ℕ) : ℝ) *
          ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) / (nE : ℝ) := by
      push_cast; field_simp [hDrR.ne', hnSR.ne', hnER.ne']
    linarith
  exact isoFastCell_nonneg hL hS h2 hroots hDα αList hDr_sub hDw hDp hp0 hbound hcell
    hs0' hs1' he0' he1' hm11 hm12 hm22 hquad hPos hNeg hconeE hconeO Sol x y

/-- **Master `Λ`-arbitrary Fast 2D-Rectangle Exclusion Theorem (`P46-C2b-6`)**:
using pre-verified `(C, p)` polynomial tables `(m11W, m12W, m22W, pPosW, pNegW)` (via
`checkEvenMatW` / `checkOddPsiW` from `P46-C2b-4`), the `O(K)` 1D diagonal ODE (zero resonances!),
and pure-`Nat` sign-split `TM2`, proves `¬ isingMixedODE L hL ds de` uniformly across
`[sLoN / Dr, sHiN / Dr] × [eLoN / Dr, eHiN / Dr]` via pure-kernel `decide +kernel`. -/
theorem not_isingMixedODE_on_rect_fast.{u, v} (S L M : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    {roots : List SInterval} (hroots : checkDyadicRoots S M sqrt2I roots = true)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW pmTableW rpTableW : List (List WPolyI))
    (m11W m12W m22W pPosW pNegW : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (Keps Ksig nS nE : ℕ)
    (evenSpins : List (List EvenHeadBox)) (oddSpins : List (List OddHeadBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hpmT : ∀ ds de, (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ n m, 2 * n + m ≤ L →
        WPolyEncloses S (2 * n + m) ((pmTableW.getD n []).getD m WPolyI.zero)
          (fun C p => pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ ds de, (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ n m, 2 * n + m ≤ L →
        WPolyEncloses S (2 * n + m) ((rpTableW.getD n []).getD m WPolyI.zero)
          (fun C p => rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hmat : checkEvenMatW S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11W m12W m22W = true)
    (hpsi : checkOddPsiW S L sLoN sHiN eLoN eHiN Dr αList pmTableW rpTableW pPosW pNegW = true)
    (hconeE : allPsdConePartitionI S L m11W m12W m22W p0N Dw Dp ws = true)
    (hconePos : allNonnegConePartitionI L pPosW p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionI L pNegW p0N Dw Dp ws = true)
    (hid : checkIdRectI S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoFastSubGrid S L M sqrt2I roots m11W m12W m22W pPosW pNegW
      sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig nS nE = true)
    (hE : checkEvenContinuumFastTM2 S L sqrt2I m11W m12W m22W p0N Dp evenSpins = true)
    (hO : checkOddContinuumFastTM2 S L sqrt2I pPosW pNegW sLoN sHiN eLoN eHiN Dr
      p0N Dp oddSpins = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  rintro ⟨Sol⟩
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad⟩ :=
    checkEvenMatW_encloses hL hS hDα αList eqTableW heqT m11W m12W m22W hDr hmat hs0 hs1 he0 he1
  obtain ⟨hPos, hNeg⟩ :=
    checkOddPsiW_encloses hL hS hDα αList pmTableW rpTableW hDr pPosW pNegW hpsi hs0 hs1 he0 he1
      (hpmT ds de hs0 hs1 he0 he1) (hrpT ds de hs0 hs1 he0 he1)
  have hconeE_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    intro C p hp hC0 hC1 x y
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    exact evenQuadL_nonneg_on_rect_cone_witness S L hL hS Dα hDα αList eqTableW heqT
      m11W m12W m22W sLoN sHiN eLoN eHiN Dr hDr wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast
      hmat hconeE hs0 hs1 he0 he1 hp hp_pos hC0 hC1' x y
  have hconeO_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
    intro C p hp hC0 hC1
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    exact oddPsiL_nonneg_on_rect_cone_witness S L hL hS Dα hDα αList pmTableW rpTableW
      sLoN sHiN eLoN eHiN Dr hDr wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast pPosW pNegW
      hpsi hconePos hconeNeg hs0 hs1 he0 he1
      (hpmT ds de hs0 hs1 he0 he1) (hrpT ds de hs0 hs1 he0 he1) hp hp_pos hC0 hC1'
  have hconeO_phys : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := fun C p hp hC0 hC1 =>
    hconeO_ext C p hp (by
      have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
          (sq_nonneg p)
      linarith) hC1
  refine Sol.toMixedCorrelator3DSolutionL.exclusion (mixedVecOfIntList L Dα αList) ?_ ?_ ?_ ?_
  · exact mixedPairL_identity_pos_of_checkIdRectI hL hS hDα αList hDr hid hs0 hs1 he0 he1
  · intro x y
    exact isoFastSubGrid_nonneg hL hS h2 hroots hDα αList hDr hDw hDp hp0 hbound hiso
      hs0 hs1 he0 he1 hm11 hm12 hm22 hquad hPos hNeg hconeE_ext hconeO_ext Sol x y
  · intro i x y
    exact evenContinuumFast_nonneg hL hS h2 hDα αList hm11 hm12 hm22 hquad hDw hDp hp0 hbound
      evenSpins hE hconeE_ext (Sol.blockE i) (Sol.gapE i) (Sol.hE_ode i) x y
  · intro k
    exact oddContinuumFast_nonneg hL hS h2 hDα αList hDr hs0 hs1 he0 he1 hPos hNeg hDp oddSpins hO
      hconeO_phys (Sol.blockO k) (Sol.gapO k) (Sol.hO_ode k)

/-- **Master Single-Correlator Vertical-Strip Exclusion Theorem (`P46-C2b-6`)**:
a single `⟨σσσσ⟩` channel-0 functional `α₀` (with channels `1..4 = []`, zero odd checks!)
certifying `m11W` on `[sLoN / Dr, sHiN / Dr]` with scalar boxes starting at `eCutN / De ≤ 3`
excludes `isingMixedODE L hL ds de` on the ENTIRE vertical strip
`[sLoN / Dr, sHiN / Dr] × [eCutN / De, ∞)`! -/
theorem not_isingMixedODE_on_strip_single.{u, v} (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (α0 : List ℤ)
    (eqTableW : List (List WPolyI)) (m11W : WPolyI)
    (sLoN sHiN eCutN : ℤ) (Dr De : ℕ) (hDr : 0 < Dr) (hDe : 0 < De)
    (heCut3 : eCutN ≤ 3 * (De : ℤ))
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hwEnd : (wEnd : ℝ) / (Dw : ℝ) = 1)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (scalarBoxes : List EvenHeadBox) (spinEvenSpins : List (List EvenHeadBox))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (hmat : checkEvenMatW S L sLoN sHiN 1 1 Dr
      (fun e => if e.1 = 0 then α0 else []) eqTableW m11W WPolyI.zero WPolyI.zero = true)
    (hcone : allNonnegConePartitionI L m11W p0N Dw Dp ws = true)
    (hid : checkIdRectI S L (fun e => if e.1 = 0 then α0 else []) sLoN sHiN 1 1 Dr = true)
    (hSc : checkEvenSpinBoxesFastTM2 S L sqrt2I m11W WPolyI.zero WPolyI.zero 0 p0N Dp
      eCutN De scalarBoxes = true)
    (hSp : decide (p0N ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hSpBoxes : (List.range spinEvenSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkEvenSpinBoxesFastTM2 S L sqrt2I m11W WPolyI.zero WPolyI.zero ℓ p0N Dp
        ((ℓ + 1 : ℕ) : ℤ) 1 (spinEvenSpins.getD idx [])) = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eCutN : ℝ) / (De : ℝ) ≤ de) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  let αList : Fin 5 → List ℤ := fun e => if e.1 = 0 then α0 else []
  let α₀ : Fin (nCompL L) → ℝ := fun j => ((α0.getD j.1 0 : ℤ) : ℝ) / (Dα : ℝ)
  have hα_eq : mixedVecOfIntList L Dα αList = embedSingleVecL α₀ := by
    ext e j
    fin_cases e <;> simp [mixedVecOfIntList, embedSingleVecL, αList, α₀]
  obtain ⟨f11, f12, f22, hm11, hm12, hm22, hquad1⟩ :=
    checkEvenMatW_encloses hL hS hDα αList eqTableW heqT m11W WPolyI.zero WPolyI.zero
      hDr hmat hs0 hs1 (by simp : ((1 : ℤ) : ℝ) / (Dr : ℝ) ≤ (1 : ℝ) / (Dr : ℝ))
      (by simp : (1 : ℝ) / (Dr : ℝ) ≤ ((1 : ℤ) : ℝ) / (Dr : ℝ))
  have hquad : ∀ C p x y : ℝ,
      (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        f11 C p * x ^ 2 + 2 * f12 C p * x * y + f22 C p * y ^ 2 := by
    intro C p x y
    have hq := hquad1 C p x y
    have hind : evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
        evenQuadL hL (mixedVecOfIntList L Dα αList) ds ((1 : ℝ) / (Dr : ℝ)) C p x y := by
      rw [hα_eq, evenQuadL_embedSingleVecL, evenQuadL_embedSingleVecL]
    rw [hind]; exact hq
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hconeE_ext : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    intro C p hp hC0 hC1 x y
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
    have hC1' : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2 := by rw [hwEnd]; linarith
    have hf11_nn := hm11.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hcone
      hp hp_pos hC0 hC1'
    have hf12_z : f12 C p = 0 := by
      rcases hm12 with ⟨_, a12, ha12, hev12⟩
      rw [hev12]; unfold evalWeightedPolyR
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have h0 := ha12 i.1 j.1 hij
        have hc0 : WPolyI.zero.coeff i.1 j.1 = SInterval.zero := by simp [WPolyI.coeff, WPolyI.zero]
        rw [hc0] at h0
        have ha0 : a12 i.1 j.1 = 0 := by
          unfold SInterval.Mem SInterval.zero at h0; simp at h0; linarith
        rw [ha0, zero_mul]
      · rfl
    have hf22_z : f22 C p = 0 := by
      rcases hm22 with ⟨_, a22, ha22, hev22⟩
      rw [hev22]; unfold evalWeightedPolyR
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have h0 := ha22 i.1 j.1 hij
        have hc0 : WPolyI.zero.coeff i.1 j.1 = SInterval.zero := by simp [WPolyI.coeff, WPolyI.zero]
        rw [hc0] at h0
        have ha0 : a22 i.1 j.1 = 0 := by
          unfold SInterval.Mem SInterval.zero at h0; simp at h0; linarith
        rw [ha0, zero_mul]
      · rfl
    have hmul : 0 ≤ (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
      rw [hquad C p x y, hf12_z, hf22_z]
      have : f11 C p * x ^ 2 + 2 * 0 * x * y + 0 * y ^ 2 = f11 C p * x ^ 2 := by ring
      rw [this]
      exact mul_nonneg hf11_nn (sq_nonneg x)
    exact nonneg_of_mul_nonneg_right hmul hDα_pos
  have heCut3R : (eCutN : ℝ) / (De : ℝ) ≤ 3 := by
    have hDeR : (0 : ℝ) < (De : ℝ) := by exact_mod_cast hDe
    rw [div_le_iff₀ hDeR]; exact_mod_cast heCut3
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hscalar : ∀ {Δ : ℝ}, (eCutN : ℝ) / (De : ℝ) ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ 0),
        EvenDiagODE Δ 0 (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) :=
    fun hΔ B hode x y =>
      evenSpinBoxesFast_nonneg hL hS h2 hDα αList hm11 hm12 hm22 hquad hDw hDp hp0 hbound
        hconeE_ext scalarBoxes eCutN De hDe hSc hΔ B hode x y
  have hspin : ∀ {Δ : ℝ} {ℓ : ℕ}, 2 ≤ ℓ → Even ℓ → (ℓ : ℝ) + 1 ≤ Δ →
      ∀ (B : MixedEvenBlockDataL L hL ds de Δ ℓ),
        EvenDiagODE Δ ℓ (fun k => B.F.levelSum (2 * k)) →
        ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
    intro Δ ℓ hℓ2 hev hΔ B hode x y
    obtain ⟨idx, hℓeq⟩ : ∃ idx, ℓ = 2 * (idx + 1) := ⟨ℓ / 2 - 1, by
      obtain ⟨m, rfl⟩ := hev; omega⟩
    simp only [List.all_eq_true, List.mem_range] at hSpBoxes
    simp only [decide_eq_true_eq] at hSp
    by_cases hidx : idx < spinEvenSpins.length
    · have hsp := hSpBoxes idx hidx
      rw [← hℓeq] at hsp
      have hΔ0 : (((ℓ + 1 : ℕ) : ℤ) : ℝ) / (1 : ℕ) ≤ Δ := by
        simp only [Nat.cast_one, div_one]; push_cast; exact hΔ
      exact evenSpinBoxesFast_nonneg hL hS h2 hDα αList hm11 hm12 hm22 hquad hDw hDp hp0 hbound
        hconeE_ext (spinEvenSpins.getD idx []) _ 1 (by decide) hsp hΔ0 B hode x y
    · have hcutR : (p0N : ℝ) ≤ ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hSp
      have hΔ_ge : ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) ≤ Δ := by
        have h1 : ((2 * (spinEvenSpins.length + 1) + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by
          exact_mod_cast (show 2 * (spinEvenSpins.length + 1) + 1 ≤ ℓ + 1 by omega)
        linarith
      have hp_ge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ := by rw [div_le_iff₀ hDpR]; nlinarith
      refine B.pair_nonneg_of_diagODE hode (mixedVecOfIntList L Dα αList) 0 x y (by simp) ?_
      intro k _
      have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hC0 : 0 ≤ casimir3d Δ ℓ := by unfold casimir3d; nlinarith
      have hC_lo : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ casimir3d Δ ℓ := by
        have hnp : 2 * ((wStart : ℝ) / (Dw : ℝ)) * (Δ + 2 * (k : ℝ)) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg _)
        linarith
      have hC_hi : casimir3d Δ ℓ ≤ 2 * (Δ + 2 * (k : ℝ)) ^ 2 := by unfold casimir3d; nlinarith
      exact hconeE_ext (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) (by linarith) hC_lo hC_hi x y
  rintro ⟨Sol⟩
  refine Sol.toMixedCorrelator3DSolutionL.exclusion (mixedVecOfIntList L Dα αList) ?_ ?_ ?_ ?_
  · have hpos := mixedPairL_identity_pos_of_checkIdRectI hL hS hDα αList hDr hid hs0 hs1
      (by simp : ((1 : ℤ) : ℝ) / (Dr : ℝ) ≤ (1 : ℝ) / (Dr : ℝ))
      (by simp : (1 : ℝ) / (Dr : ℝ) ≤ ((1 : ℤ) : ℝ) / (Dr : ℝ))
    have heq_id : mixedPairL (mixedVecOfIntList L Dα αList) (mixedIdentityVecL L hL ds de) =
        mixedPairL (mixedVecOfIntList L Dα αList)
          (mixedIdentityVecL L hL ds ((1 : ℝ) / (Dr : ℝ))) := by
      rw [hα_eq]
      unfold mixedPairL mixedIdentityVecL embedSingleVecL
      simp [Fin.sum_univ_five]
    rw [heq_id]; exact hpos
  · intro x y
    have hsig : mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec = 0 := by
      obtain ⟨_, heq⟩ := mixedPairL_tsum (mixedVecOfIntList L Dα αList)
        (fun k => Sol.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
        (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
        Sol.sigBlock.hsumm
      rw [show mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec = _ from heq, hα_eq]
      simp [mixedPairL_embedSingleVecL_oddTermVecL]
    rw [hsig, mul_zero, add_zero]
    exact hscalar he0 Sol.epsBlock Sol.heps_ode x y
  · intro i x y
    rcases (Sol.blockE i).hunit with ⟨hℓ0, _⟩ | ⟨hℓ2, hev, hΔ⟩
    · have hgap : 3 ≤ Sol.ΔE i := Sol.gapE i hℓ0
      have hres : ∀ (ℓ : ℕ) (h : ℓ = 0) (B : MixedEvenBlockDataL L hL ds de (Sol.ΔE i) ℓ),
          EvenDiagODE (Sol.ΔE i) ℓ (fun k => B.F.levelSum (2 * k)) →
          0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
        rintro _ rfl B hode
        exact hscalar (heCut3R.trans hgap) B hode x y
      exact hres (Sol.ℓE i) hℓ0 (Sol.blockE i) (Sol.hE_ode i)
    · exact hspin hℓ2 hev hΔ (Sol.blockE i) (Sol.hE_ode i) x y
  · intro k
    obtain ⟨_, heq⟩ := mixedPairL_tsum (mixedVecOfIntList L Dα αList)
      (fun n => (Sol.blockO k).F.rpCoeff n * radialPow (Sol.ΔO k + n) 0)
      (fun n => oddTermVecL L hL ds de (casimir3d (Sol.ΔO k) (Sol.ℓO k))
        ((-1) ^ (Sol.ℓO k + n)) (Sol.ΔO k + n))
      (Sol.blockO k).hsumm
    rw [show mixedPairL (mixedVecOfIntList L Dα αList) (Sol.blockO k).vec = _ from heq, hα_eq]
    simp [mixedPairL_embedSingleVecL_oddTermVecL]

end FastRectCert

end Bootstrap3D
end Criticality
end Ising
end StatMech

