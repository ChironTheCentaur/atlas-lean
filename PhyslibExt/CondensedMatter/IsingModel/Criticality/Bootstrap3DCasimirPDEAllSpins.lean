/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE

/-!
# `b_2` from the `d = 3` Casimir equation for every even spin

`Bootstrap3DCasimirPDE` derives `levelSum 2 = b_2(Δ, ℓ) · levelSum 0` for formal `(ρ, ρ̄)` Casimir
solutions of spins `0, 2, 4` and leaves the general statement as the named gap
`CasimirFormalB2Exact ℓ` for `ℓ ≥ 6`. This module proves it for **every even spin**, uniformly in
`ℓ` (no per-spin casework), and removes the named gap from the `Λ = 7` headline.

* `CasimirFormalBlock.eqn_one`, `eqn_three`: the level-`1` and level-`3` rows of `casEqn` are the
  two-term recursions `casCp · a₀(m+1) + casCm · a₀(m-1) = 0` and
  `casA(m) a₂(m+1) - casA(-m) a₂(m-1) = casB(m) a₀(m+3) - casB(-m) a₀(m-3)`.
* `casX`: an explicit level-`2` vector built from level `0`:
  `a₂(k) = (b_2 + casCorr k) · a₀(k)` for `|k| ≤ ℓ` and `a₂(±(ℓ+2)) = κ · a₀(±ℓ)`, with a rational
  `casCorr` and `κ = (Δ + ℓ) / (2(Δ + ℓ + 1))`. `CasimirFormalBlock.casX_eqn`: it solves every
  level-`3` equation (generic index `m`, symbolic `ℓ`; polynomial certificates `casX_interior_core`,
  `casAll_bdry_top`, `casAll_bdry_bot`).
* `CasimirFormalBlock.a_two_eq_casX`: uniqueness. The difference solves the homogeneous recursion,
  vanishes outside the window, and is propagated to zero from both ends; this needs
  `casA(m) ≠ 0` for odd `m < 0` (`casA_ne_zero`), which is exactly `¬ casimirB2Resonant Δ ℓ`
  together with `Δ ≥ ℓ + 1`.
* `CasimirFormalBlock.sum_casCorr`: `∑ casCorr(k) a₀(k) = -κ (a₀(ℓ) + a₀(-ℓ))`, a telescoping sum
  with the rational potential `casPsi` (a Gosper certificate).
* `CasimirFormalBlock.levelSum_two_eq_even`, `casimirFormalB2Exact_of_even`: the named gap holds for
  every even `ℓ`.
* `bootstrap3d_ising_lambda7_pde_gap_and_nu_bound_allSpins`: `Δ_ε < 73/50`, `ν < 50/77` for
  formal-series crossing solutions with no named gap; only `hc1_resonant` (at the level-`2`
  resonances) remains.

## Odd spins

`CasimirFormalB2Exact ℓ` is stated for every `ℓ`, but `casimirB2Resonant` only lists even `j` with
`j + 4 ≤ ℓ`. For odd `ℓ` the level-`0` sum vanishes and the even `j = ℓ - 3` (e.g. `ℓ = 7`,
`Δ = 19/2`) is also a level-`2` resonance with `Δ ≥ ℓ + 1` that the predicate does not exclude: an
exact rank test of the truncated system (levels `0` to `8`) finds a solution with
`levelSum 0 = 0 ≠ levelSum 2`. So a `∀ ℓ ≥ 6` hypothesis would very likely be unsatisfiable;
the hypothesis `hP` of `bootstrap3d_ising_lambda7_pde_gap_and_nu_bound` is therefore stated for even
`ℓ ≥ 6` only, the only spins it is used at (unitarity), and this module proves it
(`casimirFormalB2Exact_even_ge_six`). The odd-spin counterexample
is evidence from exact linear algebra outside Lean, not a Lean certificate.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

section CasimirAllSpins

/-- Level-`0` coefficient of `a 0 (m + 1)` in the level-`1` equation `casEqn Δ ℓ a 1 m`. -/
def casCp (ℓ : ℕ) (m : ℝ) : ℝ := -2 * (m - ℓ) * (m + ℓ + 1)

/-- Level-`0` coefficient of `a 0 (m - 1)` in the level-`1` equation. -/
def casCm (ℓ : ℕ) (m : ℝ) : ℝ := 2 * (m + ℓ) * (m - ℓ - 1)

/-- `-1/2` times the coefficient of `a 2 (m + 1)` in the level-`3` equation. -/
def casA (Δ : ℝ) (ℓ : ℕ) (m : ℝ) : ℝ := 4 * Δ - ℓ * (ℓ + 1) - 2 + m * (m + 1)

/-- `1/2` times the coefficient of `a 0 (m + 3)` in the level-`3` equation. -/
def casB (Δ : ℝ) (ℓ : ℕ) (m : ℝ) : ℝ := 2 * Δ - ℓ * (ℓ + 1) + m * (m + 3)

/-- Coefficients at negative levels vanish. -/
theorem CasimirFormalBlock.a_neg {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ) {n : ℤ}
    (hn : n < 0) (m : ℤ) : F.a n m = 0 :=
  F.a_eq_zero (by omega)

/-- The level-`1` equations: a two-term recursion on level `0`. -/
theorem CasimirFormalBlock.eqn_one {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (m : ℤ) :
    casCp ℓ m * F.a 0 (m + 1) + casCm ℓ m * F.a 0 (m - 1) = 0 := by
  have h := F.eqn 1 m
  simp only [casEqn, casTerm, F.a_neg (show (1 : ℤ) - 3 < 0 by norm_num),
    F.a_neg (show (1 : ℤ) - 5 < 0 by norm_num), F.a_neg (show (1 : ℤ) - 7 < 0 by norm_num),
    mul_zero, add_zero, sub_self] at h
  unfold casCp casCm
  unfold casimir3d at h
  push_cast at h
  linear_combination h

/-- The level-`3` equations: level `2` against level `0`. -/
theorem CasimirFormalBlock.eqn_three {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (m : ℤ) :
    casA Δ ℓ m * F.a 2 (m + 1) - casA Δ ℓ (-m) * F.a 2 (m - 1) =
      casB Δ ℓ m * F.a 0 (m + 3) - casB Δ ℓ (-m) * F.a 0 (m - 3) := by
  have h := F.eqn 3 m
  simp only [casEqn, casTerm, F.a_neg (show (3 : ℤ) - 5 < 0 by norm_num),
    F.a_neg (show (3 : ℤ) - 7 < 0 by norm_num), mul_zero, add_zero] at h
  norm_num at h
  unfold casA casB
  unfold casimir3d at h
  linear_combination (-1/2 : ℝ) * h


/-- Closed form of `casimir3d_b2` (see `casimir3d_b2_closed_form`). -/
def casB2c (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  1 + (Δ - ℓ - 1) * (Δ - 1) * (Δ + ℓ) / ((Δ + ℓ + 1) * (2 * Δ - 1) * (Δ - ℓ))

/-- The angular correction: on level `2`, the coefficient of index `k` is
`(b_2 + casCorr k)` times the level-`0` coefficient of the same index. -/
def casCorr (Δ : ℝ) (ℓ : ℕ) (k : ℝ) : ℝ :=
  2 * (Δ ^ 2 * (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1) + 2 * k ^ 2) -
      2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1) *
        k ^ 2) /
    ((Δ - ℓ) * (Δ + ℓ + 1) * (((ℓ : ℝ) + 2) ^ 2 - k ^ 2) * (((ℓ : ℝ) - 1) ^ 2 - k ^ 2))

/-- Interior certificate for `casX_eqn`: polynomial multipliers for the three level-`1` rows. -/
theorem casX_interior_core (D l m b r1 r2 y0 y1 y2 y3 : ℝ)
    (hb : b * ((D + l + 1) * (2 * D - 1) * (D - l)) =
      (D + l + 1) * (2 * D - 1) * (D - l) + (D - l - 1) * (D - 1) * (D + l))
    (hr1 : r1 * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - (m + 1) ^ 2) *
        ((l - 1) ^ 2 - (m + 1) ^ 2)) =
      2 * (D ^ 2 * ((l + 2) * (l - 1) + 2 * (m + 1) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) -
        l * (l + 1) * (m + 1) ^ 2))
    (hr2 : r2 * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - (m - 1) ^ 2) *
        ((l - 1) ^ 2 - (m - 1) ^ 2)) =
      2 * (D ^ 2 * ((l + 2) * (l - 1) + 2 * (m - 1) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) -
        l * (l + 1) * (m - 1) ^ 2))
    (h0 : (-2 * ((m - 2) - l) * ((m - 2) + l + 1)) * y1 + (2 * ((m - 2) + l) * ((m - 2) - l - 1)) *
        y0 = 0)
    (h1 : (-2 * (m - l) * (m + l + 1)) * y2 + (2 * (m + l) * (m - l - 1)) * y1 = 0)
    (h2 : (-2 * ((m + 2) - l) * ((m + 2) + l + 1)) * y3 + (2 * ((m + 2) + l) * ((m + 2) - l - 1)) *
        y2 = 0)
    (hM : -2 * (-D + l) * (2 * D - 1) * (l - m) * (l + m) * (D + l + 1) * (l - m - 2) *
        (l - m + 1) * (l - m + 3) * (l + m - 2) * (l + m + 1) * (l + m + 3) ≠ 0) :
    (4 * D - l * (l + 1) - 2 + m * (m + 1)) * ((b + r1) * y2) -
      (4 * D - l * (l + 1) - 2 + (-m) * (-m + 1)) * ((b + r2) * y1) =
      (2 * D - l * (l + 1) + m * (m + 3)) * y3 - (2 * D - l * (l + 1) + (-m) * (-m + 3)) * y0 := by
  have key : (-2 * (-D + l) * (2 * D - 1) * (l - m) * (l + m) * (D + l + 1) * (l - m - 2) *
      (l - m + 1) * (l - m + 3) * (l + m - 2) * (l + m + 1) * (l + m + 3)) *
        (((4 * D - l * (l + 1) - 2 + m * (m + 1)) * ((b + r1) * y2) -
      (4 * D - l * (l + 1) - 2 + (-m) * (-m + 1)) * ((b + r2) * y1)) -
      ((2 * D - l * (l + 1) + m * (m + 3)) * y3 - (2 * D - l * (l + 1) + (-m) * (-m + 3)) * y0)) =
        0 := by
    linear_combination (2 * (l - m) * (l + m) * (l - m - 2) * (l - m + 1) * (l - m + 3) *
        (l + m - 2) * (l + m + 1) * (l + m + 3) *
          (-4 * D * y1 + 4 * D * y2 + l ^ 2 * y1 - l ^ 2 * y2 + l * y1 - l * y2 - m ^ 2 * y1 +
            m ^ 2 * y2 + m * y1 + m * y2 + 2 * y1 - 2 * y2)) * hb +
              (-2 * y2 * (2 * D - 1) * (l - m) * (l - m + 3) * (l + m - 2) * (l + m + 1) *
                (-4 * D + l ^ 2 + l - m ^ 2 - m + 2)) * hr1 +
                  (2 * y1 * (2 * D - 1) * (l + m) * (l - m - 2) * (l - m + 1) * (l + m + 3) *
                    (-4 * D + l ^ 2 + l - m ^ 2 + m + 2)) * hr2 +
                      (-(-D + l) * (2 * D - 1) * (l - m) * (l + m) * (D + l + 1) * (l - m - 2) *
                        (l - m + 1) * (l + m + 1) * (l + m + 3) *
                          (-2 * D + l ^ 2 + l - m ^ 2 + 3 * m)) * h0 +
                            ((l - m - 2) * (l - m + 3) * (l + m - 2) * (l + m + 3) *
                              (8 * D ^ 4 * l ^ 2 + 8 * D ^ 4 * l - 8 * D ^ 4 * m ^ 2 - D ^ 3 *
                                l ^ 4 - 2 * D ^ 3 * l ^ 3 + 2 * D ^ 3 * l ^ 2 * m ^ 2 - 9 * D ^ 3 *
                                  l ^ 2 + 2 * D ^ 3 * l * m ^ 2 - 8 * D ^ 3 * l - D ^ 3 * m ^ 4 +
                                    5 * D ^ 3 * m ^ 2 - 6 * D ^ 2 * l ^ 4 - 12 * D ^ 2 * l ^ 3 +
                                      4 * D ^ 2 * l ^ 2 * m ^ 2 - 12 * D ^ 2 * l ^ 2 + 4 * D ^ 2 *
                                        l * m ^ 2 - 6 * D ^ 2 * l + 2 * D ^ 2 * m ^ 4 - 2 * D ^ 2 *
                                          m ^ 2 + D * l ^ 6 + 3 * D * l ^ 5 - 2 * D * l ^ 4 *
                                            m ^ 2 + 14 * D * l ^ 4 - 4 * D * l ^ 3 * m ^ 2 + 23 *
                                              D * l ^ 3 + D * l ^ 2 * m ^ 4 - 9 * D * l ^ 2 *
                                                m ^ 2 + 19 * D * l ^ 2 + D * l * m ^ 4 - 7 * D *
                                                  l * m ^ 2 + 8 * D * l - D * m ^ 4 + D * m ^ 2 -
                                                    l ^ 6 - 3 * l ^ 5 + 2 * l ^ 4 * m ^ 2 - 7 *
                                                      l ^ 4 + 4 * l ^ 3 * m ^ 2 - 9 * l ^ 3 -
                                                        l ^ 2 * m ^ 4 + 5 * l ^ 2 * m ^ 2 - 6 *
                                                          l ^ 2 - l * m ^ 4 + 3 * l * m ^ 2 - 2 *
                                                            l)) * h1 + (-(-D + l) * (2 * D - 1) *
                                                              (l - m) * (l + m) * (D + l + 1) *
                                                                (l - m + 1) * (l - m + 3) *
                                                                  (l + m - 2) * (l + m + 1) *
                                                                    (-2 * D + l ^ 2 + l - m ^ 2 -
                                                                      3 * m)) * h2
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith

/-- Certificate for `casX_eqn` at `m = ℓ + 1`. -/
theorem casAll_bdry_top (D l b r kap y0 y1 : ℝ)
    (hb : b * ((D + l + 1) * (2 * D - 1) * (D - l)) = (D + l + 1) * (2 * D - 1) * (D - l) +
        (D - l - 1) * (D - 1) * (D + l))
    (hk : kap * (2 * (D + l + 1)) = D + l)
    (hr : r * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - (l) ^ 2) * ((l - 1) ^ 2 - (l) ^ 2)) = 2 *
        (D ^ 2 * ((l + 2) * (l - 1) + 2 * (l) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) - l *
          (l + 1) * (l) ^ 2))
    (he : (-2 * ((l - 1) - l) * ((l - 1) + l + 1)) * y1 + (2 * ((l - 1) + l) * ((l - 1) - l - 1)) *
        y0 = 0)
    (hM : -4 * (-D + l) * (2 * D - 1) * (l + 1) * (2 * l - 1) * (D + l + 1) ≠ 0) :
    (4 * D - l * (l + 1) - 2 + (l + 1) * ((l + 1) + 1)) * (kap * y1) -
      (4 * D - l * (l + 1) - 2 + (-(l + 1)) * ((-(l + 1)) + 1)) * ((b + r) * y1) =
        (2 * D - l * (l + 1) + (l + 1) * ((l + 1) + 3)) * 0 -
          (2 * D - l * (l + 1) + (-(l + 1)) * ((-(l + 1)) + 3)) * y0 := by
  have key : (-4 * (-D + l) * (2 * D - 1) * (l + 1) * (2 * l - 1) * (D + l + 1)) *
      (((4 * D - l * (l + 1) - 2 + (l + 1) * ((l + 1) + 1)) * (kap * y1) -
        (4 * D - l * (l + 1) - 2 + (-(l + 1)) * ((-(l + 1)) + 1)) * ((b + r) * y1)) -
          ((2 * D - l * (l + 1) + (l + 1) * ((l + 1) + 3)) * 0 -
            (2 * D - l * (l + 1) + (-(l + 1)) * ((-(l + 1)) + 3)) * y0)) = 0 := by
    linear_combination (-8 * y1 * (2 * D - 1) * (l + 1) * (2 * l - 1)) * hb +
        (-4 * y1 * (-D + l) * (2 * D - 1) * (2 * D + l) * (l + 1) * (2 * l - 1)) * hk +
          (2 * y1 * (2 * D - 1) ^ 2) * hr +
            (-2 * (-D + l) * (2 * D - 1) * (l + 1) * (-D + l + 1) * (D + l + 1)) * he
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith

/-- Certificate for `casX_eqn` at `m = -(ℓ + 1)`. -/
theorem casAll_bdry_bot (D l b r kap y1 y2 : ℝ)
    (hb : b * ((D + l + 1) * (2 * D - 1) * (D - l)) = (D + l + 1) * (2 * D - 1) * (D - l) +
        (D - l - 1) * (D - 1) * (D + l))
    (hk : kap * (2 * (D + l + 1)) = D + l)
    (hr : r * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - ((-l)) ^ 2) * ((l - 1) ^ 2 - ((-l)) ^ 2)) =
        2 * (D ^ 2 * ((l + 2) * (l - 1) + 2 * ((-l)) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) -
          l * (l + 1) * ((-l)) ^ 2))
    (he : (-2 * ((-l + 1) - l) * ((-l + 1) + l + 1)) * y2 +
        (2 * ((-l + 1) + l) * ((-l + 1) - l - 1)) * y1 = 0)
    (hM : -4 * (-D + l) * (2 * D - 1) * (l + 1) * (2 * l - 1) * (D + l + 1) ≠ 0) :
    (4 * D - l * (l + 1) - 2 + (-(l + 1)) * ((-(l + 1)) + 1)) * ((b + r) * y1) -
      (4 * D - l * (l + 1) - 2 + (l + 1) * ((l + 1) + 1)) * (kap * y1) =
        (2 * D - l * (l + 1) + (-(l + 1)) * ((-(l + 1)) + 3)) * y2 -
          (2 * D - l * (l + 1) + (l + 1) * ((l + 1) + 3)) * 0 := by
  have key : (-4 * (-D + l) * (2 * D - 1) * (l + 1) * (2 * l - 1) * (D + l + 1)) *
      (((4 * D - l * (l + 1) - 2 + (-(l + 1)) * ((-(l + 1)) + 1)) * ((b + r) * y1) -
        (4 * D - l * (l + 1) - 2 + (l + 1) * ((l + 1) + 1)) * (kap * y1)) -
          ((2 * D - l * (l + 1) + (-(l + 1)) * ((-(l + 1)) + 3)) * y2 -
            (2 * D - l * (l + 1) + (l + 1) * ((l + 1) + 3)) * 0)) = 0 := by
    linear_combination (8 * y1 * (2 * D - 1) * (l + 1) * (2 * l - 1)) * hb +
        (4 * y1 * (-D + l) * (2 * D - 1) * (2 * D + l) * (l + 1) * (2 * l - 1)) * hk +
          (-2 * y1 * (2 * D - 1) ^ 2) * hr +
            (-2 * (-D + l) * (2 * D - 1) * (l + 1) * (-D + l + 1) * (D + l + 1)) * he
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith

/-- Interior telescoping step for `sum_casCorr`. -/
theorem casAll_tel_step (D l k r p1 p2 y1 y2 : ℝ)
    (hp1 : p1 * ((D - l) * (D + l + 1) * ((k + 1) + l) * ((k + 1) - l - 1)) = -(k + 1) *
        (D ^ 2 - 2 * l * (l + 1) + (k + 1) ^ 2 - 1))
    (hp2 : p2 * ((D - l) * (D + l + 1) * ((k - 1) + l) * ((k - 1) - l - 1)) = -(k - 1) *
        (D ^ 2 - 2 * l * (l + 1) + (k - 1) ^ 2 - 1))
    (hr : r * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - (k) ^ 2) * ((l - 1) ^ 2 - (k) ^ 2)) = 2 *
        (D ^ 2 * ((l + 2) * (l - 1) + 2 * (k) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) - l *
          (l + 1) * (k) ^ 2))
    (he : (-2 * ((k + 1) - l) * ((k + 1) + l + 1)) * y2 + (2 * ((k + 1) + l) * ((k + 1) - l - 1)) *
        y1 = 0)
    (hM : -2 * (-D + l) * (k - l) * (D + l + 1) * (k - l - 2) * (k - l + 1) * (k + l - 1) *
        (k + l + 1) * (k + l + 2) ≠ 0) :
    p1 * y2 - p2 * y1 = r * y1 := by
  have key : (-2 * (-D + l) * (k - l) * (D + l + 1) * (k - l - 2) * (k - l + 1) * (k + l - 1) *
      (k + l + 1) * (k + l + 2)) * ((p1 * y2 - p2 * y1) - (r * y1)) = 0 := by
    linear_combination (2 * y2 * (k - l - 2) * (k - l + 1) * (k + l - 1) * (k + l + 2)) * hp1 +
        (-2 * y1 * (k - l) * (k - l + 1) * (k + l + 1) * (k + l + 2)) * hp2 +
          (-2 * y1 * (k - l) * (k + l + 1)) * hr +
            ((k + 1) * (k - l - 2) * (k + l - 1) * (D ^ 2 + k ^ 2 + 2 * k - 2 * l ^ 2 - 2 * l)) * he
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith

/-- Last telescoping step for `sum_casCorr`. -/
theorem casAll_tel_last (D l kap p2 r : ℝ)
    (hk : kap * (2 * (D + l + 1)) = D + l)
    (hp2 : p2 * ((D - l) * (D + l + 1) * ((l - 1) + l) * ((l - 1) - l - 1)) = -(l - 1) *
        (D ^ 2 - 2 * l * (l + 1) + (l - 1) ^ 2 - 1))
    (hr : r * ((D - l) * (D + l + 1) * ((l + 2) ^ 2 - (l) ^ 2) * ((l - 1) ^ 2 - (l) ^ 2)) = 2 *
        (D ^ 2 * ((l + 2) * (l - 1) + 2 * (l) ^ 2) - 2 * l * (l + 1) * (l + 2) * (l - 1) - l *
          (l + 1) * (l) ^ 2))
    (hM : 4 * (-D + l) * (l + 1) * (2 * l - 1) * (D + l + 1) ≠ 0) :
    -kap - p2 = r := by
  have key : (4 * (-D + l) * (l + 1) * (2 * l - 1) * (D + l + 1)) * ((-kap - p2) - (r)) = 0 := by
    linear_combination (-2 * (-D + l) * (l + 1) * (2 * l - 1)) * hk + (-2 * l - 2) * hp2 + (-1) * hr
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith

/-- First telescoping value for `sum_casCorr`. -/
theorem casAll_tel_first (D l kap p1 : ℝ)
    (hk : kap * (2 * (D + l + 1)) = D + l)
    (hp1 : p1 * ((D - l) * (D + l + 1) * ((-l - 1) + l) * ((-l - 1) - l - 1)) = -(-l - 1) *
        (D ^ 2 - 2 * l * (l + 1) + (-l - 1) ^ 2 - 1))
    (hM : -2 * (-D + l) * (l + 1) * (D + l + 1) ≠ 0) :
    p1 = kap := by
  have key : (-2 * (-D + l) * (l + 1) * (D + l + 1)) * ((p1) - (kap)) = 0 := by
    linear_combination ((-D + l) * (l + 1)) * hk + (1) * hp1
  have h := (mul_eq_zero.mp key).resolve_left hM
  linarith


/-- `κ = (Δ + ℓ) / (2 (Δ + ℓ + 1))`: the level-`2` edge coefficients are `κ` times the
level-`0` edge coefficients. -/
def casKappa (Δ : ℝ) (ℓ : ℕ) : ℝ := (Δ + ℓ) / (2 * (Δ + ℓ + 1))

/-- The telescoping potential of the level-`2` sum. -/
def casPsi (Δ : ℝ) (ℓ : ℕ) (m : ℝ) : ℝ :=
  -m * (Δ ^ 2 - 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) + m ^ 2 - 1) /
    ((Δ - ℓ) * (Δ + ℓ + 1) * (m + ℓ) * (m - ℓ - 1))

/-- The explicit level-`2` solution, as a function of the level-`0` coefficients `a0`. -/
def casX (Δ : ℝ) (ℓ : ℕ) (a0 : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k = (ℓ : ℤ) + 2 then casKappa Δ ℓ * a0 ℓ
  else if k = -((ℓ : ℤ) + 2) then casKappa Δ ℓ * a0 (-(ℓ : ℤ))
  else (casB2c Δ ℓ + casCorr Δ ℓ k) * a0 k


/-- `casX` at `k = ℓ + 2`. -/
theorem casX_top (Δ : ℝ) (ℓ : ℕ) (a0 : ℤ → ℝ) :
    casX Δ ℓ a0 ((ℓ : ℤ) + 2) = casKappa Δ ℓ * a0 ℓ := by
  simp [casX]

/-- `casX` at `k = -(ℓ + 2)`. -/
theorem casX_bot (Δ : ℝ) (ℓ : ℕ) (a0 : ℤ → ℝ) :
    casX Δ ℓ a0 (-((ℓ : ℤ) + 2)) = casKappa Δ ℓ * a0 (-(ℓ : ℤ)) := by
  unfold casX
  split_ifs with ha hb
  · omega
  · rfl
  · exact absurd rfl hb

/-- `casX` away from `k = ±(ℓ + 2)`. -/
theorem casX_mid (Δ : ℝ) (ℓ : ℕ) (a0 : ℤ → ℝ) {k : ℤ} (h1 : k ≠ (ℓ : ℤ) + 2)
    (h2 : k ≠ -((ℓ : ℤ) + 2)) :
    casX Δ ℓ a0 k = (casB2c Δ ℓ + casCorr Δ ℓ k) * a0 k := by
  rw [casX, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

section Glue

variable {Δ : ℝ} {ℓ : ℕ}

/-- `casB2c` times its denominator. -/
theorem casB2c_mul (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    casB2c Δ ℓ * ((Δ + ℓ + 1) * (2 * Δ - 1) * (Δ - ℓ)) =
      (Δ + ℓ + 1) * (2 * Δ - 1) * (Δ - ℓ) + (Δ - ℓ - 1) * (Δ - 1) * (Δ + ℓ) := by
  have h1 : Δ + ℓ + 1 ≠ 0 := by have := ℓ.cast_nonneg (α := ℝ); intro h; linarith
  have h2 : 2 * Δ - 1 ≠ 0 := by have := ℓ.cast_nonneg (α := ℝ); intro h; linarith
  have h3 : Δ - ℓ ≠ 0 := by intro h; linarith
  unfold casB2c
  exact one_add_div_mul_eq (mul_ne_zero (mul_ne_zero h1 h2) h3) rfl

/-- `casKappa` times its denominator. -/
theorem casKappa_mul (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    casKappa Δ ℓ * (2 * (Δ + ℓ + 1)) = Δ + ℓ := by
  have h1 : 2 * (Δ + ℓ + 1) ≠ 0 := by have := ℓ.cast_nonneg (α := ℝ); intro h; linarith
  unfold casKappa
  exact div_mul_cancel₀ _ h1

/-- `casCorr` times its denominator. -/
theorem casCorr_mul (k : ℝ)
    (hk : (Δ - ℓ) * (Δ + ℓ + 1) * (((ℓ : ℝ) + 2) ^ 2 - k ^ 2) *
      (((ℓ : ℝ) - 1) ^ 2 - k ^ 2) ≠ 0) :
    casCorr Δ ℓ k * ((Δ - ℓ) * (Δ + ℓ + 1) * (((ℓ : ℝ) + 2) ^ 2 - k ^ 2) *
      (((ℓ : ℝ) - 1) ^ 2 - k ^ 2)) =
      2 * (Δ ^ 2 * (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1) + 2 * k ^ 2) -
        2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1) -
        (ℓ : ℝ) * ((ℓ : ℝ) + 1) * k ^ 2) := by
  unfold casCorr
  exact div_mul_cancel₀ _ hk

/-- `casPsi` times its denominator. -/
theorem casPsi_mul (m : ℝ) (hm : (Δ - ℓ) * (Δ + ℓ + 1) * (m + ℓ) * (m - ℓ - 1) ≠ 0) :
    casPsi Δ ℓ m * ((Δ - ℓ) * (Δ + ℓ + 1) * (m + ℓ) * (m - ℓ - 1)) =
      -m * (Δ ^ 2 - 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) + m ^ 2 - 1) := by
  unfold casPsi
  exact div_mul_cancel₀ _ hm

/-- An integer that `omega` shows nonzero is nonzero in `ℝ`. -/
theorem casAll_cast_ne {z : ℤ} (hz : z ≠ 0) : (z : ℝ) ≠ 0 := by exact_mod_cast hz

end Glue

/-- The explicit level-`2` vector solves the level-`3` equations (even `ℓ`, odd `m`, inside the
window). -/
theorem CasimirFormalBlock.casX_eqn {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ)
    (hΔ : (ℓ : ℝ) + 1 ≤ Δ) {m : ℤ} (hm : m % 2 = 1) (hlo : -((ℓ : ℤ) + 3) ≤ m)
    (hhi : m ≤ (ℓ : ℤ) + 3) :
    casA Δ ℓ m * casX Δ ℓ (F.a 0) (m + 1) - casA Δ ℓ (-m) * casX Δ ℓ (F.a 0) (m - 1) =
      casB Δ ℓ m * F.a 0 (m + 3) - casB Δ ℓ (-m) * F.a 0 (m - 3) := by
  obtain ⟨p, hp⟩ := hℓ
  have hl0 := ℓ.cast_nonneg (α := ℝ)
  have hD1 : Δ - ℓ ≠ 0 := by intro h; linarith
  have hD2 : Δ + ℓ + 1 ≠ 0 := by intro h; linarith
  have hD3 : 2 * Δ - 1 ≠ 0 := by intro h; linarith
  have hb := casB2c_mul hΔ
  have hk := casKappa_mul hΔ
  rcases (by omega : m = ℓ + 3 ∨ m = ℓ + 1 ∨ m = -((ℓ : ℤ) + 1) ∨
      m = -((ℓ : ℤ) + 3) ∨
      (-((ℓ : ℤ) - 1) ≤ m ∧ m ≤ (ℓ : ℤ) - 1)) with h | h | h | h | ⟨h1, h2⟩
  · -- m = ℓ + 3
    subst h
    rw [casX_mid _ _ _ (by omega) (by omega), show (ℓ : ℤ) + 3 - 1 = ℓ + 2 by ring, casX_top,
      F.a_eq_zero (n := 0) (m := (ℓ : ℤ) + 3 + 1) (by omega),
      F.a_eq_zero (n := 0) (m := (ℓ : ℤ) + 3 + 3) (by omega),
      show (ℓ : ℤ) + 3 - 3 = ℓ by ring]
    unfold casA casB
    push_cast
    linear_combination (-(2 : ℝ)) * F.a 0 ℓ * hk
  · -- m = ℓ + 1
    subst h
    rw [show (ℓ : ℤ) + 1 + 1 = ℓ + 2 by ring, casX_top, casX_mid _ _ _ (by omega) (by omega),
      F.a_eq_zero (n := 0) (m := (ℓ : ℤ) + 1 + 3) (by omega),
      show (ℓ : ℤ) + 1 - 1 = ℓ by ring, show (ℓ : ℤ) + 1 - 3 = ℓ - 2 by ring]
    have he := F.eqn_one ((ℓ : ℤ) - 1)
    rw [show (ℓ : ℤ) - 1 + 1 = ℓ by ring, show (ℓ : ℤ) - 1 - 1 = ℓ - 2 by ring] at he
    have hr := casCorr_mul (Δ := Δ) (ℓ := ℓ) (ℓ : ℝ) (by
      have h1 : ((ℓ : ℝ) + 2) ^ 2 - (ℓ : ℝ) ^ 2 ≠ 0 := by nlinarith
      have h2 : ((ℓ : ℝ) - 1) ^ 2 - (ℓ : ℝ) ^ 2 ≠ 0 := by
        have : (2 * (ℓ : ℤ) - 1) ≠ 0 := by omega
        have := casAll_cast_ne this; push_cast at this
        intro h; apply this; linear_combination -h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) h1) h2)
    have hM : -4 * (-Δ + ℓ) * (2 * Δ - 1) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) *
        (Δ + ℓ + 1) ≠ 0 := by
      have h4 : (2 * (ℓ : ℤ) - 1) ≠ 0 := by omega
      have h4' := casAll_cast_ne h4; push_cast at h4'
      have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
      have h6 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h5)
        hD3) h6) h4') hD2
    have := casAll_bdry_top Δ ℓ (casB2c Δ ℓ) (casCorr Δ ℓ ℓ) (casKappa Δ ℓ)
      (F.a 0 (ℓ - 2)) (F.a 0 ℓ) hb hk hr
        (by unfold casCp casCm at he; push_cast at he; linear_combination he) hM
    unfold casA casB
    push_cast
    linear_combination this
  · -- m = -(ℓ + 1)
    subst h
    rw [casX_mid _ _ _ (by omega) (by omega), show -((ℓ : ℤ) + 1) - 1 = -(ℓ + 2) by ring,
      casX_bot, F.a_eq_zero (n := 0) (m := -((ℓ : ℤ) + 1) - 3) (by omega),
      show -((ℓ : ℤ) + 1) + 1 = -ℓ by ring, show -((ℓ : ℤ) + 1) + 3 = -ℓ + 2 by ring]
    have he := F.eqn_one (-(ℓ : ℤ) + 1)
    rw [show -(ℓ : ℤ) + 1 + 1 = -ℓ + 2 by ring, show -(ℓ : ℤ) + 1 - 1 = -ℓ by ring] at he
    have hr := casCorr_mul (Δ := Δ) (ℓ := ℓ) (-(ℓ : ℝ)) (by
      have h1 : ((ℓ : ℝ) + 2) ^ 2 - (-(ℓ : ℝ)) ^ 2 ≠ 0 := by nlinarith
      have h2 : ((ℓ : ℝ) - 1) ^ 2 - (-(ℓ : ℝ)) ^ 2 ≠ 0 := by
        have : (2 * (ℓ : ℤ) - 1) ≠ 0 := by omega
        have := casAll_cast_ne this; push_cast at this
        intro h; apply this; linear_combination -h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) h1) h2)
    have hM : -4 * (-Δ + ℓ) * (2 * Δ - 1) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) *
        (Δ + ℓ + 1) ≠ 0 := by
      have h4 : (2 * (ℓ : ℤ) - 1) ≠ 0 := by omega
      have h4' := casAll_cast_ne h4; push_cast at h4'
      have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
      have h6 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h5)
        hD3) h6) h4') hD2
    have := casAll_bdry_bot Δ ℓ (casB2c Δ ℓ) (casCorr Δ ℓ (-(ℓ : ℝ))) (casKappa Δ ℓ)
      (F.a 0 (-ℓ)) (F.a 0 (-ℓ + 2)) hb hk hr
      (by unfold casCp casCm at he; push_cast at he; linear_combination he) hM
    unfold casA casB
    push_cast
    linear_combination this
  · -- m = -(ℓ + 3)
    subst h
    rw [show -((ℓ : ℤ) + 3) + 1 = -(ℓ + 2) by ring, casX_bot,
      casX_mid _ _ _ (by omega) (by omega),
      F.a_eq_zero (n := 0) (m := -((ℓ : ℤ) + 3) - 1) (by omega),
      F.a_eq_zero (n := 0) (m := -((ℓ : ℤ) + 3) - 3) (by omega),
      show -((ℓ : ℤ) + 3) + 3 = -ℓ by ring]
    unfold casA casB
    push_cast
    linear_combination (2 : ℝ) * F.a 0 (-ℓ) * hk
  · -- interior
    rw [casX_mid _ _ _ (by omega) (by omega), casX_mid _ _ _ (by omega) (by omega)]
    have he0 := F.eqn_one (m - 2)
    have he1 := F.eqn_one m
    have he2 := F.eqn_one (m + 2)
    rw [show m - 2 + 1 = m - 1 by ring, show m - 2 - 1 = m - 3 by ring] at he0
    rw [show m + 2 + 1 = m + 3 by ring, show m + 2 - 1 = m + 1 by ring] at he2
    unfold casCp casCm at he0 he1 he2
    push_cast at he0 he1 he2
    have hz : ∀ z : ℤ, z ≠ 0 → (z : ℝ) ≠ 0 := fun z hz => casAll_cast_ne hz
    have q1 := hz ((ℓ : ℤ) + 2 - (m + 1)) (by omega)
    have q2 := hz ((ℓ : ℤ) + 2 + (m + 1)) (by omega)
    have q3 := hz ((ℓ : ℤ) - 1 - (m + 1)) (by omega)
    have q4 := hz ((ℓ : ℤ) - 1 + (m + 1)) (by omega)
    have q5 := hz ((ℓ : ℤ) + 2 - (m - 1)) (by omega)
    have q6 := hz ((ℓ : ℤ) + 2 + (m - 1)) (by omega)
    have q7 := hz ((ℓ : ℤ) - 1 - (m - 1)) (by omega)
    have q8 := hz ((ℓ : ℤ) - 1 + (m - 1)) (by omega)
    push_cast at q1 q2 q3 q4 q5 q6 q7 q8
    have hr1 := casCorr_mul (Δ := Δ) (ℓ := ℓ) ((m : ℝ) + 1) (by
      have e1 : ((ℓ : ℝ) + 2) ^ 2 - ((m : ℝ) + 1) ^ 2 =
          ((ℓ : ℝ) + 2 - ((m : ℝ) + 1)) * ((ℓ : ℝ) + 2 + ((m : ℝ) + 1)) := by ring
      have e2 : ((ℓ : ℝ) - 1) ^ 2 - ((m : ℝ) + 1) ^ 2 =
          ((ℓ : ℝ) - 1 - ((m : ℝ) + 1)) * ((ℓ : ℝ) - 1 + ((m : ℝ) + 1)) := by ring
      rw [e1, e2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) (mul_ne_zero q1 q2))
        (mul_ne_zero q3 q4))
    have hr2 := casCorr_mul (Δ := Δ) (ℓ := ℓ) ((m : ℝ) - 1) (by
      have e1 : ((ℓ : ℝ) + 2) ^ 2 - ((m : ℝ) - 1) ^ 2 =
          ((ℓ : ℝ) + 2 - ((m : ℝ) - 1)) * ((ℓ : ℝ) + 2 + ((m : ℝ) - 1)) := by ring
      have e2 : ((ℓ : ℝ) - 1) ^ 2 - ((m : ℝ) - 1) ^ 2 =
          ((ℓ : ℝ) - 1 - ((m : ℝ) - 1)) * ((ℓ : ℝ) - 1 + ((m : ℝ) - 1)) := by ring
      rw [e1, e2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) (mul_ne_zero q5 q6))
        (mul_ne_zero q7 q8))
    have hM : -2 * (-Δ + ℓ) * (2 * Δ - 1) * ((ℓ : ℝ) - m) * ((ℓ : ℝ) + m) * (Δ + ℓ + 1) *
        ((ℓ : ℝ) - m - 2) * ((ℓ : ℝ) - m + 1) * ((ℓ : ℝ) - m + 3) * ((ℓ : ℝ) + m - 2) *
        ((ℓ : ℝ) + m + 1) * ((ℓ : ℝ) + m + 3) ≠ 0 := by
      have m1 := hz ((ℓ : ℤ) - m) (by omega)
      have m2 := hz ((ℓ : ℤ) + m) (by omega)
      have m3 := hz ((ℓ : ℤ) - m - 2) (by omega)
      have m4 := hz ((ℓ : ℤ) - m + 1) (by omega)
      have m5 := hz ((ℓ : ℤ) - m + 3) (by omega)
      have m6 := hz ((ℓ : ℤ) + m - 2) (by omega)
      have m7 := hz ((ℓ : ℤ) + m + 1) (by omega)
      have m8 := hz ((ℓ : ℤ) + m + 3) (by omega)
      push_cast at m1 m2 m3 m4 m5 m6 m7 m8
      have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) h5) hD3) m1) m2) hD2) m3) m4) m5) m6) m7) m8
    have := casX_interior_core Δ ℓ m (casB2c Δ ℓ) (casCorr Δ ℓ (m + 1))
      (casCorr Δ ℓ (m - 1)) (F.a 0 (m - 3)) (F.a 0 (m - 1)) (F.a 0 (m + 1)) (F.a 0 (m + 3))
      hb hr1 hr2 (by linear_combination he0) (by linear_combination he1)
      (by linear_combination he2) hM
    unfold casA casB
    push_cast
    linear_combination this


/-- Off the level-`2` resonances, `casA` does not vanish at odd `m ∈ [-(ℓ + 3), -1]`. -/
theorem casA_ne_zero {Δ : ℝ} {ℓ : ℕ} (hℓ : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (hres : ¬ casimirB2Resonant Δ ℓ) {m : ℤ} (hm : m % 2 = 1) (hlo : -((ℓ : ℤ) + 3) ≤ m)
    (hhi : m ≤ -1) : casA Δ ℓ m ≠ 0 := by
  obtain ⟨p, hp⟩ := hℓ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m = -(2 * (t : ℤ) + 1) := ⟨(-m - 1).toNat / 2, by omega⟩
  subst ht
  intro h0
  unfold casA at h0
  push_cast at h0
  by_cases hj : 2 * t + 4 ≤ ℓ
  · apply hres
    refine ⟨2 * t, hj, ⟨t, by ring⟩, ?_⟩
    push_cast
    linear_combination h0
  · have h2 : (ℓ : ℝ) ≤ 2 * (t : ℝ) + 2 := by
      have : ℓ ≤ 2 * t + 2 := by omega
      exact_mod_cast this
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    rcases Nat.eq_zero_or_pos ℓ with hl | hl
    · subst hl
      push_cast at h0 hΔ
      nlinarith
    · have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * t - ℓ + 2)
        (by linarith : (0 : ℝ) ≤ 2 * t + ℓ - 1)]

/-- Uniqueness: off the resonances the level-`2` coefficients of an even-spin formal block are the
explicit vector `casX`. -/
theorem CasimirFormalBlock.a_two_eq_casX {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (hres : ¬ casimirB2Resonant Δ ℓ) (k : ℤ) :
    F.a 2 k = casX Δ ℓ (F.a 0) k := by
  set d : ℤ → ℝ := fun k => F.a 2 k - casX Δ ℓ (F.a 0) k with hd
  have hrec : ∀ m : ℤ, m % 2 = 1 → -((ℓ : ℤ) + 3) ≤ m → m ≤ (ℓ : ℤ) + 3 →
      casA Δ ℓ m * d (m + 1) = casA Δ ℓ (-m) * d (m - 1) := by
    intro m hm hlo hhi
    have h1 := F.eqn_three m
    have h2 := F.casX_eqn hℓ hΔ hm hlo hhi
    simp only [hd]
    linear_combination h1 - h2
  obtain ⟨p, hp⟩ := hℓ
  have hout : ∀ k : ℤ, ((ℓ : ℤ) + 2 < k ∨ k < -((ℓ : ℤ) + 2)) → d k = 0 := by
    intro k hk
    simp only [hd]
    rw [F.a_eq_zero (by omega), casX_mid _ _ _ (by omega) (by omega),
      F.a_eq_zero (n := 0) (m := k) (by omega)]
    ring
  have hodd : ∀ k : ℤ, k % 2 = 1 → d k = 0 := by
    intro k hk
    simp only [hd]
    rw [F.a_eq_zero (by omega), casX_mid _ _ _ (by omega) (by omega),
      F.a_eq_zero (n := 0) (m := k) (by omega)]
    ring
  have hbot : ∀ q : ℕ, q ≤ p + 2 → d (-((ℓ : ℤ) + 4) + 2 * q) = 0 := by
    intro q
    induction q with
    | zero => intro _; exact hout _ (Or.inr (by omega))
    | succ q ih =>
      intro hq
      have hA := casA_ne_zero ⟨p, hp⟩ hΔ hres (m := -((ℓ : ℤ) + 3) + 2 * q) (by omega)
        (by omega) (by omega)
      have h := hrec (-((ℓ : ℤ) + 3) + 2 * q) (by omega) (by omega) (by omega)
      rw [show -((ℓ : ℤ) + 3) + 2 * q - 1 = -((ℓ : ℤ) + 4) + 2 * q by ring, ih (by omega),
        mul_zero] at h
      have := (mul_eq_zero.mp h).resolve_left hA
      rw [show -((ℓ : ℤ) + 4) + 2 * ((q + 1 : ℕ) : ℤ) = -((ℓ : ℤ) + 3) + 2 * q + 1 by
        push_cast; ring]
      exact this
  have htop : ∀ q : ℕ, q ≤ p + 2 → d ((ℓ : ℤ) + 4 - 2 * q) = 0 := by
    intro q
    induction q with
    | zero => intro _; exact hout _ (Or.inl (by omega))
    | succ q ih =>
      intro hq
      have hA := casA_ne_zero ⟨p, hp⟩ hΔ hres (m := -((ℓ : ℤ) + 3 - 2 * q)) (by omega)
        (by omega) (by omega)
      have h := hrec ((ℓ : ℤ) + 3 - 2 * q) (by omega) (by omega) (by omega)
      rw [show (ℓ : ℤ) + 3 - 2 * q + 1 = (ℓ : ℤ) + 4 - 2 * q by ring, ih (by omega),
        mul_zero] at h
      push_cast at hA h
      have := (mul_eq_zero.mp h.symm).resolve_left hA
      rw [show (ℓ : ℤ) + 4 - 2 * ((q + 1 : ℕ) : ℤ) = (ℓ : ℤ) + 3 - 2 * q - 1 by
        push_cast; ring]
      exact this
  have hdk : d k = 0 := by
    rcases (by omega : k % 2 = 1 ∨ ((ℓ : ℤ) + 2 < k ∨ k < -((ℓ : ℤ) + 2)) ∨
        (k % 2 = 0 ∧ -((ℓ : ℤ) + 2) ≤ k ∧ k ≤ 0) ∨ (k % 2 = 0 ∧ 0 ≤ k ∧ k ≤ (ℓ : ℤ) + 2))
      with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hodd k h
    · exact hout k h
    · have := hbot ((k + (ℓ : ℤ) + 4) / 2).toNat (by omega)
      rwa [show -((ℓ : ℤ) + 4) + 2 * (((k + (ℓ : ℤ) + 4) / 2).toNat : ℤ) = k by omega] at this
    · have := htop (((ℓ : ℤ) + 4 - k) / 2).toNat (by omega)
      rwa [show (ℓ : ℤ) + 4 - 2 * ((((ℓ : ℤ) + 4 - k) / 2).toNat : ℤ) = k by omega] at this
  have : F.a 2 k - casX Δ ℓ (F.a 0) k = 0 := hdk
  linarith

/-- The telescoping identity: `∑ casCorr(k) a_0(k) = -κ (a_0(ℓ) + a_0(-ℓ))` over the level-`0`
window. -/
theorem CasimirFormalBlock.sum_casCorr {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    ∑ i ∈ Finset.range (ℓ + 1), casCorr Δ ℓ ((2 * (i : ℤ) - ℓ : ℤ) : ℝ) *
        F.a 0 (2 * (i : ℤ) - ℓ) =
      -(casKappa Δ ℓ * (F.a 0 ℓ + F.a 0 (-(ℓ : ℤ)))) := by
  obtain ⟨p, hp⟩ := hℓ
  have hl0 := ℓ.cast_nonneg (α := ℝ)
  have hD1 : Δ - ℓ ≠ 0 := by intro h; linarith
  have hD2 : Δ + ℓ + 1 ≠ 0 := by intro h; linarith
  have hk := casKappa_mul hΔ
  have hz : ∀ z : ℤ, z ≠ 0 → (z : ℝ) ≠ 0 := fun z hz => casAll_cast_ne hz
  set H : ℕ → ℝ := fun i => if i = ℓ + 1 then -(casKappa Δ ℓ * F.a 0 ℓ) else
    casPsi Δ ℓ ((2 * (i : ℤ) - ℓ - 1 : ℤ) : ℝ) * F.a 0 (2 * (i : ℤ) - ℓ) with hH
  have hstep : ∀ i ∈ Finset.range (ℓ + 1),
      casCorr Δ ℓ ((2 * (i : ℤ) - ℓ : ℤ) : ℝ) * F.a 0 (2 * (i : ℤ) - ℓ) = H (i + 1) - H i := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hH]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ ℓ + 1))]
    by_cases hil : i = ℓ
    · have hil' := hil.symm
      subst hil'
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), show 2 * (ℓ : ℤ) - ℓ = ℓ by ring]
      have hp2 := casPsi_mul (Δ := Δ) (ℓ := ℓ) ((ℓ : ℝ) - 1) (by
        have a1 := hz (2 * (ℓ : ℤ) - 1) (by omega)
        push_cast at a1
        have a2 : (ℓ : ℝ) - 1 - ℓ - 1 ≠ 0 := by intro h; linarith
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) (by
          intro h; apply a1; linear_combination h)) a2)
      have hr := casCorr_mul (Δ := Δ) (ℓ := ℓ) (ℓ : ℝ) (by
        have h1 : ((ℓ : ℝ) + 2) ^ 2 - (ℓ : ℝ) ^ 2 ≠ 0 := by nlinarith
        have h2 : ((ℓ : ℝ) - 1) ^ 2 - (ℓ : ℝ) ^ 2 ≠ 0 := by
          have a1 := hz (2 * (ℓ : ℤ) - 1) (by omega)
          push_cast at a1
          intro h; apply a1; linear_combination -h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) h1) h2)
      have hM : 4 * (-Δ + ℓ) * ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1) * (Δ + ℓ + 1) ≠ 0 := by
        have a1 := hz (2 * (ℓ : ℤ) - 1) (by omega)
        push_cast at a1
        have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
        have h6 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h5) h6) a1) hD2
      have := casAll_tel_last Δ ℓ (casKappa Δ ℓ) (casPsi Δ ℓ ((ℓ : ℝ) - 1))
        (casCorr Δ ℓ (ℓ : ℝ)) hk hp2 hr hM
      push_cast
      linear_combination (-(F.a 0 ℓ)) * this
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : i + 1 ≠ ℓ + 1)),
        show 2 * ((i + 1 : ℕ) : ℤ) - ℓ - 1 = 2 * (i : ℤ) - ℓ + 1 by push_cast; ring,
        show 2 * ((i + 1 : ℕ) : ℤ) - ℓ = 2 * (i : ℤ) - ℓ + 2 by push_cast; ring]
      have he := F.eqn_one (2 * (i : ℤ) - ℓ + 1)
      rw [show 2 * (i : ℤ) - ℓ + 1 + 1 = 2 * (i : ℤ) - ℓ + 2 by ring,
        show 2 * (i : ℤ) - ℓ + 1 - 1 = 2 * (i : ℤ) - ℓ by ring] at he
      unfold casCp casCm at he
      push_cast at he ⊢
      set k : ℝ := 2 * (i : ℝ) - ℓ with hkdef
      have hk1 := hz (2 * (i : ℤ) - ℓ + 1 + ℓ) (by omega)
      have hk2 := hz (2 * (i : ℤ) - ℓ + 1 - ℓ - 1) (by omega)
      have hk3 := hz (2 * (i : ℤ) - ℓ - 1 + ℓ) (by omega)
      have hk4 := hz (2 * (i : ℤ) - ℓ - 1 - ℓ - 1) (by omega)
      have hk5 := hz ((ℓ : ℤ) + 2 - (2 * (i : ℤ) - ℓ)) (by omega)
      have hk6 := hz ((ℓ : ℤ) + 2 + (2 * (i : ℤ) - ℓ)) (by omega)
      have hk7 := hz ((ℓ : ℤ) - 1 - (2 * (i : ℤ) - ℓ)) (by omega)
      have hk8 := hz ((ℓ : ℤ) - 1 + (2 * (i : ℤ) - ℓ)) (by omega)
      have hk9 := hz (2 * (i : ℤ) - ℓ - ℓ) (by omega)
      have hk10 := hz (2 * (i : ℤ) - ℓ - ℓ - 2) (by omega)
      have hk11 := hz (2 * (i : ℤ) - ℓ - ℓ + 1) (by omega)
      have hk12 := hz (2 * (i : ℤ) - ℓ + ℓ - 1) (by omega)
      have hk13 := hz (2 * (i : ℤ) - ℓ + ℓ + 1) (by omega)
      have hk14 := hz (2 * (i : ℤ) - ℓ + ℓ + 2) (by omega)
      push_cast at hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 hk12 hk13 hk14
      rw [← hkdef] at hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 hk12 hk13 hk14
      have hp1 := casPsi_mul (Δ := Δ) (ℓ := ℓ) (k + 1)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) hk1) hk2)
      have hp2 := casPsi_mul (Δ := Δ) (ℓ := ℓ) (k - 1)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) hk3) hk4)
      have hr := casCorr_mul (Δ := Δ) (ℓ := ℓ) k (by
        have e1 : ((ℓ : ℝ) + 2) ^ 2 - k ^ 2 = ((ℓ : ℝ) + 2 - k) * ((ℓ : ℝ) + 2 + k) := by ring
        have e2 : ((ℓ : ℝ) - 1) ^ 2 - k ^ 2 = ((ℓ : ℝ) - 1 - k) * ((ℓ : ℝ) - 1 + k) := by ring
        rw [e1, e2]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) (mul_ne_zero hk5 hk6))
          (mul_ne_zero hk7 hk8))
      have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
      have hM : -2 * (-Δ + ℓ) * (k - ℓ) * (Δ + ℓ + 1) * (k - ℓ - 2) * (k - ℓ + 1) *
          (k + ℓ - 1) * (k + ℓ + 1) * (k + ℓ + 2) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) h5) hk9) hD2) hk10) hk11) hk12) hk13) hk14
      have := casAll_tel_step Δ ℓ k (casCorr Δ ℓ k) (casPsi Δ ℓ (k + 1)) (casPsi Δ ℓ (k - 1))
        (F.a 0 (2 * (i : ℤ) - ℓ)) (F.a 0 (2 * (i : ℤ) - ℓ + 2)) hp1 hp2 hr
        (by linear_combination he) hM
      linear_combination -this
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  have e1 : H (ℓ + 1) = -(casKappa Δ ℓ * F.a 0 ℓ) := by simp [hH]
  have e0 : H 0 = casPsi Δ ℓ (-(ℓ : ℝ) - 1) * F.a 0 (-(ℓ : ℤ)) := by
    simp [hH]
  rw [e1, e0]
  have hp1 := casPsi_mul (Δ := Δ) (ℓ := ℓ) (-(ℓ : ℝ) - 1) (by
    have h6 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    have a1 : -(ℓ : ℝ) - 1 + ℓ ≠ 0 := by intro h; linarith
    have a2 : -(ℓ : ℝ) - 1 - ℓ - 1 ≠ 0 := by intro h; apply h6; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) a1) a2)
  have hM : -2 * (-Δ + ℓ) * ((ℓ : ℝ) + 1) * (Δ + ℓ + 1) ≠ 0 := by
    have h5 : -Δ + ℓ ≠ 0 := by intro h; apply hD1; linarith
    have h6 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h5) h6) hD2
  have := casAll_tel_first Δ ℓ (casKappa Δ ℓ) (casPsi Δ ℓ (-(ℓ : ℝ) - 1)) hk hp1 hM
  rw [this]
  ring


/-- **`b_2` for every even spin.** Off the level-`2` resonances, every formal even-spin solution of
the `d = 3` Casimir equation has `levelSum 2 = b_2(Δ, ℓ) · levelSum 0`. -/
theorem CasimirFormalBlock.levelSum_two_eq_even {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ)
    (hℓ : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (hres : ¬ casimirB2Resonant Δ ℓ) :
    F.levelSum 2 = casimir3d_b2 Δ ℓ * F.levelSum 0 := by
  have hl0 := ℓ.cast_nonneg (α := ℝ)
  have hb : casimir3d_b2 Δ ℓ = casB2c Δ ℓ := by
    rw [casimir3d_b2_closed_form Δ ℓ (by intro h; linarith) (by intro h; linarith)
      (by intro h; linarith)]
    rfl
  have hsum := F.sum_casCorr hℓ hΔ
  unfold CasimirFormalBlock.levelSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  push_cast
  simp only [add_zero]
  rw [show (0 : ℤ) - ((ℓ : ℤ) + 2) = -((ℓ : ℤ) + 2) by ring,
    show 2 * ((ℓ : ℤ) + 2) - ((ℓ : ℤ) + 2) = (ℓ : ℤ) + 2 by ring,
    F.a_two_eq_casX hℓ hΔ hres, F.a_two_eq_casX hℓ hΔ hres, casX_top, casX_bot, hb]
  have hmid : ∀ i ∈ Finset.range (ℓ + 1),
      F.a 2 (2 * ((i : ℤ) + 1) - ((ℓ : ℤ) + 2)) =
        casB2c Δ ℓ * F.a 0 (2 * (i : ℤ) - ℓ) +
          casCorr Δ ℓ ((2 * (i : ℤ) - ℓ : ℤ) : ℝ) * F.a 0 (2 * (i : ℤ) - ℓ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show 2 * ((i : ℤ) + 1) - ((ℓ : ℤ) + 2) = 2 * (i : ℤ) - ℓ by ring,
      F.a_two_eq_casX hℓ hΔ hres, casX_mid _ _ _ (by omega) (by omega)]
    ring
  rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- **The named gap of `Bootstrap3DCasimirPDE` holds for every even spin.** -/
theorem casimirFormalB2Exact_of_even {ℓ : ℕ} (hℓ : Even ℓ) : CasimirFormalB2Exact ℓ :=
  fun _ hΔ hres F => F.levelSum_two_eq_even hℓ hΔ hres

/-- In particular for every even spin `ℓ ≥ 6`, the range left open in `Bootstrap3DCasimirPDE`. -/
theorem casimirFormalB2Exact_even_ge_six :
    ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ := by
  exact fun _ _ hℓ => casimirFormalB2Exact_of_even hℓ


end CasimirAllSpins

/-! ## The `Λ = 7` bound with no named gap -/

section CasimirPDEBootstrapAllSpins

/-- `c_1 = b_2 c_0` for every block off the level-`2` resonances, with no named gap: scalars by
`levelSum_two_eq_spin0`, every even spin `ℓ ≥ 2` by `levelSum_two_eq_even`. -/
theorem Unitary3DBlockData7PDE.c1_eq_allSpins {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7PDE a Δ ℓ) (hres : ¬ casimirB2Resonant Δ ℓ) :
    B.c 1 = casimir3d_b2 Δ ℓ * B.c 0 := by
  rw [B.hc_diag 1, B.hc_diag 0]
  rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨_, hev, hΔ⟩
  · exact B.formal.levelSum_two_eq_spin0 hΔ
  · exact B.formal.levelSum_two_eq_even hev hΔ hres

/-- `c_1 = b_2 c_0` for every block of a formal-series solution, with no named gap. -/
theorem Unitary3DCrossingSolution7PDE.c1_eq_allSpins {a : ℝ}
    (S : Unitary3DCrossingSolution7PDE a) (i : S.ι) : (S.block i).c 1 =
      casimir3d_b2 (S.dim i) (S.spin i) * (S.block i).c 0 := by
  by_cases hres : casimirB2Resonant (S.dim i) (S.spin i)
  · exact S.hc1_resonant i hres
  · exact (S.block i).c1_eq_allSpins hres

/-- **Exclusion principle for formal-series solutions, no named gap.** Same hypotheses on the
functional as `Unitary3DCrossingSolution7PDE.exists_scalar_lt`, without `CasimirFormalB2Exact`. -/
theorem Unitary3DCrossingSolution7PDE.exists_scalar_lt_allSpins {a Δ_gap : ℝ}
    (S : Unitary3DCrossingSolution7PDE a)
    (α : Fin 10 → ℝ) (hid : 0 < ∑ j : Fin 10, α j * identity3dCrossingVec7 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData7B4 a Δ 0), Δ_gap ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData7 a Δ ℓ), 2 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < Δ_gap := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 10, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData7PDE a (S.dim i) ℓ),
        (ℓ = 0 → Δ_gap ≤ S.dim i) → B.c 1 = casimir3d_b2 (S.dim i) ℓ * B.c 0 →
        0 ≤ ∑ j : Fin 10, α j * B.crossingVec j from
      this (S.spin i) (S.block i) (hnone i) (S.c1_eq_allSpins i)
    intro ℓ B hni h1
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B.toB4 (hni rfl)
    · rw [← B.toBlockData7_crossingVec h1]
      exact hspin (S.dim i) ℓ (B.toBlockData7 h1) hl2 hev hΔ
  have hterm_nn : ∀ i : S.ι,
      0 ≤ S.weight i * ∑ j : Fin 10, α j * (S.block i).crossingVec j :=
    fun i => mul_nonneg (S.hweight_nonneg i) (hblock_nn i)
  have h1 : ∀ j : Fin 10, α j * identity3dCrossingVec7 a j +
      ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j) = 0 := by
    intro j
    rw [tsum_mul_left, ← mul_add, S.hcrossing j, mul_zero]
  have h2 : ∑ j : Fin 10, (α j * identity3dCrossingVec7 a j +
      ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) = 0 := by
    simp [h1]
  rw [Finset.sum_add_distrib] at h2
  have hswap : (∑ j : Fin 10, ∑' i : S.ι, α j * (S.weight i * (S.block i).crossingVec j)) =
      ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) := by
    rw [← Summable.tsum_finsetSum (fun j _ => (S.hsumm j).mul_left (α j))]
    refine tsum_congr fun i => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hswap] at h2
  have htsum_nn :
      0 ≤ ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) :=
    tsum_nonneg hterm_nn
  linarith

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) with no named gap:** every unitary `Λ = 7`
formal-series crossing solution at `Δ_σ = 51815 / 100000` has a scalar with `Δ_ε < 73 / 50` and
`1 / (3 - Δ_ε) < 50 / 77`. Compared with `bootstrap3d_ising_lambda7_pde_gap_and_nu_bound` the
hypothesis `∀ ℓ ≥ 6, CasimirFormalB2Exact ℓ` is gone; the only radial-ratio input left is
`hc1_resonant`, at the level-`2` resonances. -/
theorem bootstrap3d_ising_lambda7_pde_gap_and_nu_bound_allSpins
    (S : Unitary3DCrossingSolution7PDE ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt_allSpins ising3dDualAlpha7B4
    ising3dDualAlpha7B4_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha7B4_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7B4_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end CasimirPDEBootstrapAllSpins
end
end Bootstrap3D
end Criticality
end Ising
end StatMech
