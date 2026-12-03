/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIsland
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedRadialRecursion

/-!
# 3D Mixed-Correlator Bootstrap: a Certified `(Δ_σ, Δ_ε)` Exclusion Grid

This module certifies nine further points of the `(Δ_σ, Δ_ε)` plane as excluded by the
five-equation `⟨σσσσ⟩`, `⟨σεσε⟩`, `⟨εεεε⟩` system of `Bootstrap3DMixedCorrelator` (derivative order
`Λ = 3`, gaps `Δ_{σ'}, Δ_{ε'} ≥ 3`), each by its own exact rational dual functional, and states
every exclusion for `MixedCorrelator3DSolutionExact` (exact odd blocks, no numerically assumed
`c₀ ≤ c₂`, `c₁ ≤ c₃`). Together with the three earlier points it gives a twelve-point grid:

| `Δ_σ` \ `Δ_ε` | `19/20` | `1` | `101/100` | `101815/100000` | `51/50` |
|---|---|---|---|---|---|
| `51/100` | grid 1 | grid 4 | | | grid 6 |
| `51815/100000` | grid 2 | P9 cert 1 | | P9 cert 2 | grid 7 |
| `53/100` | grid 3 | grid 5 | | | grid 8 |
| `3/5` | | P8 | grid 9 | | |

## Where the grid stops, and the 3D Ising point

The 3D Ising point `(0.51815, 1.4126)` lies above every grid point (`mixedGrid_de_le`,
`ising_not_mem_mixedGrid`). It is not proved allowed: a dual functional can only exclude. What the
search behind this module found (floating point, not a theorem) is that the certificate shape used
here (every coefficient of the twelve-digit `ℚ(√2)` lower bound nonnegative, the family
reductions of
`Bootstrap3DMixedCorrelator` and `Bootstrap3DMixedIsland`, the isolated step with
`κ ≤ (4 ρ(1/2))^{Δ_σ - Δ_ε}`) has no solution once `Δ_ε ≥ 103/100` for `Δ_σ ∈ [51/100, 53/100]`,
nor at the Ising point. So the grid traces the edge of what this `Λ = 3` method can exclude, from
below; points between `51/50` and the Ising point are open here, not allowed.

## Contents

1. **Section A (`MixedGridTools`):** the normalization ratios
   `κ ≤ (4 ρ(1/2))^{Δ_σ - Δ_ε}` for `Δ_ε - Δ_σ ≥ 1/2, 48185/100000, 2/5, 0`
   (`mixedGrid_kappa_half`, `_p9`, `_p8`, `_one`), and a 28-digit `√2` lower-bound principle
   (`mixedGrid_sqrt2_lower_bound_hp`) for the isolated `2 × 2` determinants, whose `ℚ` and `√2`
   parts cancel to about eleven digits.
2. **Grid sections 1–9 (`MixedGrid1` … `MixedGrid9`):** for each point the functional
   `mixedGridNAlpha`, its exact identity value, the 25 family conditions, the isolated step and
   `mixedGridN_excludes`, `mixedGridN_excludes_exact`.
3. **Final section (`MixedGridSummary`):** `mixedIsl_excludes_exact` (packet P8 on exact blocks),
   the point list `mixedGridPoints`, `mixedGrid_excludes_exact` over all twelve points,
   `mixedGrid_de_le` and `ising_not_mem_mixedGrid`.

## Scope note

The even blocks still carry the hypotheses of `MixedEvenBlockData`, and reflection positivity and
summability are hypotheses as in `Bootstrap3DMixedCorrelator`. Nothing here derives conformal
invariance or the scaling limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Normalization Ratios and a High-Precision `√2` Bound -/

section MixedGridTools

/-- Monotonicity of `(4 ρ(1/2))^{-δ}` in `δ` (`4 ρ(1/2) < 1`). -/
theorem mixedGrid_rpow_mono {a ds de : ℝ} (h : a ≤ de - ds) :
    (4 * rhoCoord (1 / 2)) ^ (-a) ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) :=
  Real.rpow_le_rpow_of_exponent_ge four_rhoCoord_half_pos
    (by linarith [four_rhoCoord_half_lt]) (by linarith)

theorem mixedGrid_kappa_half {ds de : ℝ} (h : 1 / 2 ≤ de - ds) :
    (1 + √2) / 2 ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
  rw [← four_rhoCoord_half_rpow_neg_half]; exact mixedGrid_rpow_mono h

theorem mixedGrid_kappa_p9 {ds de : ℝ} (h : 48185 / 100000 ≤ de - ds) :
    (25 / 21 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) :=
  four_rhoCoord_half_rpow_ge.trans (mixedGrid_rpow_mono h)

theorem mixedGrid_kappa_p8 {ds de : ℝ} (h : 2 / 5 ≤ de - ds) :
    (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) :=
  four_rhoCoord_half_rpow_neg_two_fifths_ge.trans (mixedGrid_rpow_mono h)

theorem mixedGrid_kappa_one {ds de : ℝ} (h : 0 ≤ de - ds) :
    (1 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
  have := mixedGrid_rpow_mono (a := 0) h
  rwa [neg_zero, Real.rpow_zero] at this

/-- Certified 28-digit lower bound `1414213562373095048801688724 / 10²⁷ < √2`. -/
theorem mixedGrid_sqrt_two_gt :
    (1414213562373095048801688724 : ℝ) / 1000000000000000000000000000 < √2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Certified 28-digit upper bound `√2 < 1414213562373095048801688725 / 10²⁷`. -/
theorem mixedGrid_sqrt_two_lt :
    √2 < (1414213562373095048801688725 : ℝ) / 1000000000000000000000000000 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- `sqrt2_lower_bound` with the 28-digit bounds. -/
theorem mixedGrid_sqrt2_lower_bound_hp {A Bp Bm L : ℝ} (hBp : 0 ≤ Bp) (hBm : 0 ≤ Bm)
    (hL : L = A + 1414213562373095048801688724 / 1000000000000000000000000000 * Bp -
      1414213562373095048801688725 / 1000000000000000000000000000 * Bm)
    (hLn : 0 ≤ L) : 0 ≤ A + √2 * (Bp - Bm) := by
  have h1 := mul_nonneg (sub_nonneg.mpr mixedGrid_sqrt_two_gt.le) hBp
  have h2 := mul_nonneg (sub_nonneg.mpr mixedGrid_sqrt_two_lt.le) hBm
  nlinarith

end MixedGridTools

/-! ### Grid point 1: `(Δ_σ, Δ_ε) = (51/100, 19/20)` -/

section MixedGrid1

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(51/100, 19/20)``. -/
def mixedGrid1Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 30, -2931 / 200]
  | ⟨1, _⟩ => ![30, 7 / 4, 103 / 1000]
  | ⟨2, _⟩ => ![9577 / 500, 12417 / 1000, -173 / 200]
  | ⟨3, _⟩ => ![30, 2547 / 200, -57 / 50]
  | ⟨4, _⟩ => ![114 / 125, 84 / 125, -1733 / 1000]

theorem mixedGrid1Alpha_identity :
    mixedPair mixedGrid1Alpha (mixedIdentityVec (51 / 100) (19 / 20)) = (15691 / 3125000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid1Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid1Alpha_identity_pos : 0 < mixedPair mixedGrid1Alpha (mixedIdentityVec (51 / 100)
    (19 / 20)) := by
  rw [mixedGrid1Alpha_identity]; norm_num

theorem mixedGrid1_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) =
      ((-4193405843 / 7812500 : ℝ) + (-921852 / 3125 : ℝ) * x + (-1037577 / 3125 : ℝ) * t +
      (-268709 / 6250 : ℝ) * x ^ 2 + (-345859 / 3125 : ℝ) * x * t + (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((244555281 / 625000 : ℝ) + (151133427 / 625000 : ℝ) * x + (163508427 / 625000 : ℝ) *
          t +
        (6549 / 125 : ℝ) * x ^ 2 + (15573 / 125 : ℝ) * x * t + (8199 / 125 : ℝ) * t ^ 2 +
        (636 / 125 : ℝ) * x ^ 3 + (2458 / 125 : ℝ) * x ^ 2 * t + (2733 / 125 : ℝ) * x * t ^ 2 +
        (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1038092769940637597 / 62500000000000000 : ℝ) +
      (2936454219085634199 / 62500000000000000 : ℝ) * x +
      (2372043502518509199 / 62500000000000000 : ℝ) * t +
      (388750461996113 / 12500000000000 : ℝ) * x ^ 2 +
      (818918780678801 / 12500000000000 : ℝ) * x * t +
      (467795699787163 / 12500000000000 : ℝ) * t ^ 2 +
      (22485995641683 / 3125000000000 : ℝ) * x ^ 3 +
      (173806846815273 / 6250000000000 : ℝ) * x ^ 2 * t +
      (386504566595721 / 12500000000000 : ℝ) * x * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-120946749393 / 1953125 : ℝ) + (-15376809 / 625 : ℝ) * x + (-15463791 / 625 : ℝ) * t +
      (-15173851 / 6250 : ℝ) * x ^ 2 + (-15463791 / 3125 : ℝ) * x * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((7403089263 / 125000 : ℝ) + (20329964263 / 625000 : ℝ) * x +
        (20480339263 / 625000 : ℝ) * t + (153719 / 25 : ℝ) * x ^ 2 + (312651 / 25 : ℝ) * x * t +
        (156927 / 25 : ℝ) * t ^ 2 + (50304 / 125 : ℝ) * x ^ 3 + (154922 / 125 : ℝ) * x ^ 2 * t +
        (156927 / 125 : ℝ) * x * t ^ 2 + (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((272895727801832783331 / 12500000000000000 : ℝ) +
      (1337410218323202158331 / 62500000000000000 : ℝ) * x +
      (1349978254767341033331 / 62500000000000000 : ℝ) * t +
      (15669609059395403 / 2500000000000 : ℝ) * x ^ 2 +
      (31844495648854287 / 2500000000000 : ℝ) * x * t +
      (16007312770203699 / 2500000000000 : ℝ) * t ^ 2 +
      (55578593001141 / 97656250000 : ℝ) * x ^ 3 +
      (10954639675474257 / 6250000000000 : ℝ) * x ^ 2 * t +
      (22192829170203699 / 12500000000000 : ℝ) * x * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x +
          0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-4875881007699 / 1953125 : ℝ) + (-94814523489 / 78125 : ℝ) * x +
      (-597721659 / 3125 : ℝ) * x ^ 2 + (-1207296 / 125 : ℝ) * x ^ 3) +
      √2 * (((3447978790041 / 1953125 : ℝ) + (268983527367 / 312500 : ℝ) * x +
        (429164756 / 3125 : ℝ) * x ^ 2 + (905472 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-22209267789 / 31250 : ℝ) + (-60989892789 / 156250 : ℝ) * x +
      (-1844628 / 25 : ℝ) * x ^ 2 + (-603648 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((29735994108488835717 / 195312500000000000 : ℝ) +
      (114205850053345637979 / 31250000000000000 : ℝ) * x +
      (230223985660295793 / 78125000000000 : ℝ) * x ^ 2 +
      (28607337010269 / 48828125000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((-3614780843 / 7812500 : ℝ) + (-921852 / 3125 : ℝ) * x + (-1037577 / 3125 : ℝ) * t +
      (-268709 / 6250 : ℝ) * x ^ 2 + (-345859 / 3125 : ℝ) * x * t + (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((219805281 / 625000 : ℝ) + (142883427 / 625000 : ℝ) * x + (155258427 / 625000 : ℝ) *
          t +
        (6549 / 125 : ℝ) * x ^ 2 + (15573 / 125 : ℝ) * x * t + (8199 / 125 : ℝ) * t ^ 2 +
        (636 / 125 : ℝ) * x ^ 3 + (2458 / 125 : ℝ) * x ^ 2 * t + (2733 / 125 : ℝ) * x * t ^ 2 +
        (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2166914203074887597 / 62500000000000000 : ℝ) +
      (1769728030130384199 / 62500000000000000 : ℝ) * x +
      (1205317313563259199 / 62500000000000000 : ℝ) * t +
      (388750461996113 / 12500000000000 : ℝ) * x ^ 2 +
      (818918780678801 / 12500000000000 : ℝ) * x * t +
      (467795699787163 / 12500000000000 : ℝ) * t ^ 2 +
      (22485995641683 / 3125000000000 : ℝ) * x ^ 3 +
      (173806846815273 / 6250000000000 : ℝ) * x ^ 2 * t +
      (386504566595721 / 12500000000000 : ℝ) * x * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-120403111893 / 1953125 : ℝ) + (-15376809 / 625 : ℝ) * x + (-15463791 / 625 : ℝ) * t +
      (-15173851 / 6250 : ℝ) * x ^ 2 + (-15463791 / 3125 : ℝ) * x * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((7342939263 / 125000 : ℝ) + (20269814263 / 625000 : ℝ) * x +
        (20420189263 / 625000 : ℝ) * t + (153719 / 25 : ℝ) * x ^ 2 + (312651 / 25 : ℝ) * x * t +
        (156927 / 25 : ℝ) * t ^ 2 + (50304 / 125 : ℝ) * x ^ 3 + (154922 / 125 : ℝ) * x ^ 2 * t +
        (156927 / 125 : ℝ) * x * t ^ 2 + (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((267868513224177233331 / 12500000000000000 : ℝ) +
      (1328903723745546608331 / 62500000000000000 : ℝ) * x +
      (1341471760189685483331 / 62500000000000000 : ℝ) * t +
      (15669609059395403 / 2500000000000 : ℝ) * x ^ 2 +
      (31844495648854287 / 2500000000000 : ℝ) * x * t +
      (16007312770203699 / 2500000000000 : ℝ) * t ^ 2 +
      (55578593001141 / 97656250000 : ℝ) * x ^ 3 +
      (10954639675474257 / 6250000000000 : ℝ) * x ^ 2 * t +
      (22192829170203699 / 12500000000000 : ℝ) * x * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x +
          0 + 2) =
      ((-4843539282699 / 1953125 : ℝ) + (-94634073489 / 78125 : ℝ) * x +
      (-597721659 / 3125 : ℝ) * x ^ 2 + (-1207296 / 125 : ℝ) * x ^ 3) +
      √2 * (((3424913890041 / 1953125 : ℝ) + (268442177367 / 312500 : ℝ) * x +
        (429164756 / 3125 : ℝ) * x ^ 2 + (905472 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-22028817789 / 31250 : ℝ) + (-60809442789 / 156250 : ℝ) * x +
      (-1844628 / 25 : ℝ) * x ^ 2 + (-603648 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2039054637707535717 / 195312500000000000 : ℝ) +
      (109827398854445687979 / 31250000000000000 : ℝ) * x +
      (230223985660295793 / 78125000000000 : ℝ) * x ^ 2 +
      (28607337010269 / 48828125000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((-3614780843 / 7812500 : ℝ) + (-728977 / 3125 : ℝ) * x + (-1037577 / 3125 : ℝ) * t +
      (-191559 / 6250 : ℝ) * x ^ 2 + (-345859 / 3125 : ℝ) * x * t + (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((219805281 / 625000 : ℝ) + (122258427 / 625000 : ℝ) * x + (155258427 / 625000 : ℝ) *
          t +
        (4349 / 125 : ℝ) * x ^ 2 + (14198 / 125 : ℝ) * x * t + (8199 / 125 : ℝ) * t ^ 2 +
        (361 / 125 : ℝ) * x ^ 3 + (2183 / 125 : ℝ) * x ^ 2 * t + (2733 / 125 : ℝ) * x * t ^ 2 +
        (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2166914203074887597 / 62500000000000000 : ℝ) +
      (2710412557742259199 / 62500000000000000 : ℝ) * x +
      (1205317313563259199 / 62500000000000000 : ℝ) * t +
      (231923478274713 / 12500000000000 : ℝ) * x ^ 2 +
      (312232207926463 / 6250000000000 : ℝ) * x * t +
      (467795699787163 / 12500000000000 : ℝ) * t ^ 2 +
      (51053109601557 / 12500000000000 : ℝ) * x ^ 3 +
      (308722820665371 / 12500000000000 : ℝ) * x ^ 2 * t +
      (386504566595721 / 12500000000000 : ℝ) * x * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-120403111893 / 1953125 : ℝ) + (-15231839 / 625 : ℝ) * x + (-15463791 / 625 : ℝ) * t +
      (-14883911 / 6250 : ℝ) * x ^ 2 + (-15463791 / 3125 : ℝ) * x * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((7342939263 / 125000 : ℝ) + (20019189263 / 625000 : ℝ) * x +
        (20420189263 / 625000 : ℝ) * t + (149709 / 25 : ℝ) * x ^ 2 + (310646 / 25 : ℝ) * x * t +
        (156927 / 25 : ℝ) * t ^ 2 + (48299 / 125 : ℝ) * x ^ 3 + (152917 / 125 : ℝ) * x ^ 2 * t +
        (156927 / 125 : ℝ) * x * t ^ 2 + (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((267868513224177233331 / 12500000000000000 : ℝ) +
      (1307956996338648483331 / 62500000000000000 : ℝ) * x +
      (1341471760189685483331 / 62500000000000000 : ℝ) * t +
      (15218485420885033 / 2500000000000 : ℝ) * x ^ 2 +
      (15780472914799551 / 1250000000000 : ℝ) * x * t +
      (16007312770203699 / 2500000000000 : ℝ) * t ^ 2 +
      (6830510084890863 / 12500000000000 : ℝ) * x ^ 3 +
      (21625729531693329 / 12500000000000 : ℝ) * x ^ 2 * t +
      (22192829170203699 / 12500000000000 : ℝ) * x * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
          x + 0 + 2) =
      ((-4843539282699 / 1953125 : ℝ) + (-93556015989 / 78125 : ℝ) * x +
      (-583082199 / 3125 : ℝ) * x ^ 2 + (-1159176 / 125 : ℝ) * x ^ 3) +
      √2 * (((3424913890041 / 1953125 : ℝ) + (265366857367 / 312500 : ℝ) * x +
        (418502866 / 3125 : ℝ) * x ^ 2 + (869382 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-22028817789 / 31250 : ℝ) + (-60057567789 / 156250 : ℝ) * x +
      (-1796508 / 25 : ℝ) * x ^ 2 + (-579588 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2039054637707535717 / 195312500000000000 : ℝ) +
      (106134473591674847979 / 31250000000000000 : ℝ) * x +
      (438511499395737621 / 156250000000000 : ℝ) * x ^ 2 +
      (3515790764017767 / 6250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-7219672093 / 7812500 : ℝ) + (-1344861 / 3125 : ℝ) * x + (-1383436 / 3125 : ℝ) * t +
      (-268709 / 6250 : ℝ) * x ^ 2 + (-345859 / 3125 : ℝ) * x * t + (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((113403427 / 156250 : ℝ) + (253663427 / 625000 : ℝ) * x + (259163427 / 625000 : ℝ) *
          t +
        (9557 / 125 : ℝ) * x ^ 2 + (21589 / 125 : ℝ) * x * t + (10932 / 125 : ℝ) * t ^ 2 +
        (636 / 125 : ℝ) * x ^ 3 + (2458 / 125 : ℝ) * x ^ 2 * t + (2733 / 125 : ℝ) * x * t ^ 2 +
        (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1598322262263624199 / 15625000000000000 : ℝ) +
      (8976205874065244199 / 62500000000000000 : ℝ) * x +
      (8982523333368744199 / 62500000000000000 : ℝ) * t +
      (814145901557009 / 12500000000000 : ℝ) * x ^ 2 +
      (1669709659800593 / 12500000000000 : ℝ) * x * t +
      (213575066595721 / 3125000000000 : ℝ) * t ^ 2 +
      (22485995641683 / 3125000000000 : ℝ) * x ^ 3 +
      (173806846815273 / 6250000000000 : ℝ) * x ^ 2 * t +
      (386504566595721 / 12500000000000 : ℝ) * x * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-154909674411 / 3906250 : ℝ) + (-61710194 / 3125 : ℝ) * x + (-61855164 / 3125 : ℝ) * t +
      (-15173851 / 6250 : ℝ) * x ^ 2 + (-15463791 / 3125 : ℝ) * x * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((5049184263 / 156250 : ℝ) + (13378524263 / 625000 : ℝ) * x +
        (13418624263 / 625000 : ℝ) * t + (617683 / 125 : ℝ) * x ^ 2 +
        (1253411 / 125 : ℝ) * x * t + (627708 / 125 : ℝ) * t ^ 2 + (50304 / 125 : ℝ) * x ^ 3 +
        (154922 / 125 : ℝ) * x ^ 2 * t + (156927 / 125 : ℝ) * x * t ^ 2 +
        (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((94423788719977298331 / 15625000000000000 : ℝ) +
      (657805165723070878331 / 62500000000000000 : ℝ) * x +
      (660576762108174578331 / 62500000000000000 : ℝ) * t +
      (57005865584538871 / 12500000000000 : ℝ) * x ^ 2 +
      (115403919542374407 / 12500000000000 : ℝ) * x * t +
      (14460933670203699 / 3125000000000 : ℝ) * t ^ 2 +
      (55578593001141 / 97656250000 : ℝ) * x ^ 3 +
      (10954639675474257 / 6250000000000 : ℝ) * x ^ 2 * t +
      (22192829170203699 / 12500000000000 : ℝ) * x * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-4875881007699 / 1953125 : ℝ) + (-95245746489 / 78125 : ℝ) * x +
      (-600127659 / 3125 : ℝ) * x ^ 2 + (-1207296 / 125 : ℝ) * x ^ 3) +
      √2 * (((3447978790041 / 1953125 : ℝ) + (270213655367 / 312500 : ℝ) * x +
        (430969256 / 3125 : ℝ) * x ^ 2 + (905472 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-22209267789 / 31250 : ℝ) + (-61290642789 / 156250 : ℝ) * x +
      (-1854252 / 25 : ℝ) * x ^ 2 + (-603648 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((29735994108488835717 / 195312500000000000 : ℝ) +
      (115683020158453973979 / 31250000000000000 : ℝ) * x +
      (116936347496356209 / 39062500000000 : ℝ) * x ^ 2 +
      (28607337010269 / 48828125000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2) =
      ((-130425162537 / 3906250 : ℝ) + (-1348884781 / 78125 : ℝ) * x +
      (-8152581 / 3125 : ℝ) * x ^ 2 + (-15264 / 125 : ℝ) * x ^ 3) +
      √2 * (((184497563741 / 7812500 : ℝ) + (3816189043 / 312500 : ℝ) * x +
        (5790004 / 3125 : ℝ) * x ^ 2 + (11448 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-680420562 / 78125 : ℝ) + (-760990281 / 156250 : ℝ) * x + (-114684 /
        125 : ℝ) * x ^ 2 +
      (-7632 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((6863179274575402617 / 781250000000000000 : ℝ) +
      (136717717839111191 / 31250000000000000 : ℝ) * x +
      (893029574413737 / 78125000000000 : ℝ) * x ^ 2 +
      (11573960775147 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((-7219672093 / 7812500 : ℝ) + (-1229136 / 3125 : ℝ) * x + (-1383436 / 3125 : ℝ) * t +
      (-191559 / 6250 : ℝ) * x ^ 2 + (-345859 / 3125 : ℝ) * x * t + (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((113403427 / 156250 : ℝ) + (237163427 / 625000 : ℝ) * x + (259163427 / 625000 : ℝ) *
          t +
        (7632 / 125 : ℝ) * x ^ 2 + (20764 / 125 : ℝ) * x * t + (10932 / 125 : ℝ) * t ^ 2 +
        (361 / 125 : ℝ) * x ^ 3 + (2183 / 125 : ℝ) * x ^ 2 * t + (2733 / 125 : ℝ) * x * t ^ 2 +
        (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1598322262263624199 / 15625000000000000 : ℝ) +
      (8957253496154744199 / 62500000000000000 : ℝ) * x +
      (8982523333368744199 / 62500000000000000 : ℝ) * t +
      (43513111925049 / 781250000000 : ℝ) * x ^ 2 +
      (388259260226267 / 3125000000000 : ℝ) * x * t +
      (213575066595721 / 3125000000000 : ℝ) * t ^ 2 +
      (51053109601557 / 12500000000000 : ℝ) * x ^ 3 +
      (308722820665371 / 12500000000000 : ℝ) * x ^ 2 * t +
      (386504566595721 / 12500000000000 : ℝ) * x * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-154909674411 / 3906250 : ℝ) + (-61275284 / 3125 : ℝ) * x + (-61855164 / 3125 : ℝ) * t +
      (-14883911 / 6250 : ℝ) * x ^ 2 + (-15463791 / 3125 : ℝ) * x * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((5049184263 / 156250 : ℝ) + (13258224263 / 625000 : ℝ) * x +
        (13418624263 / 625000 : ℝ) * t + (603648 / 125 : ℝ) * x ^ 2 +
        (1247396 / 125 : ℝ) * x * t + (627708 / 125 : ℝ) * t ^ 2 + (48299 / 125 : ℝ) * x ^ 3 +
        (152917 / 125 : ℝ) * x ^ 2 * t + (156927 / 125 : ℝ) * x * t ^ 2 +
        (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((94423788719977298331 / 15625000000000000 : ℝ) +
      (649490376567759778331 / 62500000000000000 : ℝ) * x +
      (660576762108174578331 / 62500000000000000 : ℝ) * t +
      (108595501659673 / 24414062500 : ℝ) * x ^ 2 +
      (28638317521152213 / 3125000000000 : ℝ) * x * t +
      (14460933670203699 / 3125000000000 : ℝ) * t ^ 2 +
      (6830510084890863 / 12500000000000 : ℝ) * x ^ 3 +
      (21625729531693329 / 12500000000000 : ℝ) * x ^ 2 * t +
      (22192829170203699 / 12500000000000 : ℝ) * x * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x +
          1 + 2) =
      ((-4875881007699 / 1953125 : ℝ) + (-94598911989 / 78125 : ℝ) * x +
      (-587894199 / 3125 : ℝ) * x ^ 2 + (-1159176 / 125 : ℝ) * x ^ 3) +
      √2 * (((3447978790041 / 1953125 : ℝ) + (268368463367 / 312500 : ℝ) * x +
        (422111866 / 3125 : ℝ) * x ^ 2 + (869382 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-22209267789 / 31250 : ℝ) + (-60839517789 / 156250 : ℝ) * x +
      (-1815756 / 25 : ℝ) * x ^ 2 + (-579588 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((29735994108488835717 / 195312500000000000 : ℝ) +
      (113467265000791469979 / 31250000000000000 : ℝ) * x +
      (453106336725404121 / 156250000000000 : ℝ) * x ^ 2 +
      (3515790764017767 / 6250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 +
          x + 2) =
      ((-130425162537 / 3906250 : ℝ) + (-1247308531 / 78125 : ℝ) * x +
      (-6303231 / 3125 : ℝ) * x ^ 2 + (-8664 / 125 : ℝ) * x ^ 3) +
      √2 * (((184497563741 / 7812500 : ℝ) + (3532944043 / 312500 : ℝ) * x +
        (4474604 / 3125 : ℝ) * x ^ 2 + (6498 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-680420562 / 78125 : ℝ) + (-711490281 / 156250 : ℝ) * x + (-91584 / 125
        : ℝ) * x ^ 2 +
      (-4332 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((6863179274575402617 / 781250000000000000 : ℝ) +
      (710325670490046191 / 31250000000000000 : ℝ) * x +
      (620366575876287 / 78125000000000 : ℝ) * x ^ 2 +
      (26277986414013 / 6250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1181543853957 / 312500 : ℝ) + (-2315188413 / 1250 : ℝ) * x +
        (-14330859 / 50 : ℝ) * x ^ 2 + (-13824 : ℝ) * x ^ 3) +
        √2 * (((836297344047 / 312500 : ℝ) + (16440047069 / 12500 : ℝ) * x +
          (25715151 / 125 : ℝ) * x ^ 2 + (10272 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-3589681106 / 15625 : ℝ) + (-132452823 / 1250 : ℝ) * x + (-4045601 / 250 : ℝ)
      * x ^ 2 +
        (-4032 / 5 : ℝ) * x ^ 3) +
        √2 * (((10153728429 / 62500 : ℝ) + (938144907 / 12500 : ℝ) * x +
          (7225857 / 625 : ℝ) * x ^ 2 + (2996 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-23578622523713 / 31250000 : ℝ) + (-114842487663 / 312500 : ℝ) * x +
        (-181360128 / 3125 : ℝ) * x ^ 2 + (-366768 / 125 : ℝ) * x ^ 3) +
        √2 * (((16675237900023 / 31250000 : ℝ) + (325695371281 / 1250000 : ℝ) * x +
          (129920463 / 3125 : ℝ) * x ^ 2 + (272529 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((115919216827738271139 / 31250000000000000 : ℝ) +
        (9785340098096719353 / 1250000000000000 : ℝ) * x +
        (53956780259246787 / 12500000000000 : ℝ) * x ^ 2 +
        (2196255352077 / 3125000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((81602891363361673 / 6250000000000000 : ℝ) +
        (220902094774234959 / 1250000000000000 : ℝ) * x +
        (10490246914620109 / 62500000000000 : ℝ) * x ^ 2 +
        (5124595821513 / 125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((585348183266222085370592573 / 976562500000000 : ℝ) +
      (5317196196475324364100099 / 9765625000000 : ℝ) * x +
      (31606509984303708886699 / 156250000000 : ℝ) * x ^ 2 +
      (1920711826234202523 / 48828125 : ℝ) * x ^ 3 + (16474804976525987 / 3906250 : ℝ) * x ^ 4 +
      (92090079378684 / 390625 : ℝ) * x ^ 5 + (83462722494 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((206951823055430149046279601 / 488281250000000 : ℝ) +
        (7519643757283117213343651 / 19531250000000 : ℝ) * x +
        (5587269293009764766889 / 39062500000 : ℝ) * x ^ 2 +
        (10864992626434042913 / 390625000 : ℝ) * x ^ 3 +
        (11648623983648903 / 3906250 : ℝ) * x ^ 4 + (65098689349158 / 390625 : ℝ) * x ^ 5 +
        (58944567456 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((146513246844997419664749471 / 976562500000000 : ℝ) +
      (2664987003694690964730537 / 19531250000000 : ℝ) * x +
      (79392093390414430420271 / 1562500000000 : ℝ) * x ^ 2 +
      (1938633076342345323 / 195312500 : ℝ) * x ^ 3 +
      (83814835673297399 / 78125000 : ℝ) * x ^ 4 + (23727434465646 / 390625 : ℝ) * x ^ 5 +
      (21899544159 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((835442787769965142624213249481 / 24414062500000000000000000 : ℝ) +
          (510356738173184318742406727531 / 976562500000000000000000 : ℝ) * x +
          (1774261610187928342351998209 / 1953125000000000000000 : ℝ) * x ^ 2 +
          (13734120594989995023879353 / 19531250000000000000 : ℝ) * x ^ 3 +
          (58147789238250859546543 / 195312500000000000 : ℝ) * x ^ 4 +
          (665750198557529163099 / 9765625000000000 : ℝ) * x ^ 5 +
          (160180889221915773 / 24414062500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-722538054 / 625 : ℝ) * X ^ 2 + (-6755746347 / 15625 : ℝ) * X * Y +
      (-39204522 / 625 : ℝ) * Y ^ 2 + (-1987191054 / 3125 : ℝ) * x * X ^ 2 +
      (-18576346347 / 78125 : ℝ) * x * X * Y + (-100906722 / 3125 : ℝ) * x * Y ^ 2 +
      (-14437224 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-5616432 / 125 : ℝ) * x ^ 2 * X * Y +
      (-3728088 / 625 : ℝ) * x ^ 2 * Y ^ 2 + (-6912 : ℝ) * x ^ 3 * X ^ 2 +
      (-366768 / 125 : ℝ) * x ^ 3 * X * Y + (-2016 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4422295551 / 62500 : ℝ) + (-34561467 / 1250 : ℝ) * x + (-3544956 / 125 : ℝ) *
      t +
        (-129957 / 50 : ℝ) * x ^ 2 + (-3544956 / 625 : ℝ) * x * t + (-1772478 / 625 : ℝ) * t ^ 2) +
        √2 * (((40141003 / 500 : ℝ) + (110399503 / 2500 : ℝ) * x + (114796003 / 2500 : ℝ) * t +
          (200517 / 25 : ℝ) * x ^ 2 + (439137 / 25 : ℝ) * x * t + (44793 / 5 : ℝ) * t ^ 2 +
          (480 : ℝ) * x ^ 3 + (41862 / 25 : ℝ) * x ^ 2 * t + (44793 / 25 : ℝ) * x * t ^ 2 +
          (14931 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-15687258 / 3125 : ℝ) + (-2463041 / 1250 : ℝ) * x + (-245408 / 125 : ℝ) * t +
        (-49679 / 250 : ℝ) * x ^ 2 + (-245408 / 625 : ℝ) * x * t + (-122704 / 625 : ℝ) * t ^ 2) +
        √2 * (((2178029 / 500 : ℝ) + (5605929 / 2500 : ℝ) * x + (5575029 / 2500 : ℝ) * t +
          (51779 / 125 : ℝ) * x ^ 2 + (102219 / 125 : ℝ) * x * t + (10191 / 25 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (10294 / 125 : ℝ) * x ^ 2 * t + (10191 / 125 : ℝ) * x * t ^ 2 +
          (3397 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-96982886259 / 6250000 : ℝ) + (-15443813 / 2500 : ℝ) * x + (-310039 / 50 : ℝ)
      * t +
        (-382704 / 625 : ℝ) * x ^ 2 + (-310039 / 250 : ℝ) * x * t + (-310039 / 500 : ℝ) * t ^ 2) +
        √2 * (((750638483 / 50000 : ℝ) + (2064038483 / 250000 : ℝ) * x +
          (2081138483 / 250000 : ℝ) * t + (39003 / 25 : ℝ) * x ^ 2 + (79488 / 25 : ℝ) * x * t +
          (7983 / 5 : ℝ) * t ^ 2 + (2547 / 25 : ℝ) * x ^ 3 + (7869 / 25 : ℝ) * x ^ 2 * t +
          (7983 / 25 : ℝ) * x * t ^ 2 + (2661 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2138958644173485711 / 50000000000000 : ℝ) +
        (8700554042150750211 / 250000000000000 : ℝ) * x +
        (9144694434846720711 / 250000000000000 : ℝ) * t +
        (21859536088574529 / 2500000000000 : ℝ) * x ^ 2 +
        (47923526113847469 / 2500000000000 : ℝ) * x * t +
        (4916704409923941 / 500000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (2960090407396647 / 1250000000000 : ℝ) * x ^ 2 * t +
        (6334686809923941 / 2500000000000 : ℝ) * x * t ^ 2 +
        (2111562269974647 / 2500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((57023687103516873 / 50000000000000 : ℝ) +
        (300189882148329173 / 250000000000000 : ℝ) * x +
        (297612162240605873 / 250000000000000 : ℝ) * t +
        (4838706404595623 / 12500000000000 : ℝ) * x ^ 2 +
        (9547789613189903 / 12500000000000 : ℝ) * x * t +
        (950409041411267 / 2500000000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (727895720551839 / 6250000000000 : ℝ) * x ^ 2 * t +
        (1441225041411267 / 12500000000000 : ℝ) * x * t ^ 2 +
        (480408347137089 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((14182325339729472803669 / 39062500000000 : ℝ) +
      (5241876250323174621 / 15625000000 : ℝ) * x + (1084521019508853891 / 3125000000 : ℝ) * t +
      (805261929420950467 / 6250000000 : ℝ) * x ^ 2 +
      (4260804674559903891 / 15625000000 : ℝ) * x * t +
      (4372986811786353891 / 31250000000 : ℝ) * t ^ 2 + (10407490867563 / 390625 : ℝ) * x ^ 3 +
      (135354809479581 / 1562500 : ℝ) * x ^ 2 * t + (283729212392121 / 3125000 : ℝ) * x * t ^ 2 +
      (1928026396911 / 62500 : ℝ) * t ^ 3 + (496800100571 / 156250 : ℝ) * x ^ 4 +
      (5533317713928 / 390625 : ℝ) * x ^ 3 * t + (35549109942411 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
      (4926604708911 / 312500 : ℝ) * x * t ^ 3 + (4991226796911 / 1250000 : ℝ) * t ^ 4 +
      (131900436 / 625 : ℝ) * x ^ 5 + (3803193132 / 3125 : ℝ) * x ^ 4 * t +
      (1669022316 / 625 : ℝ) * x ^ 3 * t ^ 2 + (8844950064 / 3125 : ℝ) * x ^ 2 * t ^ 3 +
      (4562489556 / 3125 : ℝ) * x * t ^ 4 + (183792024 / 625 : ℝ) * t ^ 5 +
      (3825582 / 625 : ℝ) * x ^ 6 + (27848628 / 625 : ℝ) * x ^ 5 * t +
      (394124226 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (569558688 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
      (448709712 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (183792024 / 3125 : ℝ) * x * t ^ 5 +
      (30632004 / 3125 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((38330580208804989903 / 156250000000 : ℝ) +
        (169737526059535402403 / 781250000000 : ℝ) * x +
        (175715514629017364903 / 781250000000 : ℝ) * t +
        (24079265790849333 / 312500000 : ℝ) * x ^ 2 +
        (51108006414592413 / 312500000 : ℝ) * x * t + (5244799485485097 / 62500000 : ℝ) * t ^ 2 +
        (214117983055409 / 15625000 : ℝ) * x ^ 3 +
        (7008678372750789 / 156250000 : ℝ) * x ^ 2 * t +
        (14724079976075097 / 312500000 : ℝ) * x * t ^ 2 +
        (4994201594161699 / 312500000 : ℝ) * t ^ 3 + (38160348471 / 31250 : ℝ) * x ^ 4 +
        (861241243341 / 156250 : ℝ) * x ^ 3 * t + (695865423087 / 78125 : ℝ) * x ^ 2 * t ^ 2 +
        (965163036153 / 156250 : ℝ) * x * t ^ 3 + (9737805297 / 6250 : ℝ) * t ^ 4 +
        (677999574 / 15625 : ℝ) * x ^ 5 + (3998622123 / 15625 : ℝ) * x ^ 4 * t +
        (88760559423 / 156250 : ℝ) * x ^ 3 * t ^ 2 + (94505555121 / 156250 : ℝ) * x ^ 2 * t ^ 3 +
        (9737805297 / 31250 : ℝ) * x * t ^ 4 + (9737805297 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((310824554070328711 / 2500000000 : ℝ) + (778057943899128711 /
          6250000000 : ℝ) * x +
      (806898763368828711 / 6250000000 : ℝ) * t +
      (3263067819285028711 / 62500000000 : ℝ) * x ^ 2 +
      (3458925256623428711 / 31250000000 : ℝ) * x * t +
      (3556995700562828711 / 62500000000 : ℝ) * t ^ 2 + (18431825207283 / 1562500 : ℝ) * x ^ 3 +
      (29989091867263 / 781250 : ℝ) * x ^ 2 * t + (62927328738213 / 1562500 : ℝ) * x * t ^ 2 +
      (2140848568597 / 156250 : ℝ) * t ^ 3 + (4746833686799 / 3125000 : ℝ) * x ^ 4 +
      (2643826387599 / 390625 : ℝ) * x ^ 3 * t + (4247630294348 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (5889071458597 / 781250 : ℝ) * x * t ^ 3 + (5969849068597 / 3125000 : ℝ) * t ^ 4 +
      (65950218 / 625 : ℝ) * x ^ 5 + (1901596566 / 3125 : ℝ) * x ^ 4 * t +
      (834511158 / 625 : ℝ) * x ^ 3 * t ^ 2 + (4422475032 / 3125 : ℝ) * x ^ 2 * t ^ 3 +
      (2281244778 / 3125 : ℝ) * x * t ^ 4 + (91896012 / 625 : ℝ) * t ^ 5 +
      (1912791 / 625 : ℝ) * x ^ 6 + (13924314 / 625 : ℝ) * x ^ 5 * t +
      (197062113 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (284779344 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
      (224354856 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (91896012 / 3125 : ℝ) * x * t ^ 5 +
      (15316002 / 3125 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((126083748686573110061721967543 / 7812500000000000000000 : ℝ) +
          (1102435055896754282496327880043 / 39062500000000000000000 : ℝ) * x +
          (1131549548413791050582399342543 / 39062500000000000000000 : ℝ) * t +
          (310493610873781006111155373 / 15625000000000000000 : ℝ) * x ^ 2 +
          (646922883673872510777488853 / 15625000000000000000 : ℝ) * x * t +
          (66435352961801882561507457 / 3125000000000000000 : ℝ) * t ^ 2 +
          (5674553955805478059104329 / 781250000000000000 : ℝ) * x ^ 3 +
          (181185646942727258417714109 / 7812500000000000000 : ℝ) * x ^ 2 * t +
          (377496382173945595061297457 / 15625000000000000000 : ℝ) * x * t ^ 2 +
          (128863217841585432372835819 / 15625000000000000000 : ℝ) * t ^ 3 +
          (2269656888068245193951 / 1562500000000000 : ℝ) * x ^ 4 +
          (49767401937867196844421 / 7812500000000000 : ℝ) * x ^ 3 * t +
          (39667658909980891666647 / 3906250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (54917784941003456963793 / 7812500000000000 : ℝ) * x * t ^ 3 +
          (559239883286089803657 / 312500000000000 : ℝ) * t ^ 4 +
          (58466867679033439347 / 390625000000000 : ℝ) * x ^ 5 +
          (668053001141034573363 / 781250000000000 : ℝ) * x ^ 4 * t +
          (14586459602977874634663 / 7812500000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (15429823271381556902601 / 7812500000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1592677962058339803657 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1608833484058339803657 / 7812500000000000 : ℝ) * t ^ 5 + (3825582 / 625 : ℝ) * x ^ 6 +
          (27848628 / 625 : ℝ) * x ^ 5 * t + (394124226 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
          (569558688 / 3125 : ℝ) * x ^ 3 * t ^ 3 + (448709712 / 3125 : ℝ) * x ^ 2 * t ^ 4 +
          (183792024 / 3125 : ℝ) * x * t ^ 5 + (30632004 / 3125 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X Y = X
      ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-95156998359 / 31250 : ℝ) + (-955808709 / 625 : ℝ) * x + (-5982021 / 25 : ℝ) *
      x ^ 2 +
        (-11520 : ℝ) * x ^ 3) +
        √2 * (((33662850403 / 15625 : ℝ) + (1357550631 / 1250 : ℝ) * x + (4305324 / 25 : ℝ) * x ^
            2 +
          (8640 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-601919164 / 3125 : ℝ) + (-55386287 / 625 : ℝ) * x + (-1689807 / 125 : ℝ) * x
      ^ 2 +
        (-672 : ℝ) * x ^ 3) +
        √2 * (((425651146 / 3125 : ℝ) + (78484353 / 1250 : ℝ) * x + (1209508 / 125 : ℝ) * x ^ 2 +
          (504 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1954923635831 / 3125000 : ℝ) + (-4784471812 / 15625 : ℝ) * x +
        (-30290472 / 625 : ℝ) * x ^ 2 + (-61128 / 25 : ℝ) * x ^ 3) +
        √2 * (((691182769427 / 1562500 : ℝ) + (27145854147 / 125000 : ℝ) * x +
          (21750348 / 625 : ℝ) * x ^ 2 + (45846 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2796040845502013511 / 1562500000000000 : ℝ) +
        (824909596415135547 / 125000000000000 : ℝ) * x +
        (2665664779926447 / 625000000000 : ℝ) * x ^ 2 + (218376618399 / 312500000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2122975576648801 / 156250000000000 : ℝ) +
        (22106244643459661 / 125000000000000 : ℝ) * x +
        (517390434875349 / 3125000000000 : ℝ) * x ^ 2 + (509545442931 / 12500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3815539042812354048472807 / 9765625000000 : ℝ) +
      (17745780537308970772187 / 48828125000 : ℝ) * x +
      (214785769741840245291 / 1562500000 : ℝ) * x ^ 2 +
      (52923928022445312 / 1953125 : ℝ) * x ^ 3 + (229238136720366 / 78125 : ℝ) * x ^ 4 +
      (2578804537536 / 15625 : ℝ) * x ^ 5 + (2341256184 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((674498341025282301411163 / 2441406250000 : ℝ) +
        (50192593877527533046259 / 195312500000 : ℝ) * x +
        (4746116749404418668 / 48828125 : ℝ) * x ^ 2 +
        (74844207878239917 / 3906250 : ℝ) * x ^ 3 + (162081252166626 / 78125 : ℝ) * x ^ 4 +
        (1822751271288 / 15625 : ℝ) * x ^ 5 + (1652651424 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((238697921830398145991671 / 2441406250000 : ℝ) +
      (8893363068245676681231 / 97656250000 : ℝ) * x +
      (539733641307172585319 / 15625000000 : ℝ) * x ^ 2 +
      (13372280411054418 / 1953125 : ℝ) * x ^ 3 + (584855219259111 / 781250 : ℝ) * x ^ 4 +
      (668112791184 / 15625 : ℝ) * x ^ 5 + (619744284 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2951116196349717801133557603 / 122070312500000000000000 : ℝ) +
          (3757830254657643244313893179 / 9765625000000000000000 : ℝ) * x +
          (407859823737469481193627 / 610351562500000000 : ℝ) * x ^ 2 +
          (108109894784484755723877 / 195312500000000000 : ℝ) * x ^ 3 +
          (515792469768779871753 / 1953125000000000 : ℝ) * x ^ 4 +
          (6531055219523181591 / 97656250000000 : ℝ) * x ^ 5 +
          (6334572332156517 / 976562500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 +
          x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-115147209 / 125 : ℝ) * X ^ 2 + (-2231395449 / 6250 : ℝ) * X * Y +
      (-6571167 / 125 : ℝ) * Y ^ 2 + (-325922709 / 625 : ℝ) * x * X ^ 2 +
      (-6171595449 / 31250 : ℝ) * x * X * Y + (-16854867 / 625 : ℝ) * x * Y ^ 2 +
      (-2406204 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-936072 / 25 : ℝ) * x ^ 2 * X * Y +
      (-621348 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-5760 : ℝ) * x ^ 3 * X ^ 2 +
      (-61128 / 25 : ℝ) * x ^ 3 * X * Y + (-336 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4333486251 / 62500 : ℝ) + (-34561467 / 1250 : ℝ) * x + (-3544956 / 125 : ℝ) *
      t +
        (-129957 / 50 : ℝ) * x ^ 2 + (-3544956 / 625 : ℝ) * x * t + (-1772478 / 625 : ℝ) * t ^ 2) +
        √2 * (((38382403 / 500 : ℝ) + (108640903 / 2500 : ℝ) * x + (113037403 / 2500 : ℝ) * t +
          (200517 / 25 : ℝ) * x ^ 2 + (439137 / 25 : ℝ) * x * t + (44793 / 5 : ℝ) * t ^ 2 +
          (480 : ℝ) * x ^ 3 + (41862 / 25 : ℝ) * x ^ 2 * t + (44793 / 25 : ℝ) * x * t ^ 2 +
          (14931 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-15732063 / 3125 : ℝ) + (-2463041 / 1250 : ℝ) * x + (-245408 / 125 : ℝ) * t +
        (-49679 / 250 : ℝ) * x ^ 2 + (-245408 / 625 : ℝ) * x * t + (-122704 / 625 : ℝ) * t ^ 2) +
        √2 * (((2190389 / 500 : ℝ) + (5618289 / 2500 : ℝ) * x + (5587389 / 2500 : ℝ) * t +
          (51779 / 125 : ℝ) * x ^ 2 + (102219 / 125 : ℝ) * x * t + (10191 / 25 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (10294 / 125 : ℝ) * x ^ 2 * t + (10191 / 125 : ℝ) * x * t ^ 2 +
          (3397 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-96692201259 / 6250000 : ℝ) + (-15443813 / 2500 : ℝ) * x + (-310039 / 50 : ℝ)
      * t +
        (-382704 / 625 : ℝ) * x ^ 2 + (-310039 / 250 : ℝ) * x * t + (-310039 / 500 : ℝ) * t ^ 2) +
        √2 * (((743798483 / 50000 : ℝ) + (2057198483 / 250000 : ℝ) * x +
          (2074298483 / 250000 : ℝ) * t + (39003 / 25 : ℝ) * x ^ 2 + (79488 / 25 : ℝ) * x * t +
          (7983 / 5 : ℝ) * t ^ 2 + (2547 / 25 : ℝ) * x ^ 3 + (7869 / 25 : ℝ) * x ^ 2 * t +
          (7983 / 25 : ℝ) * x * t ^ 2 + (2661 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1961302487095097511 / 50000000000000 : ℝ) +
        (8451850445072362011 / 250000000000000 : ℝ) * x +
        (8895990837768332511 / 250000000000000 : ℝ) * t +
        (21859536088574529 / 2500000000000 : ℝ) * x ^ 2 +
        (47923526113847469 / 2500000000000 : ℝ) * x * t +
        (4916704409923941 / 500000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (2960090407396647 / 1250000000000 : ℝ) * x ^ 2 * t +
        (6334686809923941 / 2500000000000 : ℝ) * x * t ^ 2 +
        (2111562269974647 / 2500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((58054775066606193 / 50000000000000 : ℝ) +
        (301937850111418493 / 250000000000000 : ℝ) * x +
        (299360130203695193 / 250000000000000 : ℝ) * t +
        (4838706404595623 / 12500000000000 : ℝ) * x ^ 2 +
        (9547789613189903 / 12500000000000 : ℝ) * x * t +
        (950409041411267 / 2500000000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (727895720551839 / 6250000000000 : ℝ) * x ^ 2 * t +
        (1441225041411267 / 12500000000000 : ℝ) * x * t ^ 2 +
        (480408347137089 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((13269546143217473633669 / 39062500000000 : ℝ) +
      (5012537248907664621 / 15625000000 : ℝ) * x + (1039384016058273891 / 3125000000 : ℝ) * t +
      (782294616122486467 / 6250000000 : ℝ) * x ^ 2 +
      (4149724840309323891 / 15625000000 : ℝ) * x * t +
      (4263227720335773891 / 31250000000 : ℝ) * t ^ 2 + (10231627600563 / 390625 : ℝ) * x ^ 3 +
      (133345707223581 / 1562500 : ℝ) * x ^ 2 * t + (279825472256121 / 3125000 : ℝ) * x * t ^ 2 +
      (1902177561711 / 62500 : ℝ) * t ^ 3 + (493128748571 / 156250 : ℝ) * x ^ 4 +
      (5498805431928 / 390625 : ℝ) * x ^ 3 * t + (35350841202411 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
      (4900755873711 / 312500 : ℝ) * x * t ^ 3 + (4965377961711 / 1250000 : ℝ) * t ^ 4 +
      (131900436 / 625 : ℝ) * x ^ 5 + (3803193132 / 3125 : ℝ) * x ^ 4 * t +
      (1669022316 / 625 : ℝ) * x ^ 3 * t ^ 2 + (8844950064 / 3125 : ℝ) * x ^ 2 * t ^ 3 +
      (4562489556 / 3125 : ℝ) * x * t ^ 4 + (183792024 / 625 : ℝ) * t ^ 5 +
      (3825582 / 625 : ℝ) * x ^ 6 + (27848628 / 625 : ℝ) * x ^ 5 * t +
      (394124226 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (569558688 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
      (448709712 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (183792024 / 3125 : ℝ) * x * t ^ 5 +
      (30632004 / 3125 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((35924028673572204903 / 156250000000 : ℝ) +
        (162945447213602617403 / 781250000000 : ℝ) * x +
        (169000216320284579903 / 781250000000 : ℝ) * t +
        (23545836330093333 / 312500000 : ℝ) * x ^ 2 +
        (50067764745976413 / 312500000 : ℝ) * x * t + (5141389562921097 / 62500000 : ℝ) * t ^ 2 +
        (212292110296409 / 15625000 : ℝ) * x ^ 3 +
        (6955949670972789 / 156250000 : ℝ) * x ^ 2 * t +
        (14620670053511097 / 312500000 : ℝ) * x * t ^ 2 +
        (4959731619973699 / 312500000 : ℝ) * t ^ 3 + (38160348471 / 31250 : ℝ) * x ^ 4 +
        (861241243341 / 156250 : ℝ) * x ^ 3 * t + (695865423087 / 78125 : ℝ) * x ^ 2 * t ^ 2 +
        (965163036153 / 156250 : ℝ) * x * t ^ 3 + (9737805297 / 6250 : ℝ) * t ^ 4 +
        (677999574 / 15625 : ℝ) * x ^ 5 + (3998622123 / 15625 : ℝ) * x ^ 4 * t +
        (88760559423 / 156250 : ℝ) * x ^ 3 * t ^ 2 + (94505555121 / 156250 : ℝ) * x ^ 2 * t ^ 3 +
        (9737805297 / 31250 : ℝ) * x * t ^ 4 + (9737805297 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((287487749934568711 / 2500000000 : ℝ) + (737905246363368711 /
          6250000000 : ℝ) * x +
      (767406437233068711 / 6250000000 : ℝ) * t +
      (3154110681549268711 / 62500000000 : ℝ) * x ^ 2 +
      (3353490099687668711 / 31250000000 : ℝ) * x * t +
      (3452881286427068711 / 62500000000 : ℝ) * t ^ 2 + (18080098673283 / 1562500 : ℝ) * x ^ 3 +
      (29486816303263 / 781250 : ℝ) * x ^ 2 * t + (61951393704213 / 1562500 : ℝ) * x * t ^ 2 +
      (2108537524597 / 156250 : ℝ) * t ^ 3 + (4710120166799 / 3125000 : ℝ) * x ^ 4 +
      (2626570246599 / 390625 : ℝ) * x ^ 3 * t + (4222846701848 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (5856760414597 / 781250 : ℝ) * x * t ^ 3 + (5937538024597 / 3125000 : ℝ) * t ^ 4 +
      (65950218 / 625 : ℝ) * x ^ 5 + (1901596566 / 3125 : ℝ) * x ^ 4 * t +
      (834511158 / 625 : ℝ) * x ^ 3 * t ^ 2 + (4422475032 / 3125 : ℝ) * x ^ 2 * t ^ 3 +
      (2281244778 / 3125 : ℝ) * x * t ^ 4 + (91896012 / 625 : ℝ) * t ^ 5 +
      (1912791 / 625 : ℝ) * x ^ 6 + (13924314 / 625 : ℝ) * x ^ 5 * t +
      (197062113 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (284779344 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
      (224354856 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (91896012 / 3125 : ℝ) * x * t ^ 5 +
      (15316002 / 3125 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((113696800368804023932653382543 / 7812500000000000000000 : ℝ) +
          (1009360053391601434940559295043 / 39062500000000000000000 : ℝ) * x +
          (1042180302463410097499830757543 / 39062500000000000000000 : ℝ) * t +
          (290794486526330264509119373 / 15625000000000000000 : ℝ) * x ^ 2 +
          (609399243218769950990792853 / 15625000000000000000 : ℝ) * x * t +
          (62771629565477601738623457 / 3125000000000000000 : ℝ) * t ^ 2 +
          (5451936122753377519425329 / 781250000000000000 : ℝ) * x ^ 3 +
          (174868617921784159413296109 / 7812500000000000000 : ℝ) * x ^ 2 * t +
          (365289867242679314238413457 / 15625000000000000000 : ℝ) * x * t ^ 2 +
          (124838404291163338765207819 / 15625000000000000000 : ℝ) * t ^ 3 +
          (2232943368068245193951 / 1562500000000000 : ℝ) * x ^ 4 +
          (49077156297867196844421 / 7812500000000000 : ℝ) * x ^ 3 * t +
          (39171987059980891666647 / 3906250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (54271564061003456963793 / 7812500000000000 : ℝ) * x * t ^ 3 +
          (552777674486089803657 / 312500000000000 : ℝ) * t ^ 4 +
          (58466867679033439347 / 390625000000000 : ℝ) * x ^ 5 +
          (668053001141034573363 / 781250000000000 : ℝ) * x ^ 4 * t +
          (14586459602977874634663 / 7812500000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (15429823271381556902601 / 7812500000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1592677962058339803657 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1608833484058339803657 / 7812500000000000 : ℝ) * t ^ 5 + (3825582 / 625 : ℝ) * x ^ 6 +
          (27848628 / 625 : ℝ) * x ^ 5 * t + (394124226 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
          (569558688 / 3125 : ℝ) * x ^ 3 * t ^ 3 + (448709712 / 3125 : ℝ) * x ^ 2 * t ^ 4 +
          (183792024 / 3125 : ℝ) * x * t ^ 5 + (30632004 / 3125 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-95156998359 / 31250 : ℝ) + (-898522314 / 625 : ℝ) * x +
        (-129300246 / 625 : ℝ) * x ^ 2 + (-217656 / 25 : ℝ) * x ^ 3) +
        √2 * (((33662850403 / 15625 : ℝ) + (1275306771 / 1250 : ℝ) * x +
          (92813964 / 625 : ℝ) * x ^ 2 + (163242 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-601919164 / 3125 : ℝ) + (-55829702 / 625 : ℝ) * x + (-8599518 / 625 : ℝ) * x
      ^ 2 +
        (-86472 / 125 : ℝ) * x ^ 3) +
        √2 * (((425651146 / 3125 : ℝ) + (79116773 / 1250 : ℝ) * x + (6157132 / 625 : ℝ) * x ^ 2 +
          (64854 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1954923635831 / 3125000 : ℝ) + (-9461642249 / 31250 : ℝ) * x +
        (-59038533 / 1250 : ℝ) * x ^ 2 + (-58392 / 25 : ℝ) * x ^ 3) +
        √2 * (((691182769427 / 1562500 : ℝ) + (26836917147 / 125000 : ℝ) * x +
          (21184911 / 625 : ℝ) * x ^ 2 + (43794 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2796040845502013511 / 1562500000000000 : ℝ) +
        (651150373049180727 / 125000000000000 : ℝ) * x +
        (48963016653023367 / 15625000000000 : ℝ) * x ^ 2 +
        (660152517420177 / 1250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2122975576648801 / 156250000000000 : ℝ) +
        (22860938754863201 / 125000000000000 : ℝ) * x +
        (2699539492558071 / 15625000000000 : ℝ) * x ^ 2 +
        (262270318697199 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3815539042812354048472807 / 9765625000000 : ℝ) +
      (2080473069604236025164 / 6103515625 : ℝ) * x +
      (931949215048487557187 / 7812500000 : ℝ) * x ^ 2 +
      (207298634189326647 / 9765625 : ℝ) * x ^ 3 + (3097741351465011 / 1562500 : ℝ) * x ^ 4 +
      (6836943441744 / 78125 : ℝ) * x ^ 5 + (3767670288 / 3125 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((674498341025282301411163 / 2441406250000 : ℝ) +
        (47075679472874254990259 / 195312500000 : ℝ) * x +
        (164746127333581514733 / 1953125000 : ℝ) * x ^ 2 +
        (1172638837856217933 / 78125000 : ℝ) * x ^ 3 + (547575950147409 / 390625 : ℝ) * x ^ 4 +
        (4833182646702 / 78125 : ℝ) * x ^ 5 + (2659531968 / 3125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((238697921830398145991671 / 2441406250000 : ℝ) +
      (8338160467231883080231 / 97656250000 : ℝ) * x +
      (467874329164593364087 / 15625000000 : ℝ) * x ^ 2 +
      (209097137034195447 / 39062500 : ℝ) * x ^ 3 + (78822001148523 / 156250 : ℝ) * x ^ 4 +
      (1767149607636 / 78125 : ℝ) * x ^ 5 + (997324488 / 3125 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2951116196349717801133557603 / 122070312500000000000000 : ℝ) +
          (3692927150603884266370557179 / 9765625000000000000000 : ℝ) * x +
          (54806869424237103880772773 / 97656250000000000000 : ℝ) * x ^ 2 +
          (1366262241400536921491973 / 3906250000000000000 : ℝ) * x ^ 3 +
          (2300136733609099156329 / 19531250000000000 : ℝ) * x ^ 4 +
          (44774832959190543231 / 1953125000000000 : ℝ) * x ^ 5 +
          (5096960368146747 / 2441406250000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-115147209 / 125 : ℝ) * X ^ 2 + (-2231395449 / 6250 : ℝ) * X * Y +
      (-6571167 / 125 : ℝ) * Y ^ 2 + (-303940209 / 625 : ℝ) * x * X ^ 2 +
      (-6086095449 / 31250 : ℝ) * x * X * Y + (-17009367 / 625 : ℝ) * x * Y ^ 2 +
      (-2054484 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-908712 / 25 : ℝ) * x ^ 2 * X * Y +
      (-633708 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-108828 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-58392 / 25 : ℝ) * x ^ 3 * X * Y + (-43236 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4333486251 / 62500 : ℝ) + (-16540656 / 625 : ℝ) * x + (-3544956 / 125 : ℝ) * t +
        (-1476447 / 625 : ℝ) * x ^ 2 + (-3544956 / 625 : ℝ) * x * t +
        (-1772478 / 625 : ℝ) * t ^ 2) +
        √2 * (((38382403 / 500 : ℝ) + (101313403 / 2500 : ℝ) * x + (113037403 / 2500 : ℝ) * t +
          (171207 / 25 : ℝ) * x ^ 2 + (424482 / 25 : ℝ) * x * t + (44793 / 5 : ℝ) * t ^ 2 +
          (9069 / 25 : ℝ) * x ^ 3 + (38931 / 25 : ℝ) * x ^ 2 * t + (44793 / 25 : ℝ) * x * t ^ 2 +
          (14931 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-15732063 / 3125 : ℝ) + (-1238988 / 625 : ℝ) * x + (-245408 / 125 : ℝ) * t +
        (-125691 / 625 : ℝ) * x ^ 2 + (-245408 / 625 : ℝ) * x * t + (-122704 / 625 : ℝ) * t ^ 2) +
        √2 * (((2190389 / 500 : ℝ) + (5669789 / 2500 : ℝ) * x + (5587389 / 2500 : ℝ) * t +
          (52809 / 125 : ℝ) * x ^ 2 + (102734 / 125 : ℝ) * x * t + (10191 / 25 : ℝ) * t ^ 2 +
          (3603 / 125 : ℝ) * x ^ 3 + (10397 / 125 : ℝ) * x ^ 2 * t +
          (10191 / 125 : ℝ) * x * t ^ 2 + (3397 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-96692201259 / 6250000 : ℝ) + (-7673459 / 1250 : ℝ) * x + (-310039 / 50 : ℝ) *
      t +
        (-1511437 / 2500 : ℝ) * x ^ 2 + (-310039 / 250 : ℝ) * x * t +
        (-310039 / 500 : ℝ) * t ^ 2) +
        √2 * (((743798483 / 50000 : ℝ) + (2028698483 / 250000 : ℝ) * x +
          (2074298483 / 250000 : ℝ) * t + (37863 / 25 : ℝ) * x ^ 2 + (78918 / 25 : ℝ) * x * t +
          (7983 / 5 : ℝ) * t ^ 2 + (2433 / 25 : ℝ) * x ^ 3 + (1551 / 5 : ℝ) * x ^ 2 * t +
          (7983 / 25 : ℝ) * x * t ^ 2 + (2661 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1961302487095097511 / 50000000000000 : ℝ) +
        (7711616457245744511 / 250000000000000 : ℝ) * x +
        (8895990837768332511 / 250000000000000 : ℝ) * t +
        (18306538137268059 / 2500000000000 : ℝ) * x ^ 2 +
        (22925498069097117 / 1250000000000 : ℝ) * x * t +
        (4916704409923941 / 500000000000 : ℝ) * t ^ 2 +
        (1282550279713353 / 2500000000000 : ℝ) * x ^ 3 +
        (5505674819662647 / 2500000000000 : ℝ) * x ^ 2 * t +
        (6334686809923941 / 2500000000000 : ℝ) * x * t ^ 2 +
        (2111562269974647 / 2500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((58054775066606193 / 50000000000000 : ℝ) +
        (306234049957623993 / 250000000000000 : ℝ) * x +
        (299360130203695193 / 250000000000000 : ℝ) * t +
        (4954500401519733 / 12500000000000 : ℝ) * x ^ 2 +
        (4810310805825979 / 6250000000000 : ℝ) * x * t +
        (950409041411267 / 2500000000000 : ℝ) * t ^ 2 +
        (509541146521911 / 12500000000000 : ℝ) * x ^ 3 +
        (1470357840796089 / 12500000000000 : ℝ) * x ^ 2 * t +
        (1441225041411267 / 12500000000000 : ℝ) * x * t ^ 2 +
        (480408347137089 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((13269546143217473633669 / 39062500000000 : ℝ) +
      (4705232529934823231 / 15625000000 : ℝ) * x + (1039384016058273891 / 3125000000 : ℝ) * t +
      (3399043307993820779 / 31250000000 : ℝ) * x ^ 2 +
      (3960553373598573891 / 15625000000 : ℝ) * x * t +
      (4263227720335773891 / 31250000000 : ℝ) * t ^ 2 + (32093100394741 / 1562500 : ℝ) * x ^ 3 +
      (120191894405151 / 1562500 : ℝ) * x ^ 2 * t + (135328434460953 / 1562500 : ℝ) * x * t ^ 2 +
      (1902177561711 / 62500 : ℝ) * t ^ 3 + (13319579557067 / 6250000 : ℝ) * x ^ 4 +
      (18410205850869 / 1562500 : ℝ) * x ^ 3 * t +
      (65596501307979 / 3125000 : ℝ) * x ^ 2 * t ^ 2 + (4793052393711 / 312500 : ℝ) * x * t ^ 3 +
      (4965377961711 / 1250000 : ℝ) * t ^ 4 + (349153704 / 3125 : ℝ) * x ^ 5 +
      (576279624 / 625 : ℝ) * x ^ 4 * t + (7356702864 / 3125 : ℝ) * x ^ 3 * t ^ 2 +
      (8414136144 / 3125 : ℝ) * x ^ 2 * t ^ 3 + (4508637816 / 3125 : ℝ) * x * t ^ 4 +
      (183792024 / 625 : ℝ) * t ^ 5 + (6156324 / 3125 : ℝ) * x ^ 6 +
      (91759272 / 3125 : ℝ) * x ^ 5 * t + (13092036 / 125 : ℝ) * x ^ 4 * t ^ 2 +
      (526477296 / 3125 : ℝ) * x ^ 3 * t ^ 3 + (437939364 / 3125 : ℝ) * x ^ 2 * t ^ 4 +
      (183792024 / 3125 : ℝ) * x * t ^ 5 + (30632004 / 3125 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((35924028673572204903 / 156250000000 : ℝ) +
        (152854165369132679903 / 781250000000 : ℝ) * x +
        (169000216320284579903 / 781250000000 : ℝ) * t +
        (20448060871078143 / 312500000 : ℝ) * x ^ 2 +
        (23912106636959409 / 156250000 : ℝ) * x * t + (5141389562921097 / 62500000 : ℝ) * t ^ 2 +
        (3334691902206661 / 312500000 : ℝ) * x ^ 3 +
        (12592055404954059 / 312500000 : ℝ) * x ^ 2 * t +
        (14189795376161097 / 312500000 : ℝ) * x * t ^ 2 +
        (4959731619973699 / 312500000 : ℝ) * t ^ 3 + (129854005347 / 156250 : ℝ) * x ^ 4 +
        (364880367864 / 78125 : ℝ) * x ^ 3 * t + (652777955352 / 78125 : ℝ) * x ^ 2 * t ^ 2 +
        (475400273454 / 78125 : ℝ) * x * t ^ 3 + (9737805297 / 6250 : ℝ) * t ^ 4 +
        (3651562767 / 156250 : ℝ) * x ^ 5 + (31112792559 / 156250 : ℝ) * x ^ 4 * t +
        (40071532938 / 78125 : ℝ) * x ^ 3 * t ^ 2 + (45816528636 / 78125 : ℝ) * x ^ 2 * t ^ 3 +
        (9737805297 / 31250 : ℝ) * x * t ^ 4 + (9737805297 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((287487749934568711 / 2500000000 : ℝ) + (688736594913868711 /
          6250000000 : ℝ) * x +
      (767406437233068711 / 6250000000 : ℝ) * t +
      (2714380415352268711 / 62500000000 : ℝ) * x ^ 2 +
      (3187838121788668711 / 31250000000 : ℝ) * x * t +
      (3452881286427068711 / 62500000000 : ℝ) * t ^ 2 + (7014450852399 / 781250 : ℝ) * x ^ 3 +
      (26433557986773 / 781250 : ℝ) * x ^ 2 * t + (29888420157359 / 781250 : ℝ) * x * t ^ 2 +
      (2108537524597 / 156250 : ℝ) * t ^ 3 + (3158700941001 / 3125000 : ℝ) * x ^ 4 +
      (4380406012799 / 781250 : ℝ) * x ^ 3 * t + (15638611021993 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
      (5722131064597 / 781250 : ℝ) * x * t ^ 3 + (5937538024597 / 3125000 : ℝ) * t ^ 4 +
      (174576852 / 3125 : ℝ) * x ^ 5 + (288139812 / 625 : ℝ) * x ^ 4 * t +
      (3678351432 / 3125 : ℝ) * x ^ 3 * t ^ 2 + (4207068072 / 3125 : ℝ) * x ^ 2 * t ^ 3 +
      (2254318908 / 3125 : ℝ) * x * t ^ 4 + (91896012 / 625 : ℝ) * t ^ 5 +
      (3078162 / 3125 : ℝ) * x ^ 6 + (45879636 / 3125 : ℝ) * x ^ 5 * t +
      (6546018 / 125 : ℝ) * x ^ 4 * t ^ 2 + (263238648 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
      (218969682 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (91896012 / 3125 : ℝ) * x * t ^ 5 +
      (15316002 / 3125 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((113696800368804023932653382543 / 7812500000000000000000 : ℝ) +
          (954659638271920330675106857543 / 39062500000000000000000 : ℝ) * x +
          (1042180302463410097499830757543 / 39062500000000000000000 : ℝ) * t +
          (253625403584385063330746983 / 15625000000000000000 : ℝ) * x ^ 2 +
          (289435411246046586832528329 / 7812500000000000000 : ℝ) * x * t +
          (62771629565477601738623457 / 3125000000000000000 : ℝ) * t ^ 2 +
          (85132678224438968211249341 / 15625000000000000000 : ℝ) * x ^ 3 +
          (311526167455189336068464979 / 15625000000000000000 : ℝ) * x ^ 2 * t +
          (349914291191328144143063457 / 15625000000000000000 : ℝ) * x * t ^ 2 +
          (124838404291163338765207819 / 15625000000000000000 : ℝ) * t ^ 3 +
          (7467409671779128097707 / 7812500000000000 : ℝ) * x ^ 4 +
          (2528072047899860554023 / 488281250000000 : ℝ) * x ^ 3 * t +
          (4479656843862440582139 / 488281250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (13148639603748562823487 / 1953125000000000 : ℝ) * x * t ^ 3 +
          (552777674486089803657 / 312500000000000 : ℝ) * t ^ 4 +
          (614679780551338004727 / 7812500000000000 : ℝ) * x ^ 5 +
          (5003488639977332683479 / 7812500000000000 : ℝ) * x ^ 4 * t +
          (3181196656343087808189 / 1953125000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (1819488092772464471079 / 976562500000000 : ℝ) * x ^ 2 * t ^ 3 +
          (1565752092058339803657 / 1562500000000000 : ℝ) * x * t ^ 4 +
          (1608833484058339803657 / 7812500000000000 : ℝ) * t ^ 5 +
          (6156324 / 3125 : ℝ) * x ^ 6 + (91759272 / 3125 : ℝ) * x ^ 5 * t +
          (13092036 / 125 : ℝ) * x ^ 4 * t ^ 2 + (526477296 / 3125 : ℝ) * x ^ 3 * t ^ 3 +
          (437939364 / 3125 : ℝ) * x ^ 2 * t ^ 4 + (183792024 / 3125 : ℝ) * x * t ^ 5 +
          (30632004 / 3125 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51 / 100) (19 / 20) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid1Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid1_OS_O1 hx ht,
      fun _ ht => mixedGrid1_OS_O4 hx ht, mixedGrid1_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid1_OElo_O1 hx ht,
      fun _ ht => mixedGrid1_OElo_O4 hx ht, mixedGrid1_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid1_OEhi_O1 hx ht,
      fun _ ht => mixedGrid1_OEhi_O4 hx ht, mixedGrid1_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid1_OOlo_O6 hx ht,
      fun _ ht => mixedGrid1_OOlo_O4 hx ht, mixedGrid1_OOlo_O3 hx, mixedGrid1_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid1_OOhi_O6 hx ht,
      fun _ ht => mixedGrid1_OOhi_O4 hx ht, mixedGrid1_OOhi_O3 hx, mixedGrid1_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid1_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51 / 100) (19 / 20) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid1Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid1_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid1_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid1_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid1_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid1_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid1_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid1_iso_sig :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (968 / 1275 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 /
          10000 : ℝ) (-1) ((51 / 100) + 1) +
      (254799 / 188750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20)
          (-12699 / 10000 : ℝ) 1 ((51 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (968 / 1275 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 /
          10000 : ℝ) (-1) ((51 / 100) + 1) +
      (254799 / 188750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20)
          (-12699 / 10000 : ℝ) 1 ((51 / 100) + 2) =
      ((-415591500819722752381 / 601640625000000 : ℝ)) +
      √2 * (((293979882078943017721 / 601640625000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4947170390474097001 / 30082031250000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((15883548025177427445344875877 / 60164062500000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid1_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) (-1) ((51 / 100) + 3 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) (-1) ((51 / 100) +
      3 + t) =
      ((-46009839253 / 62500000 : ℝ) + (-121396509 / 312500 : ℝ) * t +
      (-345859 / 6250 : ℝ) * t ^ 2) +
      √2 * (((6906809169 / 12500000 : ℝ) + (105311853 / 312500 : ℝ) * t +
        (959283 / 12500 : ℝ) * t ^ 2 + (911 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((56573534890126937053 / 1250000000000000000 : ℝ) +
      (2753694179091577161 / 31250000000000000 : ℝ) * t +
      (66491302875098071 / 1250000000000000 : ℝ) * t ^ 2 +
      (128834855531907 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 +
      t) =
      ((-3153380731827 / 62500000 : ℝ) + (-6974169741 / 312500 : ℝ) * t +
      (-15463791 / 6250 : ℝ) * t ^ 2) +
      √2 * (((558973591143 / 12500000 : ℝ) + (8418374687 / 312500 : ℝ) * t +
        (70774077 / 12500 : ℝ) * t ^ 2 + (52309 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((15983188723569391008891 / 1250000000000000000 : ℝ) +
      (493120991446770372819 / 31250000000000000 : ℝ) * t +
      (6916207755761868249 / 1250000000000000 : ℝ) * t ^ 2 +
      (7397609723401233 / 12500000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid1_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-34903526313 / 500000 : ℝ) + (-87737661 / 3125 : ℝ) * t + (-1772478 / 625 : ℝ)
      * t ^ 2) +
        √2 * (((1978465401 / 25000 : ℝ) + (226276727 / 5000 : ℝ) * t + (4434507 / 500 : ℝ) * t ^ 2 +
          (14931 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-491759643 / 100000 : ℝ) + (-6073848 / 3125 : ℝ) * t + (-122704 / 625 : ℝ) * t
      ^ 2) +
        √2 * (((211881483 / 50000 : ℝ) + (54696167 / 25000 : ℝ) * t + (1008909 / 2500 : ℝ) * t ^ 2 +
          (3397 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-47574591367 / 3125000 : ℝ) + (-30693861 / 5000 : ℝ) * t + (-310039 / 500 : ℝ)
      * t ^ 2) +
        √2 * (((36611197821 / 2500000 : ℝ) + (255455401 / 31250 : ℝ) * t +
          (790317 / 500 : ℝ) * t ^ 2 + (2661 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((105279628712400056037 / 2500000000000000 : ℝ) +
        (17962335857209396299 / 500000000000000 : ℝ) * t +
        (485335754182470159 / 50000000000000 : ℝ) * t ^ 2 +
        (2111562269974647 / 2500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((5376584537366859471 / 5000000000000000 : ℝ) +
        (2876127718105443579 / 2500000000000000 : ℝ) * t +
        (93599679099715433 / 250000000000000 : ℝ) * t ^ 2 +
        (480408347137089 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((55205542735061375548301 / 156250000000000 : ℝ) +
      (26392327857312202071 / 78125000000 : ℝ) * t +
      (2132565688419088533 / 15625000000 : ℝ) * t ^ 2 + (188687827748277 / 6250000 : ℝ) * t ^ 3 +
      (4908180366063 / 1250000 : ℝ) * t ^ 4 + (4548852594 / 15625 : ℝ) * t ^ 5 +
      (30632004 / 3125 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((3735889715565647135397 / 15625000000000 : ℝ) +
        (171383874561421826453 / 781250000000 : ℝ) * t +
        (64120734069300711 / 781250000 : ℝ) * t ^ 2 + (1227124702644601 / 78125000 : ℝ) * t ^ 3 +
        (964042724403 / 625000 : ℝ) * t ^ 4 + (9737805297 / 156250 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((755621110251953266959 / 6250000000000 : ℝ) +
      (19608410915605304991 / 156250000000 : ℝ) * t +
      (865844601940114759 / 15625000000 : ℝ) * t ^ 2 + (209210526358713 / 15625000 : ℝ) * t ^ 3 +
      (5866041030037 / 3125000 : ℝ) * t ^ 4 + (2274426297 / 15625 : ℝ) * t ^ 5 +
      (15316002 / 3125 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((11860418509861939136513321721757 / 781250000000000000000000 : ℝ) +
          (1077493939756329970200837518093 / 39062500000000000000000 : ℝ) * t +
          (797393633519401717561157391 / 39062500000000000000 : ℝ) * t ^ 2 +
          (31159072482097155635814481 / 3906250000000000000 : ℝ) * t ^ 3 +
          (54536394373350640562043 / 31250000000000000 : ℝ) * t ^ 4 +
          (1585859481058339803657 / 7812500000000000 : ℝ) * t ^ 5 +
          (30632004 / 3125 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 /
          400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ)
          1 (51 / 100) +
      (968 / 1275 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 /
          10000 : ℝ) (-1) ((51 / 100) + 1) +
      (254799 / 188750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20)
          (-12699 / 10000 : ℝ) 1 ((51 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-82819823162434273220503 / 48883300781250000 : ℝ)) +
        √2 * (((2108297801425619940377353 / 1759798828125000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-4313646106799 / 70200000 : ℝ)) +
        √2 * (((1525182541897 / 35100000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-402543078033391 / 2193750000 : ℝ)) +
        √2 * (((1138606492669613 / 8775000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((17427612464072278140181145785571639505051266893 /
          439949707031250000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((3077290164129500404024220457846373 / 975000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((669379119720693550172041738280780081 / 4751456835937500000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((4102128458813448979178932347468479933 / 41179292578125000000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1450375516403100852138921940608925969 / 41179292578125000000000000 :
          ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((2268915249426740883383424608394225065851170812420221 /
            29239734375000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid1Alpha (51 / 100) (19 / 20) (-779 /
          400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 / 10000 : ℝ)
          1 (51 / 100) +
      (968 / 1275 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20) (-12699 /
          10000 : ℝ) (-1) ((51 / 100) + 1) +
      (254799 / 188750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid1Alpha (51 / 100) (19 / 20)
          (-12699 / 10000 : ℝ) 1 ((51 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22
          := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid1Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-12406935149080352145631 / 29329980468750000 : ℝ) * X ^ 2 +
      (-6619359183683 / 73125000 : ℝ) * X * Y + (-8849242381 / 585000 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid1_casimir_sigma : casimir3d (51 / 100) 0 = (-12699 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid1_casimir_eps : casimir3d (19 / 20) 0 = (-779 / 400 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid1_b2_eps : casimir3d_b2 (19 / 20) 0 = (703 / 702 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid1_b1_sigma : rpB1 (51 / 100) 0 ((19 / 20) - (51 / 100)) = (968 / 1275 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid1_b2_sigma : rpB2Scalar (51 / 100) ((19 / 20) - (51 / 100)) = (254799 / 188750 :
    ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid1_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid1Alpha (51 / 100) (19 / 20) := by
  unfold mixedSigmaLead
  rw [mixedGrid1_casimir_sigma, mixedGrid1_b1_sigma, mixedGrid1_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid1_iso_sig

theorem mixedGrid1_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((51 / 100) : ℝ) - (19 /
    20)) :=
  mixedGrid_kappa_p8 (by norm_num)

theorem mixedGrid1_isolated_nonneg (S : MixedCorrelator3DSolution (51 / 100) (19 / 20)) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid1Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid1Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid1Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid1_kappa_le mixedGrid1_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid1_casimir_sigma, mixedGrid1_casimir_eps, mixedGrid1_b2_eps, mixedGrid1_b1_sigma,
        mixedGrid1_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid1_iso_core X Y
  · rw [mixedGrid1_casimir_eps]; exact mixedGrid1_iso_etail ht X Y
  · rw [mixedGrid1_casimir_sigma]; exact mixedGrid1_iso_sm ht
  · rw [mixedGrid1_casimir_sigma]; exact mixedGrid1_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(51/100, 19/20)``. -/
theorem mixedGrid1_excludes (S : MixedCorrelator3DSolution (51 / 100) (19 / 20)) : False :=
  S.exclusion mixedGrid1Alpha mixedGrid1Alpha_identity_pos (mixedGrid1_isolated_nonneg S)
    (fun i x y => mixedGrid1_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid1_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid1_excludes_exact (S : MixedCorrelator3DSolutionExact (51 / 100) (19 / 20)) :
    False :=
  mixedGrid1_excludes S.toSolution

end MixedGrid1

/-! ### Grid point 2: `(Δ_σ, Δ_ε) = (51815/100000, 19/20)` -/

section MixedGrid2

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(51815/100000, 19/20)``. -/
def mixedGrid2Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 30, -66 / 5]
  | ⟨1, _⟩ => ![30, 7 / 4, 1 / 10]
  | ⟨2, _⟩ => ![777 / 50, 609 / 50, -9 / 100]
  | ⟨3, _⟩ => ![1303 / 50, 1249 / 100, -11 / 50]
  | ⟨4, _⟩ => ![53 / 10, 47 / 50, -13 / 10]

theorem mixedGrid2Alpha_identity :
    mixedPair mixedGrid2Alpha (mixedIdentityVec (51815 / 100000) (19 / 20)) = (2792077233397 /
        100000000000000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid2Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid2Alpha_identity_pos : 0 < mixedPair mixedGrid2Alpha (mixedIdentityVec (51815 /
    100000) (19 / 20)) := by
  rw [mixedGrid2Alpha_identity]; norm_num

theorem mixedGrid2_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) =
      ((-95476892230388323 / 200000000000000 : ℝ) + (-13298853 / 50000 : ℝ) * x +
      (-36159711 / 125000 : ℝ) * t + (-5055759 / 125000 : ℝ) * x ^ 2 +
      (-12053237 / 125000 : ℝ) * x * t + (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((3477274983831 / 10000000000 : ℝ) + (2145491661277 / 10000000000 : ℝ) * x +
        (2239091661277 / 10000000000 : ℝ) * t + (1194 / 25 : ℝ) * x ^ 2 +
        (2622 / 25 : ℝ) * x * t + (54 : ℝ) * t ^ 2 + (124 / 25 : ℝ) * x ^ 3 +
        (424 / 25 : ℝ) * x ^ 2 * t + (18 : ℝ) * x * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((14376483070430651003947 / 1000000000000000000000 : ℝ) +
      (37441280532967555334649 / 1000000000000000000000 : ℝ) * x +
      (27377691476750755334649 / 1000000000000000000000 : ℝ) * t +
      (33870959673489 / 1250000000000 : ℝ) * x ^ 2 +
      (64871028026707 / 1250000000000 : ℝ) * x * t + (1407729218399 / 50000000000 : ℝ) * t ^ 2 +
      (4384062043347 / 625000000000 : ℝ) * x ^ 3 +
      (7495331880561 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 50000000000 : ℝ) * x * t ^ 2 + (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-11803140147748865153 / 200000000000000 : ℝ) + (-5886823031 / 250000 : ℝ) * x +
      (-589531379 / 25000 : ℝ) * t + (-293350563 / 125000 : ℝ) * x ^ 2 +
      (-589531379 / 125000 : ℝ) * x * t + (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((112322384280823 / 2000000000 : ℝ) + (310550384280823 / 10000000000 : ℝ) * x +
        (310922384280823 / 10000000000 : ℝ) * t + (148454 / 25 : ℝ) * x ^ 2 +
        (297714 / 25 : ℝ) * x * t + (5958 : ℝ) * t ^ 2 + (9868 / 25 : ℝ) * x ^ 3 +
        (29728 / 25 : ℝ) * x ^ 2 * t + (5958 / 5 : ℝ) * x * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4081643773018613377543051 / 200000000000000000000 : ℝ) +
      (20371164400915514530543051 / 1000000000000000000000 : ℝ) * x +
      (20389810109435678530543051 / 1000000000000000000000 : ℝ) * t +
      (7563777379403799 / 1250000000000 : ℝ) * x ^ 2 +
      (15156245035371109 / 1250000000000 : ℝ) * x * t +
      (303387944430023 / 50000000000 : ℝ) * t ^ 2 +
      (348886485836679 / 625000000000 : ℝ) * x ^ 3 +
      (131380439944173 / 78125000000 : ℝ) * x ^ 2 * t +
      (421294220230023 / 250000000000 : ℝ) * x * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) 1 (3 + x +
          0 + 2) =
      ((-237242121641127386377 / 100000000000000 : ℝ) +
      (-1449674598052469 / 1250000000 : ℝ) * x + (-11547395067 / 62500 : ℝ) * x ^ 2 +
      (-236832 / 25 : ℝ) * x ^ 3) +
      √2 * (((83877989526808715459 / 50000000000000 : ℝ) + (4112537385967407 / 5000000000 : ℝ) * x +
        (4145946689 / 31250 : ℝ) * x ^ 2 + (177624 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336967152842469 / 500000000 : ℝ) + (-931651152842469 / 2500000000 : ℝ)
        * x +
      (-1781448 / 25 : ℝ) * x ^ 2 + (-118416 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((32955257801091833607967783 / 5000000000000000000000000 : ℝ) +
      (1730775477889830218167459 / 500000000000000000000 : ℝ) * x +
      (8955650294679649293 / 3125000000000000 : ℝ) * x ^ 2 +
      (179578372530111 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x +
      t) =
      ((-86156641030388323 / 200000000000000 : ℝ) + (-13298853 / 50000 : ℝ) * x +
      (-36159711 / 125000 : ℝ) * t + (-5055759 / 125000 : ℝ) * x ^ 2 +
      (-12053237 / 125000 : ℝ) * x * t + (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((3290074983831 / 10000000000 : ℝ) + (2083091661277 / 10000000000 : ℝ) * x +
        (2176691661277 / 10000000000 : ℝ) * t + (1194 / 25 : ℝ) * x ^ 2 +
        (2622 / 25 : ℝ) * x * t + (54 : ℝ) * t ^ 2 + (124 / 25 : ℝ) * x ^ 3 +
        (424 / 25 : ℝ) * x ^ 2 * t + (18 : ℝ) * x * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((34503661182864251003947 / 1000000000000000000000 : ℝ) +
      (28616587903778755334649 / 1000000000000000000000 : ℝ) * x +
      (18552998847561955334649 / 1000000000000000000000 : ℝ) * t +
      (33870959673489 / 1250000000000 : ℝ) * x ^ 2 +
      (64871028026707 / 1250000000000 : ℝ) * x * t + (1407729218399 / 50000000000 : ℝ) * t ^ 2 +
      (4384062043347 / 625000000000 : ℝ) * x ^ 3 +
      (7495331880561 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 50000000000 : ℝ) * x * t ^ 2 + (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 +
      t) =
      ((-11789554933348865153 / 200000000000000 : ℝ) + (-5886823031 / 250000 : ℝ) * x +
      (-589531379 / 25000 : ℝ) * t + (-293350563 / 125000 : ℝ) * x ^ 2 +
      (-589531379 / 125000 : ℝ) * x * t + (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((112173584280823 / 2000000000 : ℝ) + (310401584280823 / 10000000000 : ℝ) * x +
        (310773584280823 / 10000000000 : ℝ) * t + (148454 / 25 : ℝ) * x ^ 2 +
        (297714 / 25 : ℝ) * x * t + (5958 : ℝ) * t ^ 2 + (9868 / 25 : ℝ) * x ^ 3 +
        (29728 / 25 : ℝ) * x ^ 2 * t + (5958 / 5 : ℝ) * x * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4074185489610547777543051 / 200000000000000000000 : ℝ) +
      (20350120903107448930543051 / 1000000000000000000000 : ℝ) * x +
      (20368766611627612930543051 / 1000000000000000000000 : ℝ) * t +
      (7563777379403799 / 1250000000000 : ℝ) * x ^ 2 +
      (15156245035371109 / 1250000000000 : ℝ) * x * t +
      (303387944430023 / 50000000000 : ℝ) * t ^ 2 +
      (348886485836679 / 625000000000 : ℝ) * x ^ 3 +
      (131380439944173 / 78125000000 : ℝ) * x ^ 2 * t +
      (421294220230023 / 250000000000 : ℝ) * x * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^
          2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) =
      ((-236941294711527386377 / 100000000000000 : ℝ) +
      (-1449228198052469 / 1250000000 : ℝ) * x + (-11547395067 / 62500 : ℝ) * x ^ 2 +
      (-236832 / 25 : ℝ) * x ^ 3) +
      √2 * (((83771761883608715459 / 50000000000000 : ℝ) + (4111198185967407 / 5000000000 : ℝ) * x +
        (4145946689 / 31250 : ℝ) * x ^ 2 + (177624 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336520752842469 / 500000000 : ℝ) + (-931204752842469 / 2500000000 : ℝ)
        * x +
      (-1781448 / 25 : ℝ) * x ^ 2 + (-118416 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((51444366596961195207967783 / 5000000000000000000000000 : ℝ) +
      (1719943997617239818167459 / 500000000000000000000 : ℝ) * x +
      (8955650294679649293 / 3125000000000000 : ℝ) * x ^ 2 +
      (179578372530111 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 +
      x + t) =
      ((-86156641030388323 / 200000000000000 : ℝ) + (-5678567 / 25000 : ℝ) * x +
      (-36159711 / 125000 : ℝ) * t + (-8169799 / 250000 : ℝ) * x ^ 2 +
      (-12053237 / 125000 : ℝ) * x * t + (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((3290074983831 / 10000000000 : ℝ) + (1927091661277 / 10000000000 : ℝ) * x +
        (2176691661277 / 10000000000 : ℝ) * t + (986 / 25 : ℝ) * x ^ 2 +
        (2492 / 25 : ℝ) * x * t + (54 : ℝ) * t ^ 2 + (98 / 25 : ℝ) * x ^ 3 +
        (398 / 25 : ℝ) * x ^ 2 * t + (18 : ℝ) * x * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((34503661182864251003947 / 1000000000000000000000 : ℝ) +
      (45389236330806755334649 / 1000000000000000000000 : ℝ) * x +
      (18552998847561955334649 / 1000000000000000000000 : ℝ) * t +
      (28871733624841 / 1250000000000 : ℝ) * x ^ 2 +
      (27839319935651 / 625000000000 : ℝ) * x * t + (1407729218399 / 50000000000 : ℝ) * t ^ 2 +
      (6929646455613 / 1250000000000 : ℝ) * x ^ 3 +
      (28142849891163 / 1250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 50000000000 : ℝ) * x * t ^ 2 + (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x +
      2 + t) =
      ((-11789554933348865153 / 200000000000000 : ℝ) + (-2936335883 / 125000 : ℝ) * x +
      (-589531379 / 25000 : ℝ) * t + (-583870873 / 250000 : ℝ) * x ^ 2 +
      (-589531379 / 125000 : ℝ) * x * t + (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((112173584280823 / 2000000000 : ℝ) + (309781584280823 / 10000000000 : ℝ) * x +
        (310773584280823 / 10000000000 : ℝ) * t + (147834 / 25 : ℝ) * x ^ 2 +
        (297404 / 25 : ℝ) * x * t + (5958 : ℝ) * t ^ 2 + (9806 / 25 : ℝ) * x ^ 3 +
        (29666 / 25 : ℝ) * x ^ 2 * t + (5958 / 5 : ℝ) * x * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4074185489610547777543051 / 200000000000000000000 : ℝ) +
      (20319044722240508930543051 / 1000000000000000000000 : ℝ) * x +
      (20368766611627612930543051 / 1000000000000000000000 : ℝ) * t +
      (7534088023970329 / 1250000000000 : ℝ) * x ^ 2 +
      (7567162362577187 / 625000000000 : ℝ) * x * t +
      (303387944430023 / 50000000000 : ℝ) * t ^ 2 +
      (693388909630011 / 1250000000000 : ℝ) * x ^ 3 +
      (2097702977063421 / 1250000000000 : ℝ) * x ^ 2 * t +
      (421294220230023 / 250000000000 : ℝ) * x * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x
          ^ 2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x +
      0) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) =
      ((-236941294711527386377 / 100000000000000 : ℝ) +
      (-1446094584202469 / 1250000000 : ℝ) * x + (-22994917857 / 125000 : ℝ) * x ^ 2 +
      (-235344 / 25 : ℝ) * x ^ 3) +
      √2 * (((83771761883608715459 / 50000000000000 : ℝ) + (4102345882367407 / 5000000000 : ℝ) * x +
        (8255812619 / 62500 : ℝ) * x ^ 2 + (176508 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336520752842469 / 500000000 : ℝ) + (-929344752842469 / 2500000000 : ℝ)
        * x +
      (-1774008 / 25 : ℝ) * x ^ 2 + (-117672 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((51444366596961195207967783 / 5000000000000000000000000 : ℝ) +
      (1721484756683562264967459 / 500000000000000000000 : ℝ) * x +
      (17802324567518954703 / 6250000000000000 : ℝ) * x ^ 2 +
      (356900186670099 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-162975019430388323 / 200000000000000 : ℝ) + (-94484177 / 250000 : ℝ) * x +
      (-12053237 / 31250 : ℝ) * t + (-5055759 / 125000 : ℝ) * x ^ 2 +
      (-12053237 / 125000 : ℝ) * x * t + (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((1579091661277 / 2500000000 : ℝ) + (3457491661277 / 10000000000 : ℝ) * x +
        (3499091661277 / 10000000000 : ℝ) * t + (334 / 5 : ℝ) * x ^ 2 + (3574 / 25 : ℝ) * x * t +
        (72 : ℝ) * t ^ 2 + (124 / 25 : ℝ) * x ^ 3 + (424 / 25 : ℝ) * x ^ 2 * t +
        (18 : ℝ) * x * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((19598510072345351584649 / 250000000000000000000 : ℝ) +
      (111026451915911555334649 / 1000000000000000000000 : ℝ) * x +
      (109142704335370755334649 / 1000000000000000000000 : ℝ) * t +
      (13505848491579 / 250000000000 : ℝ) * x ^ 2 +
      (132187593595519 / 1250000000000 : ℝ) * x * t + (670130356133 / 12500000000 : ℝ) * t ^ 2 +
      (4384062043347 / 625000000000 : ℝ) * x ^ 3 +
      (7495331880561 / 312500000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 50000000000 : ℝ) * x * t ^ 2 + (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-7558514218948865153 / 200000000000000 : ℝ) + (-4713420779 / 250000 : ℝ) * x +
      (-589531379 / 31250 : ℝ) * t + (-293350563 / 125000 : ℝ) * x ^ 2 +
      (-589531379 / 125000 : ℝ) * x * t + (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((76574384280823 / 2500000000 : ℝ) + (203579184280823 / 10000000000 : ℝ) * x +
        (203678384280823 / 10000000000 : ℝ) * t + (4754 : ℝ) * x ^ 2 +
        (238258 / 25 : ℝ) * x * t + (23832 / 5 : ℝ) * t ^ 2 + (9868 / 25 : ℝ) * x ^ 3 +
        (29728 / 25 : ℝ) * x ^ 2 * t + (5958 / 5 : ℝ) * x * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1381110504321121089293051 / 250000000000000000000 : ℝ) +
      (9936761226616140130543051 / 1000000000000000000000 : ℝ) * x +
      (9939469213154850530543051 / 1000000000000000000000 : ℝ) * t +
      (218818338575349 / 50000000000 : ℝ) * x ^ 2 +
      (10952070957157573 / 1250000000000 : ℝ) * x * t +
      (273911375480023 / 62500000000 : ℝ) * t ^ 2 +
      (348886485836679 / 625000000000 : ℝ) * x ^ 3 +
      (131380439944173 / 78125000000 : ℝ) * x ^ 2 * t +
      (421294220230023 / 250000000000 : ℝ) * x * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 +
          x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) 1 (2 + x + 1
          + 2) =
      ((-237242121641127386377 / 100000000000000 : ℝ) +
      (-1450928043592469 / 1250000000 : ℝ) * x + (-11554835067 / 62500 : ℝ) * x ^ 2 +
      (-236832 / 25 : ℝ) * x ^ 3) +
      √2 * (((83877989526808715459 / 50000000000000 : ℝ) + (4116078307407407 / 5000000000 : ℝ) * x +
        (4148736689 / 31250 : ℝ) * x ^ 2 + (177624 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336967152842469 / 500000000 : ℝ) + (-932395152842469 / 2500000000 : ℝ)
        * x +
      (-1782936 / 25 : ℝ) * x ^ 2 + (-118416 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((32955257801091833607967783 / 5000000000000000000000000 : ℝ) +
      (1730159174263301239447459 / 500000000000000000000 : ℝ) * x +
      (8978215878580879293 / 3125000000000000 : ℝ) * x ^ 2 +
      (179578372530111 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (x + x ^ 2) (-1) (2 + x
          + 2) =
      ((-2924847632099414907 / 100000000000000 : ℝ) + (-18634986173831 / 1250000000 : ℝ) * x +
      (-145701831 / 62500 : ℝ) * x ^ 2 + (-2976 / 25 : ℝ) * x ^ 3) +
      √2 * (((1034407139738114969 / 50000000000000 : ℝ) + (52724027431493 / 5000000000 : ℝ) * x +
        (51682277 / 31250 : ℝ) * x ^ 2 + (2232 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4737274983831 / 625000000 : ℝ) + (-10372474983831 / 2500000000 : ℝ) * x +
      (-4008 / 5 : ℝ) * x ^ 2 + (-1488 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((44878998029450567811211653 / 5000000000000000000000000 : ℝ) +
      (2308996106131665771841 / 500000000000000000000 : ℝ) * x +
      (23886156756311649 / 3125000000000000 : ℝ) * x ^ 2 +
      (2256558390123 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x +
      2 + t) =
      ((-162975019430388323 / 200000000000000 : ℝ) + (-4432951 / 12500 : ℝ) * x +
      (-12053237 / 31250 : ℝ) * t + (-8169799 / 250000 : ℝ) * x ^ 2 +
      (-12053237 / 125000 : ℝ) * x * t + (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((1579091661277 / 2500000000 : ℝ) + (3332691661277 / 10000000000 : ℝ) * x +
        (3499091661277 / 10000000000 : ℝ) * t + (1488 / 25 : ℝ) * x ^ 2 +
        (3496 / 25 : ℝ) * x * t + (72 : ℝ) * t ^ 2 + (98 / 25 : ℝ) * x ^ 3 +
        (398 / 25 : ℝ) * x ^ 2 * t + (18 : ℝ) * x * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((19598510072345351584649 / 250000000000000000000 : ℝ) +
      (116677694657533955334649 / 1000000000000000000000 : ℝ) * x +
      (109142704335370755334649 / 1000000000000000000000 : ℝ) * t +
      (8046061755041 / 156250000000 : ℝ) * x ^ 2 + (31668040175569 / 312500000000 : ℝ) * x * t +
      (670130356133 / 12500000000 : ℝ) * t ^ 2 + (6929646455613 / 1250000000000 : ℝ) * x ^ 3 +
      (28142849891163 / 1250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 50000000000 : ℝ) * x * t ^ 2 + (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 +
      t) =
      ((-7558514218948865153 / 200000000000000 : ℝ) + (-235246501 / 12500 : ℝ) * x +
      (-589531379 / 31250 : ℝ) * t + (-583870873 / 250000 : ℝ) * x ^ 2 +
      (-589531379 / 125000 : ℝ) * x * t + (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((76574384280823 / 2500000000 : ℝ) + (203281584280823 / 10000000000 : ℝ) * x +
        (203678384280823 / 10000000000 : ℝ) * t + (118416 / 25 : ℝ) * x ^ 2 +
        (238072 / 25 : ℝ) * x * t + (23832 / 5 : ℝ) * t ^ 2 + (9806 / 25 : ℝ) * x ^ 3 +
        (29666 / 25 : ℝ) * x ^ 2 * t + (5958 / 5 : ℝ) * x * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1381110504321121089293051 / 250000000000000000000 : ℝ) +
      (9928637267000008930543051 / 1000000000000000000000 : ℝ) * x +
      (9939469213154850530543051 / 1000000000000000000000 : ℝ) * t +
      (681740161885037 / 156250000000 : ℝ) * x ^ 2 +
      (2734729692756883 / 312500000000 : ℝ) * x * t +
      (273911375480023 / 62500000000 : ℝ) * t ^ 2 +
      (693388909630011 / 1250000000000 : ℝ) * x ^ 3 +
      (2097702977063421 / 1250000000000 : ℝ) * x ^ 2 * t +
      (421294220230023 / 250000000000 : ℝ) * x * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^
          2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) =
      ((-237242121641127386377 / 100000000000000 : ℝ) +
      (-1449047875282469 / 1250000000 : ℝ) * x + (-23024677857 / 125000 : ℝ) * x ^ 2 +
      (-235344 / 25 : ℝ) * x ^ 3) +
      √2 * (((83877989526808715459 / 50000000000000 : ℝ) + (4110766925247407 / 5000000000 : ℝ) * x +
        (8266972619 / 62500 : ℝ) * x ^ 2 + (176508 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336967152842469 / 500000000 : ℝ) + (-931279152842469 / 2500000000 : ℝ)
        * x +
      (-1776984 / 25 : ℝ) * x ^ 2 + (-117672 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((32955257801091833607967783 / 5000000000000000000000000 : ℝ) +
      (1731083629703094707527459 / 500000000000000000000 : ℝ) * x +
      (17892586903123874703 / 6250000000000000 : ℝ) * x ^ 2 +
      (356900186670099 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^
          2) (-1) (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) =
      ((-2924847632099414907 / 100000000000000 : ℝ) + (-17736322043831 / 1250000000 : ℝ) * x +
      (-252088191 / 125000 : ℝ) * x ^ 2 + (-2352 / 25 : ℝ) * x ^ 3) +
      √2 * (((1034407139738114969 / 50000000000000 : ℝ) + (50233989751493 / 5000000000 : ℝ) * x +
        (89479397 / 62500 : ℝ) * x ^ 2 + (1764 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4737274983831 / 625000000 : ℝ) + (-9998074983831 / 2500000000 : ℝ) * x +
      (-17856 / 25 : ℝ) * x ^ 2 + (-1176 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((44878998029450567811211653 / 5000000000000000000000000 : ℝ) +
      (9630142319298655611841 / 500000000000000000000 : ℝ) * x +
      (49888129008949089 / 6250000000000000 : ℝ) * x ^ 2 +
      (3566818100517 / 625000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x)
          * x) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-232332851470854787 / 62500000000 : ℝ) + (-712856815164 / 390625 : ℝ) * x +
        (-177438138 / 625 : ℝ) * x ^ 2 + (-13824 : ℝ) * x ^ 3) +
        √2 * (((20554965778156419 / 7812500000 : ℝ) + (8098912623247 / 6250000 : ℝ) * x +
          (127359648 / 625 : ℝ) * x ^ 2 + (10272 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-574810253 / 2500 : ℝ) + (-13254402 / 125 : ℝ) * x + (-404726 / 25 : ℝ) * x ^ 2 +
        (-4032 / 5 : ℝ) * x ^ 3) +
        √2 * (((203237769 / 1250 : ℝ) + (3755163 / 50 : ℝ) * x + (289152 / 25 : ℝ) * x ^ 2 +
          (2996 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-714709916927276930521 / 1000000000000000 : ℝ) +
        (-1094466524675487 / 3125000000 : ℝ) * x + (-69942138227 / 1250000 : ℝ) * x ^ 2 +
        (-359712 / 125 : ℝ) * x ^ 3) +
        √2 * (((63179143425384984927 / 125000000000000 : ℝ) +
          (12415692938119401 / 50000000000 : ℝ) * x + (6263893449 / 156250 : ℝ) * x ^ 2 +
          (267286 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2750494366318007007235303 / 781250000000000000000 : ℝ) +
        (4788302962150154641539 / 625000000000000000 : ℝ) * x +
        (8361260938341393 / 1953125000000 : ℝ) * x ^ 2 +
        (2196255352077 / 3125000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1648280562115253 / 125000000000000 : ℝ) + (884164351001631 / 5000000000000 : ℝ) * x +
        (3278656239383 / 19531250000 : ℝ) * x ^ 2 + (5124595821513 / 125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((688528449697514553001719137863518337666447 / 1000000000000000000000000000000 : ℝ) +
      (490379738645638888408781085458946273 / 781250000000000000000000 : ℝ) * x +
      (58429258757989382114095617225189 / 250000000000000000000 : ℝ) * x ^ 2 +
      (4438661236255994413598439 / 97656250000000 : ℝ) * x ^ 3 +
      (1518280575929175529181 / 312500000000 : ℝ) * x ^ 4 +
      (2633114795542344 / 9765625 : ℝ) * x ^ 5 + (94249265464 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((30428944223497485165690542052169588743033 / 62500000000000000000000000000 : ℝ) +
        (11096016716215276182722804430663652607 / 25000000000000000000000000 : ℝ) * x +
        (2582221766594094524866270123071 / 15625000000000000000 : ℝ) * x ^ 2 +
        (100433711744135634213765901 / 3125000000000000 : ℝ) * x ^ 3 +
        (67094548017423065859 / 19531250000 : ℝ) * x ^ 4 +
        (7445452286922287 / 39062500 : ℝ) * x ^ 5 + (66562436736 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((2692468454632808482478797076655982804671 /
          15625000000000000000000000000 : ℝ) +
      (491487103938071528914051261888731273 / 3125000000000000000000000 : ℝ) * x +
      (146747776313552525221488912336111 / 2500000000000000000000 : ℝ) * x ^ 2 +
      (4479562151111117288809689 / 390625000000000 : ℝ) * x ^ 3 +
      (1930856563495702093693 / 1562500000000 : ℝ) * x ^ 4 +
      (678376079990586 / 9765625 : ℝ) * x ^ 5 + (24729794204 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((124815997908173251004409897309998434608205073 /
            3125000000000000000000000000000000000000 : ℝ) +
          (715409680459386850483636669443753587793767 / 1250000000000000000000000000000000000 :
              ℝ) * x +
          (781449206254232469735636135628216551 / 781250000000000000000000000000 : ℝ) * x ^ 2 +
          (122114573586144989978135570979781 / 156250000000000000000000000 : ℝ) * x ^ 3 +
          (325811378881514888737760779 / 976562500000000000000 : ℝ) * x ^ 4 +
          (149978997534530775661847 / 1953125000000000000 : ℝ) * x ^ 5 +
          (45220580815648597 / 6103515625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-177235810389 / 156250 : ℝ) * X ^ 2 + (-255526247307987 / 625000000 :
        ℝ) * X * Y +
      (-1569492 / 25 : ℝ) * Y ^ 2 + (-488815810389 / 781250 : ℝ) * x * X ^ 2 +
      (-707938247307987 / 3125000000 : ℝ) * x * X * Y + (-4039092 / 125 : ℝ) * x * Y ^ 2 +
      (-2858112 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-5417856 / 125 : ℝ) * x ^ 2 * X * Y +
      (-149184 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-6912 : ℝ) * x ^ 3 * X ^ 2 +
      (-359712 / 125 : ℝ) * x ^ 3 * X * Y + (-2016 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-872346807847241 / 12500000000 : ℝ) + (-85387353 / 3125 : ℝ) * x +
        (-17480658 / 625 : ℝ) * t + (-322734 / 125 : ℝ) * x ^ 2 +
        (-17480658 / 3125 : ℝ) * x * t + (-8740329 / 3125 : ℝ) * t ^ 2) +
        √2 * (((19692867821 / 250000 : ℝ) + (54312867821 / 1250000 : ℝ) * x +
          (56292867821 / 1250000 : ℝ) * t + (39696 / 5 : ℝ) * x ^ 2 + (86256 / 5 : ℝ) * x * t +
          (8784 : ℝ) * t ^ 2 + (480 : ℝ) * x ^ 3 + (8256 / 5 : ℝ) * x ^ 2 * t +
          (8784 / 5 : ℝ) * x * t ^ 2 + (2928 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2511879 / 500 : ℝ) + (-49294 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-994 / 5 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43597 / 10 : ℝ) + (112197 / 50 : ℝ) * x + (111597 / 50 : ℝ) * t +
          (2072 / 5 : ℝ) * x ^ 2 + (4092 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (412 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2946633225144838603 / 200000000000000 : ℝ) + (-1472482561 / 250000 : ℝ) * x +
        (-73608077 / 12500 : ℝ) * t + (-147323161 / 250000 : ℝ) * x ^ 2 +
        (-73608077 / 62500 : ℝ) * x * t + (-73608077 / 125000 : ℝ) * t ^ 2) +
        √2 * (((28391805256443 / 2000000000 : ℝ) + (78659805256443 / 10000000000 : ℝ) * x +
          (78791805256443 / 10000000000 : ℝ) * t + (37624 / 25 : ℝ) * x ^ 2 +
          (75534 / 25 : ℝ) * x * t + (1512 : ℝ) * t ^ 2 + (2498 / 25 : ℝ) * x ^ 3 +
          (7538 / 25 : ℝ) * x ^ 2 * t + (1512 / 5 : ℝ) * x * t ^ 2 + (504 / 5 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1040298459747312949577 / 25000000000000000 : ℝ) +
        (4265505308366734949577 / 125000000000000000 : ℝ) * x +
        (4464882113715994949577 / 125000000000000000 : ℝ) * t +
        (270182884823997 / 31250000000 : ℝ) * x ^ 2 +
        (587595951473667 / 31250000000 : ℝ) * x * t + (60159666574113 / 6250000000 : ℝ) * t ^ 2 +
        (424264068711 / 625000000 : ℝ) * x ^ 3 + (18243354954573 / 7812500000 : ℝ) * x ^ 2 * t +
        (77640324574113 / 31250000000 : ℝ) * x * t ^ 2 +
        (25880108191371 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1141788867864489 / 1000000000000 : ℝ) + (6008251905722689 / 5000000000000 : ℝ) * x +
        (5958199091980489 / 5000000000000 : ℝ) * t + (24203131265383 / 62500000000 : ℝ) * x ^ 2 +
        (95554047430451 / 125000000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (14566399692411 / 125000000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((16692928805655750800763607449081008391 / 40000000000000000000000000000 : ℝ) +
      (1209492502914946605159729559 / 3125000000000000000 : ℝ) * x +
      (2005010057941844817558202027 / 5000000000000000000 : ℝ) * t +
      (1489714108470468422749883917 / 10000000000000000000 : ℝ) * x ^ 2 +
      (7905858192206873817558202027 / 25000000000000000000 : ℝ) * x * t +
      (8128262863280398737558202027 / 50000000000000000000 : ℝ) * t ^ 2 +
      (240574853501883107 / 7812500000 : ℝ) * x ^ 3 +
      (78635481632156861 / 781250000 : ℝ) * x ^ 2 * t +
      (661622723623553421 / 6250000000 : ℝ) * x * t ^ 2 +
      (28147165016682981 / 781250000 : ℝ) * t ^ 3 +
      (45746673400234693 / 12500000000 : ℝ) * x ^ 4 +
      (256915111172001719 / 15625000000 : ℝ) * x ^ 3 * t +
      (830208603305465567 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (72163525016682981 / 3906250000 : ℝ) * x * t ^ 3 +
      (73207165016682981 / 15625000000 : ℝ) * t ^ 4 + (150572992 / 625 : ℝ) * x ^ 5 +
      (878716624 / 625 : ℝ) * x ^ 4 * t + (1945163472 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (414764544 / 125 : ℝ) * x ^ 2 * t ^ 3 + (214618176 / 125 : ℝ) * x * t ^ 4 +
      (1730304 / 5 : ℝ) * t ^ 5 + (4319992 / 625 : ℝ) * x ^ 6 +
      (31912304 / 625 : ℝ) * x ^ 5 * t + (91339192 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (26611968 / 125 : ℝ) * x ^ 3 * t ^ 3 + (21072192 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((56336251167222101274533739130871 / 200000000000000000000000 : ℝ) +
        (250318600879924564976837739130871 / 1000000000000000000000000 : ℝ) * x +
        (259350474825844369274453739130871 / 1000000000000000000000000 : ℝ) * t +
        (55606620862377740484113 / 625000000000000 : ℝ) * x ^ 2 +
        (7387262483573960935173 / 39062500000000 : ℝ) * x * t +
        (12139246201598335049997 / 125000000000000 : ℝ) * t ^ 2 +
        (1978870557541197300853 / 125000000000000 : ℝ) * x ^ 3 +
        (32462181200379543204263 / 625000000000000 : ℝ) * x ^ 2 * t +
        (34150126862930335049997 / 625000000000000 : ℝ) * x * t ^ 2 +
        (11590103424532778349999 / 625000000000000 : ℝ) * t ^ 3 +
        (2201545038579 / 1562500 : ℝ) * x ^ 4 + (2491974706437 / 390625 : ℝ) * x ^ 3 * t +
        (4036596709944 / 390625 : ℝ) * x ^ 2 * t ^ 2 + (5606084067111 / 781250 : ℝ) * x * t ^ 3 +
        (5657766018 / 3125 : ℝ) * t ^ 4 + (78050271911 / 1562500 : ℝ) * x ^ 5 +
        (461762285499 / 1562500 : ℝ) * x ^ 4 * t + (514094650911 / 781250 : ℝ) * x ^ 3 * t ^ 2 +
        (548549284837 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (5657766018 / 15625 : ℝ) * x * t ^ 4 +
        (5657766018 / 78125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((567585327707634835006987751 / 4000000000000000000 : ℝ) +
      (1428593159093238111006987751 / 10000000000000000000 : ℝ) * x +
      (1484450512245307635006987751 / 10000000000000000000 : ℝ) * t +
      (6015310036614155659006987751 / 100000000000000000000 : ℝ) * x ^ 2 +
      (6398625344091859787006987751 / 50000000000000000000 : ℝ) * x * t +
      (6593831250395998835006987751 / 100000000000000000000 : ℝ) * t ^ 2 +
      (850391643687427749 / 62500000000 : ℝ) * x ^ 3 +
      (86979679685533849 / 1953125000 : ℝ) * x ^ 2 * t +
      (2931311438518491819 / 62500000000 : ℝ) * x * t ^ 2 +
      (2497881480672091 / 156250000 : ℝ) * t ^ 3 +
      (109178860584102693 / 62500000000 : ℝ) * x ^ 4 +
      (245374992197544513 / 31250000000 : ℝ) * x ^ 3 * t +
      (793321682651311793 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6899517480672091 / 781250000 : ℝ) * x * t ^ 3 +
      (7003881480672091 / 3125000000 : ℝ) * t ^ 4 + (75286496 / 625 : ℝ) * x ^ 5 +
      (439358312 / 625 : ℝ) * x ^ 4 * t + (972581736 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (207382272 / 125 : ℝ) * x ^ 2 * t ^ 3 + (107309088 / 125 : ℝ) * x * t ^ 4 +
      (865152 / 5 : ℝ) * t ^ 5 + (2159996 / 625 : ℝ) * x ^ 6 + (15956152 / 625 : ℝ) * x ^ 5 * t +
      (45669596 / 625 : ℝ) * x ^ 4 * t ^ 2 + (13305984 / 125 : ℝ) * x ^ 3 * t ^ 3 +
      (10536096 / 125 : ℝ) * x ^ 2 * t ^ 4 + (865152 / 25 : ℝ) * x * t ^ 5 +
      (144192 / 25 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((189657678697357653584526982781718000638351 / 10000000000000000000000000000000000
            : ℝ) +
          (1651682032620369599477398881825289902888351 / 50000000000000000000000000000000000 : ℝ)
              * x +
          (1711252633998354397427548352760985902888351 / 50000000000000000000000000000000000 : ℝ)
              * t +
          (723374719885351216730757664401553 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (23821707902399785144959076194947 / 488281250000000000000000 : ℝ) * x * t +
          (157658527141536589148121614459357 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (52532603768044815177511912864493 / 6250000000000000000000000 : ℝ) * x ^ 3 +
          (849996419385583519851105138378703 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (893334989790084950158838361084357 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (306342528049262342128448787028119 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (130243966164025725097099 / 78125000000000000 : ℝ) * x ^ 4 +
          (144934667617445924397997 / 19531250000000000 : ℝ) * x ^ 3 * t +
          (14590617900803211803729 / 1220703125000000 : ℝ) * x ^ 2 * t ^ 2 +
          (325225244189289494755791 / 39062500000000000 : ℝ) * x * t ^ 3 +
          (166003589197707724929 / 78125000000000 : ℝ) * t ^ 4 +
          (13302636345800851984591 / 78125000000000000 : ℝ) * x ^ 5 +
          (77188053662586429703619 / 78125000000000000 : ℝ) * x ^ 4 * t +
          (85220735616732608883591 / 39062500000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (90825628087483245618397 / 39062500000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (470649564114292819929 / 390625000000000 : ℝ) * x * t ^ 4 +
          (475867764114292819929 / 1953125000000000 : ℝ) * t ^ 5 + (4319992 / 625 : ℝ) * x ^ 6 +
          (31912304 / 625 : ℝ) * x ^ 5 * t + (91339192 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (26611968 / 125 : ℝ) * x ^ 3 * t ^ 3 + (21072192 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x +
          x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-18766803971225169 / 6250000000 : ℝ) + (-235663155363 / 156250 : ℝ) * x +
        (-29626812 / 125 : ℝ) * x ^ 2 + (-11520 : ℝ) * x ^ 3) +
        √2 * (((6639008856161723 / 3125000000 : ℝ) + (669445457589 / 625000 : ℝ) * x +
          (21323208 / 125 : ℝ) * x ^ 2 + (8640 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-48185831 / 250 : ℝ) + (-2216888 / 25 : ℝ) * x + (-13524 : ℝ) * x ^ 2 +
        (-672 : ℝ) * x ^ 3) +
        √2 * (((17037457 / 125 : ℝ) + (1570701 / 25 : ℝ) * x + (9680 : ℝ) * x ^ 2 +
          (504 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-59588944650835147427 / 100000000000000 : ℝ) +
        (-365400123179329 / 1250000000 : ℝ) * x + (-5840788449 / 125000 : ℝ) * x ^ 2 +
        (-59952 / 25 : ℝ) * x ^ 3) +
        √2 * (((21068682889069435809 / 50000000000000 : ℝ) +
          (1036693261947987 / 5000000000 : ℝ) * x + (2097359483 / 62500 : ℝ) * x ^ 2 +
          (44964 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((557437946586470866716351 / 312500000000000000000 : ℝ) +
        (408622393735444132593 / 62500000000000000 : ℝ) * x +
        (6609474335456037 / 1562500000000 : ℝ) * x ^ 2 + (218376618399 / 312500000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((168725769569309 / 12500000000000 : ℝ) + (441865662812137 / 2500000000000 : ℝ) * x +
        (206984104677 / 1250000000 : ℝ) * x ^ 2 + (509545442931 / 12500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((4476849960156007005217136171806603403823 / 10000000000000000000000000000 : ℝ) +
      (13064332671371625869842199966398517 / 31250000000000000000000 : ℝ) * x +
      (396451248795757411100848271301 / 2500000000000000000 : ℝ) * x ^ 2 +
      (122198808576491422394031 / 3906250000000 : ℝ) * x ^ 3 +
      (10559698560852516029 / 3125000000 : ℝ) * x ^ 4 + (73735001332776 / 390625 : ℝ) * x ^ 5 +
      (2643835104 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((791402699657852314632232962409771986557 / 2500000000000000000000000000 : ℝ) +
        (73902961747705828002498452759583263 / 250000000000000000000000 : ℝ) * x +
        (70083048746628794375970553759 / 625000000000000000 : ℝ) * x ^ 2 +
        (691247867868405273414509 / 31250000000000 : ℝ) * x ^ 3 +
        (1866546642312528711 / 781250000 : ℝ) * x ^ 4 + (52117714882383 / 390625 : ℝ) * x ^ 5 +
        (1866236544 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((280026299940469831810901234266428515519 /
          2500000000000000000000000000 : ℝ) +
      (13091912085822844891094149606733517 / 125000000000000000000000 : ℝ) * x +
      (996041319357541768958651819879 / 25000000000000000000 : ℝ) * x ^ 2 +
      (123483326431621230446031 / 15625000000000 : ℝ) * x ^ 3 +
      (13468743684343968977 / 15625000000 : ℝ) * x ^ 4 + (19101216703194 / 390625 : ℝ) * x ^ 5 +
      (699838704 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2943936061114415263280403329026172277953717 /
            125000000000000000000000000000000000000 : ℝ) +
          (4528365853857351835165680987397427277703 / 12500000000000000000000000000000000 : ℝ) * x +
          (20708425912573264312096187665500679 / 31250000000000000000000000000 : ℝ) * x ^ 2 +
          (917945308721019356866036571429 / 1562500000000000000000000 : ℝ) * x ^ 3 +
          (11453191995006878033025391 / 39062500000000000000 : ℝ) * x ^ 4 +
          (1471105292799743322423 / 19531250000000000 : ℝ) * x ^ 5 +
          (1788309713289213 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-56702603463 / 62500 : ℝ) * X ^ 2 + (-85017015769329 / 250000000 : ℝ) *
        X * Y +
      (-263022 / 5 : ℝ) * Y ^ 2 + (-160562603463 / 312500 : ℝ) * x * X ^ 2 +
      (-235821015769329 / 1250000000 : ℝ) * x * X * Y + (-674622 / 25 : ℝ) * x * Y ^ 2 +
      (-476352 / 5 : ℝ) * x ^ 2 * X ^ 2 + (-902976 / 25 : ℝ) * x ^ 2 * X * Y +
      (-24864 / 5 : ℝ) * x ^ 2 * Y ^ 2 + (-5760 : ℝ) * x ^ 3 * X ^ 2 +
      (-59952 / 25 : ℝ) * x ^ 3 * X * Y + (-336 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
        Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-856219311847241 / 12500000000 : ℝ) + (-85387353 / 3125 : ℝ) * x +
        (-17480658 / 625 : ℝ) * t + (-322734 / 125 : ℝ) * x ^ 2 +
        (-17480658 / 3125 : ℝ) * x * t + (-8740329 / 3125 : ℝ) * t ^ 2) +
        √2 * (((18900867821 / 250000 : ℝ) + (53520867821 / 1250000 : ℝ) * x +
          (55500867821 / 1250000 : ℝ) * t + (39696 / 5 : ℝ) * x ^ 2 + (86256 / 5 : ℝ) * x * t +
          (8784 : ℝ) * t ^ 2 + (480 : ℝ) * x ^ 3 + (8256 / 5 : ℝ) * x ^ 2 * t +
          (8784 / 5 : ℝ) * x * t ^ 2 + (2928 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2518839 / 500 : ℝ) + (-49294 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-994 / 5 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43837 / 10 : ℝ) + (112437 / 50 : ℝ) * x + (111837 / 50 : ℝ) * t +
          (2072 / 5 : ℝ) * x ^ 2 + (4092 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (412 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2947146858744838603 / 200000000000000 : ℝ) + (-1472482561 / 250000 : ℝ) * x +
        (-73608077 / 12500 : ℝ) * t + (-147323161 / 250000 : ℝ) * x ^ 2 +
        (-73608077 / 62500 : ℝ) * x * t + (-73608077 / 125000 : ℝ) * t ^ 2) +
        √2 * (((28339005256443 / 2000000000 : ℝ) + (78607005256443 / 10000000000 : ℝ) * x +
          (78739005256443 / 10000000000 : ℝ) * t + (37624 / 25 : ℝ) * x ^ 2 +
          (75534 / 25 : ℝ) * x * t + (1512 : ℝ) * t ^ 2 + (2498 / 25 : ℝ) * x ^ 3 +
          (7538 / 25 : ℝ) * x ^ 2 * t + (1512 / 5 : ℝ) * x * t ^ 2 + (504 / 5 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((960547737607608949577 / 25000000000000000 : ℝ) +
        (4153499594227030949577 / 125000000000000000 : ℝ) * x +
        (4352876399576290949577 / 125000000000000000 : ℝ) * t +
        (270182884823997 / 31250000000 : ℝ) * x ^ 2 +
        (587595951473667 / 31250000000 : ℝ) * x * t + (60159666574113 / 6250000000 : ℝ) * t ^ 2 +
        (424264068711 / 625000000 : ℝ) * x ^ 3 + (18243354954573 / 7812500000 : ℝ) * x ^ 2 * t +
        (77640324574113 / 31250000000 : ℝ) * x * t ^ 2 +
        (25880108191371 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1161809993361369 / 1000000000000 : ℝ) + (6042193031219569 / 5000000000000 : ℝ) * x +
        (5992140217477369 / 5000000000000 : ℝ) * t + (24203131265383 / 62500000000 : ℝ) * x ^ 2 +
        (95554047430451 / 125000000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (14566399692411 / 125000000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((15568918989407567762961451727481008391 / 40000000000000000000000000000 : ℝ) +
      (1153163812449588886959729559 / 3125000000000000000 : ℝ) * x +
      (1915741273672434849558202027 / 5000000000000000000 : ℝ) * t +
      (1443957922286478175069883917 / 10000000000000000000 : ℝ) * x ^ 2 +
      (7681468908737463849558202027 / 25000000000000000000 : ℝ) * x * t +
      (7905408159010988769558202027 / 50000000000000000000 : ℝ) * t ^ 2 +
      (236192485901883107 / 7812500000 : ℝ) * x ^ 3 +
      (77357537312156861 / 781250000 : ℝ) * x ^ 2 * t +
      (651565415143553421 / 6250000000 : ℝ) * x * t ^ 2 +
      (27729709016682981 / 781250000 : ℝ) * t ^ 3 +
      (45387132280234693 / 12500000000 : ℝ) * x ^ 4 +
      (255181346372001719 / 15625000000 : ℝ) * x ^ 3 * t +
      (825135190505465567 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (71746069016682981 / 3906250000 : ℝ) * x * t ^ 3 +
      (72789709016682981 / 15625000000 : ℝ) * t ^ 4 + (150572992 / 625 : ℝ) * x ^ 5 +
      (878716624 / 625 : ℝ) * x ^ 4 * t + (1945163472 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (414764544 / 125 : ℝ) * x ^ 2 * t ^ 3 + (214618176 / 125 : ℝ) * x * t ^ 4 +
      (1730304 / 5 : ℝ) * t ^ 5 + (4319992 / 625 : ℝ) * x ^ 6 +
      (31912304 / 625 : ℝ) * x ^ 5 * t + (91339192 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (26611968 / 125 : ℝ) * x ^ 3 * t ^ 3 + (21072192 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((52708516038244259555487339130871 / 200000000000000000000000 : ℝ) +
        (240000648284105123257791339130871 / 1000000000000000000000000 : ℝ) * x +
        (249107449983074527555407339130871 / 1000000000000000000000000 : ℝ) * t +
        (54341278123358540484113 / 625000000000000 : ℝ) * x ^ 2 +
        (7231631257836260935173 / 39062500000000 : ℝ) * x * t +
        (11891172837331135049997 / 125000000000000 : ℝ) * t ^ 2 +
        (1961707935314637300853 / 125000000000000 : ℝ) * x ^ 3 +
        (32210985846401943204263 / 625000000000000 : ℝ) * x ^ 2 * t +
        (33902053498663135049997 / 625000000000000 : ℝ) * x * t ^ 2 +
        (11507412303110378349999 / 625000000000000 : ℝ) * t ^ 3 +
        (2201545038579 / 1562500 : ℝ) * x ^ 4 + (2491974706437 / 390625 : ℝ) * x ^ 3 * t +
        (4036596709944 / 390625 : ℝ) * x ^ 2 * t ^ 2 + (5606084067111 / 781250 : ℝ) * x * t ^ 3 +
        (5657766018 / 3125 : ℝ) * t ^ 4 + (78050271911 / 1562500 : ℝ) * x ^ 5 +
        (461762285499 / 1562500 : ℝ) * x ^ 4 * t + (514094650911 / 781250 : ℝ) * x ^ 3 * t ^ 2 +
        (548549284837 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (5657766018 / 15625 : ℝ) * x * t ^ 4 +
        (5657766018 / 78125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((522592529345979215806987751 / 4000000000000000000 : ℝ) +
      (1349436591131582491806987751 / 10000000000000000000 : ℝ) * x +
      (1406061233883652015806987751 / 10000000000000000000 : ℝ) * t +
      (5797708047852500039806987751 / 100000000000000000000 : ℝ) * x ^ 2 +
      (6185115566530204167806987751 / 50000000000000000000 : ℝ) * x * t +
      (6381856052034343215806987751 / 100000000000000000000 : ℝ) * t ^ 2 +
      (832862173287427749 / 62500000000 : ℝ) * x ^ 3 +
      (85382249285533849 / 1953125000 : ℝ) * x ^ 2 * t +
      (2881024896118491819 / 62500000000 : ℝ) * x * t ^ 2 +
      (2456135880672091 / 156250000 : ℝ) * t ^ 3 +
      (108280007784102693 / 62500000000 : ℝ) * x ^ 4 +
      (243641227397544513 / 31250000000 : ℝ) * x ^ 3 * t +
      (788248269851311793 / 62500000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6857771880672091 / 781250000 : ℝ) * x * t ^ 3 +
      (6962135880672091 / 3125000000 : ℝ) * t ^ 4 + (75286496 / 625 : ℝ) * x ^ 5 +
      (439358312 / 625 : ℝ) * x ^ 4 * t + (972581736 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (207382272 / 125 : ℝ) * x ^ 2 * t ^ 3 + (107309088 / 125 : ℝ) * x * t ^ 4 +
      (865152 / 5 : ℝ) * t ^ 5 + (2159996 / 625 : ℝ) * x ^ 6 + (15956152 / 625 : ℝ) * x ^ 5 * t +
      (45669596 / 625 : ℝ) * x ^ 4 * t ^ 2 + (13305984 / 125 : ℝ) * x ^ 3 * t ^ 3 +
      (10536096 / 125 : ℝ) * x ^ 2 * t ^ 4 + (865152 / 25 : ℝ) * x * t ^ 5 +
      (144192 / 25 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((165174835641453009412807674407439600638351 / 10000000000000000000000000000000000
            : ℝ) +
          (1480012410024735156715168903851011502888351 / 50000000000000000000000000000000000 : ℝ)
              * x +
          (1542856023926273579623615974786707502888351 / 50000000000000000000000000000000000 : ℝ)
              * t +
          (669859881189382165691642464401553 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (22190302086738854963305651194947 / 488281250000000000000000 : ℝ) * x * t +
          (147343124918455758657518414459357 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (50240290343985094430152552864493 / 6250000000000000000000000 : ℝ) * x ^ 3 +
          (816640840405681859787239538378703 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (860589883200680365668235161084357 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (295491433319460813964914387028119 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (127996834164025725097099 / 78125000000000000 : ℝ) * x ^ 4 +
          (142767461617445924397997 / 19531250000000000 : ℝ) * x ^ 3 * t +
          (14392437713303211803729 / 1220703125000000 : ℝ) * x ^ 2 * t ^ 2 +
          (321050684189289494755791 / 39062500000000000 : ℝ) * x * t ^ 3 +
          (163916309197707724929 / 78125000000000 : ℝ) * t ^ 4 +
          (13302636345800851984591 / 78125000000000000 : ℝ) * x ^ 5 +
          (77188053662586429703619 / 78125000000000000 : ℝ) * x ^ 4 * t +
          (85220735616732608883591 / 39062500000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (90825628087483245618397 / 39062500000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (470649564114292819929 / 390625000000000 : ℝ) * x * t ^ 4 +
          (475867764114292819929 / 1953125000000000 : ℝ) * t ^ 5 + (4319992 / 625 : ℝ) * x ^ 6 +
          (31912304 / 625 : ℝ) * x ^ 5 * t + (91339192 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (26611968 / 125 : ℝ) * x ^ 3 * t ^ 3 + (21072192 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x +
          2 * x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-18766803971225169 / 6250000000 : ℝ) + (-222739249863 / 156250 : ℝ) * x +
        (-649374678 / 3125 : ℝ) * x ^ 2 + (-44928 / 5 : ℝ) * x ^ 3) +
        √2 * (((6639008856161723 / 3125000000 : ℝ) + (632341709589 / 625000 : ℝ) * x +
          (466276452 / 3125 : ℝ) * x ^ 2 + (33696 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-48185831 / 250 : ℝ) + (-2234108 / 25 : ℝ) * x + (-343944 / 25 : ℝ) * x ^ 2 +
        (-3456 / 5 : ℝ) * x ^ 3) +
        √2 * (((17037457 / 125 : ℝ) + (1582981 / 25 : ℝ) * x + (246256 / 25 : ℝ) * x ^ 2 +
          (2592 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-59588944650835147427 / 100000000000000 : ℝ) +
        (-364788276329329 / 1250000000 : ℝ) * x + (-726918939 / 15625 : ℝ) * x ^ 2 +
        (-59424 / 25 : ℝ) * x ^ 3) +
        √2 * (((21068682889069435809 / 50000000000000 : ℝ) +
          (1034885670347987 / 5000000000 : ℝ) * x + (521972626 / 15625 : ℝ) * x ^ 2 +
          (44568 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((557437946586470866716351 / 312500000000000000000 : ℝ) +
        (330922230099567856593 / 62500000000000000 : ℝ) * x +
        (250995105804107781 / 78125000000000 : ℝ) * x ^ 2 +
        (8516688117561 / 15625000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((168725769569309 / 12500000000000 : ℝ) + (456519917402497 / 2500000000000 : ℝ) * x +
        (26966093843667 / 156250000000 : ℝ) * x ^ 2 + (655129855197 / 15625000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((4476849960156007005217136171806603403823 / 10000000000000000000000000000 : ℝ) +
      (12227536498500404658033991546073517 / 31250000000000000000000 : ℝ) * x +
      (1710154088846262397540167082879 / 12500000000000000000 : ℝ) * x ^ 2 +
      (472814921711534891520337 / 19531250000000 : ℝ) * x ^ 3 +
      (8708923224568093231 / 3906250000 : ℝ) * x ^ 4 + (37240685513856 / 390625 : ℝ) * x ^ 5 +
      (744955776 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((791402699657852314632232962409771986557 / 2500000000000000000000000000 : ℝ) +
        (69169328702946964922524370385983263 / 250000000000000000000000 : ℝ) * x +
        (302314256899999698848187362861 / 3125000000000000000 : ℝ) * x ^ 2 +
        (2674611008464598605955243 / 156250000000000 : ℝ) * x ^ 3 +
        (1539463573350277629 / 976562500 : ℝ) * x ^ 4 + (26327360985648 / 390625 : ℝ) * x ^ 5 +
        (525851136 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((280026299940469831810901234266428515519 /
          2500000000000000000000000000 : ℝ) +
      (12248993288299918468583237211133517 / 125000000000000000000000 : ℝ) * x +
      (171671013204798241427701304811 / 5000000000000000000 : ℝ) * x ^ 2 +
      (476762173808387806780337 / 78125000000000 : ℝ) * x ^ 3 +
      (4429748077612536391 / 7812500000 : ℝ) * x ^ 4 + (9618918898464 / 390625 : ℝ) * x ^ 5 +
      (197194176 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2943936061114415263280403329026172277953717 /
            125000000000000000000000000000000000000 : ℝ) +
          (4461778771259848992091133008500685677703 / 12500000000000000000000000000000000 : ℝ) * x +
          (80000137726492800976874119874061541 / 156250000000000000000000000000 : ℝ) * x ^ 2 +
          (2410571539740175897495706572083 / 7812500000000000000000000 : ℝ) * x ^ 3 +
          (5027096004137523994500149 / 48828125000000000000 : ℝ) * x ^ 4 +
          (25545457120355835243 / 1220703125000000 : ℝ) * x ^ 5 +
          (125973405846693 / 61035156250 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x)
      X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-56702603463 / 62500 : ℝ) * X ^ 2 + (-85017015769329 / 250000000 : ℝ) *
        X * Y +
      (-263022 / 5 : ℝ) * Y ^ 2 + (-150662603463 / 312500 : ℝ) * x * X ^ 2 +
      (-235161015769329 / 1250000000 : ℝ) * x * X * Y + (-680622 / 25 : ℝ) * x * Y ^ 2 +
      (-412992 / 5 : ℝ) * x ^ 2 * X ^ 2 + (-897696 / 25 : ℝ) * x ^ 2 * X * Y +
      (-25344 / 5 : ℝ) * x ^ 2 * Y ^ 2 + (-22464 / 5 : ℝ) * x ^ 3 * X ^ 2 +
      (-59424 / 25 : ℝ) * x ^ 3 * X * Y + (-1728 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
        t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-856219311847241 / 12500000000 : ℝ) + (-82027458 / 3125 : ℝ) * x +
        (-17480658 / 625 : ℝ) * t + (-7396371 / 3125 : ℝ) * x ^ 2 +
        (-17480658 / 3125 : ℝ) * x * t + (-8740329 / 3125 : ℝ) * t ^ 2) +
        √2 * (((18900867821 / 250000 : ℝ) + (50220867821 / 1250000 : ℝ) * x +
          (55500867821 / 1250000 : ℝ) * t + (34416 / 5 : ℝ) * x ^ 2 + (83616 / 5 : ℝ) * x * t +
          (8784 : ℝ) * t ^ 2 + (1872 / 5 : ℝ) * x ^ 3 + (7728 / 5 : ℝ) * x ^ 2 * t +
          (8784 / 5 : ℝ) * x * t ^ 2 + (2928 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2518839 / 500 : ℝ) + (-49584 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-5028 / 25 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43837 / 10 : ℝ) + (113437 / 50 : ℝ) * x + (111837 / 50 : ℝ) * t +
          (2112 / 5 : ℝ) * x ^ 2 + (4112 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (144 / 5 : ℝ) * x ^ 3 + (416 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2947146858744838603 / 200000000000000 : ℝ) + (-368254399 / 62500 : ℝ) * x +
        (-73608077 / 12500 : ℝ) * t + (-18428771 / 31250 : ℝ) * x ^ 2 +
        (-73608077 / 62500 : ℝ) * x * t + (-73608077 / 125000 : ℝ) * t ^ 2) +
        √2 * (((28339005256443 / 2000000000 : ℝ) + (78387005256443 / 10000000000 : ℝ) * x +
          (78739005256443 / 10000000000 : ℝ) * t + (37404 / 25 : ℝ) * x ^ 2 +
          (75424 / 25 : ℝ) * x * t + (1512 : ℝ) * t ^ 2 + (2476 / 25 : ℝ) * x ^ 3 +
          (7516 / 25 : ℝ) * x ^ 2 * t + (1512 / 5 : ℝ) * x * t ^ 2 + (504 / 5 : ℝ) * t ^ 3)) with
              hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((960547737607608949577 / 25000000000000000 : ℝ) +
        (3821204918644930949577 / 125000000000000000 : ℝ) * x +
        (4352876399576290949577 / 125000000000000000 : ℝ) * t +
        (230233627265787 / 31250000000 : ℝ) * x ^ 2 +
        (282130713847281 / 15625000000 : ℝ) * x * t + (60159666574113 / 6250000000 : ℝ) * t ^ 2 +
        (16546298679729 / 31250000000 : ℝ) * x ^ 3 +
        (68306515062471 / 31250000000 : ℝ) * x ^ 2 * t +
        (77640324574113 / 31250000000 : ℝ) * x * t ^ 2 +
        (25880108191371 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1161809993361369 / 1000000000000 : ℝ) + (6125614387456569 / 5000000000000 : ℝ) * x +
        (5992140217477369 / 5000000000000 : ℝ) * t + (3095654755821 / 7812500000 : ℝ) * x ^ 2 +
        (24065288552909 / 31250000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (1272792206133 / 31250000000 : ℝ) * x ^ 3 +
        (1838477631081 / 15625000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((15568918989407567762961451727481008391 / 40000000000000000000000000000 : ℝ) +
      (8636317384987605842155880367 / 25000000000000000000 : ℝ) * x +
      (1915741273672434849558202027 / 5000000000000000000 : ℝ) * t +
      (6224633301862018217940637143 / 50000000000000000000 : ℝ) * x ^ 2 +
      (7308236824948255649558202027 / 25000000000000000000 : ℝ) * x * t +
      (7905408159010988769558202027 / 50000000000000000000 : ℝ) * t ^ 2 +
      (182108086399326179 / 7812500000 : ℝ) * x ^ 3 +
      (138280141529583517 / 1562500000 : ℝ) * x ^ 2 * t +
      (39269963315551451 / 390625000 : ℝ) * x * t ^ 2 +
      (27729709016682981 / 781250000 : ℝ) * t ^ 3 +
      (37090882845854727 / 15625000000 : ℝ) * x ^ 4 +
      (105038395138635757 / 7812500000 : ℝ) * x ^ 3 * t +
      (379925263205367681 / 15625000000 : ℝ) * x ^ 2 * t ^ 2 +
      (70006669016682981 / 3906250000 : ℝ) * x * t ^ 3 +
      (72789709016682981 / 15625000000 : ℝ) * t ^ 4 + (75029184 / 625 : ℝ) * x ^ 5 +
      (647334848 / 625 : ℝ) * x ^ 4 * t + (1691919104 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (392500224 / 125 : ℝ) * x ^ 2 * t ^ 3 + (211835136 / 125 : ℝ) * x * t ^ 4 +
      (1730304 / 5 : ℝ) * t ^ 5 + (1217248 / 625 : ℝ) * x ^ 6 +
      (20140736 / 625 : ℝ) * x ^ 5 * t + (74321248 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (24385536 / 125 : ℝ) * x ^ 3 * t ^ 3 + (20515584 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((52708516038244259555487339130871 / 200000000000000000000000 : ℝ) +
        (224822645452489449428431339130871 / 1000000000000000000000000 : ℝ) * x +
        (249107449983074527555407339130871 / 1000000000000000000000000 : ℝ) * t +
        (47029768425324622026773 / 625000000000000 : ℝ) * x ^ 2 +
        (55181693189414107867049 / 312500000000000 : ℝ) * x * t +
        (11891172837331135049997 / 125000000000000 : ℝ) * t ^ 2 +
        (7658227234780794658531 / 625000000000000 : ℝ) * x ^ 3 +
        (29060855942025551358529 / 625000000000000 : ℝ) * x ^ 2 * t +
        (32868414480883135049997 / 625000000000000 : ℝ) * x * t ^ 2 +
        (11507412303110378349999 / 625000000000000 : ℝ) * t ^ 3 +
        (371446341154 / 390625 : ℝ) * x ^ 4 + (420026476074 / 78125 : ℝ) * x ^ 3 * t +
        (3778186955499 / 390625 : ℝ) * x ^ 2 * t ^ 2 + (2759973741148 / 390625 : ℝ) * x * t ^ 3 +
        (5657766018 / 3125 : ℝ) * t ^ 4 + (10411098604 / 390625 : ℝ) * x ^ 5 +
        (89111785038 / 390625 : ℝ) * x ^ 4 * t + (231206350011 / 390625 : ℝ) * x ^ 3 * t ^ 2 +
        (265660983937 / 390625 : ℝ) * x ^ 2 * t ^ 3 + (5657766018 / 15625 : ℝ) * x * t ^ 4 +
        (5657766018 / 78125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((522592529345979215806987751 / 4000000000000000000 : ℝ) +
      (1255062186544799951806987751 / 10000000000000000000 : ℝ) * x +
      (1406061233883652015806987751 / 10000000000000000000 : ℝ) * t +
      (4941435140331804799806987751 / 100000000000000000000 : ℝ) * x ^ 2 +
      (5857214757356639087806987751 / 50000000000000000000 : ℝ) * x * t +
      (6381856052034343215806987751 / 100000000000000000000 : ℝ) * t ^ 2 +
      (158482322461835211 / 15625000000 : ℝ) * x ^ 3 +
      (606549738137575157 / 15625000000 : ℝ) * x ^ 2 * t +
      (346307661871474523 / 7812500000 : ℝ) * x * t ^ 2 +
      (2456135880672091 / 156250000 : ℝ) * t ^ 3 +
      (35087005777381783 / 31250000000 : ℝ) * x ^ 4 +
      (99834976584102693 / 15625000000 : ℝ) * x ^ 3 * t +
      (362048443810986333 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (6683831880672091 / 781250000 : ℝ) * x * t ^ 3 +
      (6962135880672091 / 3125000000 : ℝ) * t ^ 4 + (37514592 / 625 : ℝ) * x ^ 5 +
      (323667424 / 625 : ℝ) * x ^ 4 * t + (845959552 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (196250112 / 125 : ℝ) * x ^ 2 * t ^ 3 + (105917568 / 125 : ℝ) * x * t ^ 4 +
      (865152 / 5 : ℝ) * t ^ 5 + (608624 / 625 : ℝ) * x ^ 6 + (10070368 / 625 : ℝ) * x ^ 5 * t +
      (37160624 / 625 : ℝ) * x ^ 4 * t ^ 2 + (12192768 / 125 : ℝ) * x ^ 3 * t ^ 3 +
      (10257792 / 125 : ℝ) * x ^ 2 * t ^ 4 + (865152 / 25 : ℝ) * x * t ^ 5 +
      (144192 / 25 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((165174835641453009412807674407439600638351 / 10000000000000000000000000000000000
            : ℝ) +
          (1375273053522171118534423785624851502888351 / 50000000000000000000000000000000000 : ℝ)
              * x +
          (1542856023926273579623615974786707502888351 / 50000000000000000000000000000000000 : ℝ)
              * t +
          (564888996529522549992415211095013 / 31250000000000000000000000 : ℝ) * x ^ 2 +
          (665713070414584301389428781474169 / 15625000000000000000000000 : ℝ) * x * t +
          (147343124918455758657518414459357 / 6250000000000000000000000 : ℝ) * t ^ 2 +
          (186913904636560503377579941616811 / 31250000000000000000000000 : ℝ) * x ^ 3 +
          (710690000212473053013552715673049 / 31250000000000000000000000 : ℝ) * x ^ 2 * t +
          (817449188604510238624055161084357 / 31250000000000000000000000 : ℝ) * x * t ^ 2 +
          (295491433319460813964914387028119 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (10049190444748825870337 / 9765625000000000 : ℝ) * x ^ 4 +
          (11409420309095704837597 / 1953125000000000 : ℝ) * x ^ 3 * t +
          (207748417323015235223619 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (38718432564051612864847 / 4882812500000000 : ℝ) * x * t ^ 3 +
          (163916309197707724929 / 78125000000000 : ℝ) * t ^ 4 +
          (402121539436846438531 / 4882812500000000 : ℝ) * x ^ 5 +
          (6964029625784230908239 / 9765625000000000 : ℝ) * x ^ 4 * t +
          (36523714205303326890691 / 19531250000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (42543091676053963625497 / 19531250000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (461952564114292819929 / 390625000000000 : ℝ) * x * t ^ 4 +
          (475867764114292819929 / 1953125000000000 : ℝ) * t ^ 5 + (1217248 / 625 : ℝ) * x ^ 6 +
          (20140736 / 625 : ℝ) * x ^ 5 * t + (74321248 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (24385536 / 125 : ℝ) * x ^ 3 * t ^ 3 + (20515584 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (1730304 / 25 : ℝ) * x * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x +
      2 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) (19 / 20) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid2Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid2_OS_O1 hx ht,
      fun _ ht => mixedGrid2_OS_O4 hx ht, mixedGrid2_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid2_OElo_O1 hx ht,
      fun _ ht => mixedGrid2_OElo_O4 hx ht, mixedGrid2_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid2_OEhi_O1 hx ht,
      fun _ ht => mixedGrid2_OEhi_O4 hx ht, mixedGrid2_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid2_OOlo_O6 hx ht,
      fun _ ht => mixedGrid2_OOlo_O4 hx ht, mixedGrid2_OOlo_O3 hx, mixedGrid2_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid2_OOhi_O6 hx ht,
      fun _ ht => mixedGrid2_OOhi_O4 hx ht, mixedGrid2_OOhi_O3 hx, mixedGrid2_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid2_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) (19 / 20)
    Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid2Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid2_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid2_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid2_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid2_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid2_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid2_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid2_iso_sig :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 (51815 /
        100000) +
      (74597769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 /
          20) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2678383842717361 / 2204353800000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815
          / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1
      (51815 / 100000) +
      (74597769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 /
          20) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2678383842717361 / 2204353800000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815
          / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) =
      ((-2707770379827768872638707705711638595911 / 4568743685880000000000000000000000 : ℝ)) +
      √2 * (((1915568347166094383750756108043199474751 / 4568743685880000000000000000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-10704106047416807136289569630737317967 /
        76145728098000000000000000000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((125235638120635988509893202517114312912457871987 /
        456874368588000000000000000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid2_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) (-1)
        ((51815 / 100000) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) (-1)
      ((51815 / 100000) + 3 + t) =
      ((-130041170728059007 / 200000000000000 : ℝ) + (-848101915031 / 2500000000 : ℝ) * t +
      (-12053237 / 250000 : ℝ) * t ^ 2) +
      √2 * (((96756760837299779 / 200000000000000 : ℝ) + (2860394051333 / 10000000000 : ℝ) * t +
        (633267 / 10000 : ℝ) * t ^ 2 + (6 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((679355269904081743120371623 / 20000000000000000000000000 : ℝ) +
      (65280040099359857713921 / 1000000000000000000000 : ℝ) * t +
      (41344530000136279 / 1000000000000000 : ℝ) * t ^ 2 +
      (424264068711 / 50000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 ((51815
        / 100000) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1
      ((51815 / 100000) + 4 + t) =
      ((-9643027929745048941 / 200000000000000 : ℝ) + (-53271824000577 / 2500000000 : ℝ) * t +
      (-589531379 / 250000 : ℝ) * t ^ 2) +
      √2 * (((1701307774351527069 / 40000000000000 : ℝ) + (51260736069931 / 2000000000 : ℝ) * t +
        (269191377 / 50000 : ℝ) * t ^ 2 + (1986 / 5 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((47740694230443942469997479353 / 4000000000000000000000000 : ℝ) +
      (2987616896670387295009647 / 200000000000000000000 : ℝ) * t +
      (26278782042645568349 / 5000000000000000 : ℝ) * t ^ 2 +
      (140431406743341 / 250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid2_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4 + t)
        X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-860188269547241 / 12500000000 : ℝ) + (-865292571 / 31250 : ℝ) * t +
        (-8740329 / 3125 : ℝ) * t ^ 2) +
        √2 * (((1938991014279 / 25000000 : ℝ) + (55457427821 / 1250000 : ℝ) * t +
          (217404 / 25 : ℝ) * t ^ 2 + (2928 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-4921491 / 1000 : ℝ) + (-243144 / 125 : ℝ) * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((1696563 / 400 : ℝ) + (1094893 / 500 : ℝ) * t + (10098 / 25 : ℝ) * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2887874478946838603 / 200000000000000 : ℝ) + (-7287199623 / 1250000 : ℝ) * t +
        (-73608077 / 125000 : ℝ) * t ^ 2) +
        √2 * (((2762838862387857 / 200000000000 : ℝ) + (77304503256443 / 10000000000 : ℝ) * t +
          (37422 / 25 : ℝ) * t ^ 2 + (504 / 5 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((102177085061244212708123 / 2500000000000000000 : ℝ) +
        (4381694371861355669577 / 125000000000000000 : ℝ) * t +
        (5938326332837187 / 625000000000 : ℝ) * t ^ 2 +
        (25880108191371 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((43070600401513431 / 40000000000000 : ℝ) +
        (57583652994397641 / 50000000000000 : ℝ) * t +
        (468436427640613 / 1250000000000 : ℝ) * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((16257495378095480500289146086971008391 / 40000000000000000000000000000 : ℝ) +
      (195319449152964330958586000673 / 500000000000000000000 : ℝ) * t +
      (7932451127460058221826202027 / 50000000000000000000 : ℝ) * t ^ 2 +
      (2755597410391615119 / 78125000000 : ℝ) * t ^ 3 +
      (71997623276682981 / 15625000000 : ℝ) * t ^ 4 + (42825024 / 125 : ℝ) * t ^ 5 +
      (288384 / 25 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((5492903985143070465740926233956229 / 20000000000000000000000000 : ℝ) +
        (253031434118648879641963271130871 / 1000000000000000000000000 : ℝ) * t +
        (1187464171763132707949703 / 12500000000000000 : ℝ) * t ^ 2 +
        (11391764496844732349999 / 625000000000000 : ℝ) * t ^ 3 +
        (280059417891 / 156250 : ℝ) * t ^ 4 + (5657766018 / 78125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((5525203069112264478852098947551 / 40000000000000000000000 : ℝ) +
      (144433169485827252752599787349 / 1000000000000000000000 : ℝ) * t +
      (6424752289488657422418987751 / 100000000000000000000 : ℝ) * t ^ 2 +
      (244193073960537009 / 15625000000 : ℝ) * t ^ 3 +
      (6882927306672091 / 3125000000 : ℝ) * t ^ 4 + (21412512 / 125 : ℝ) * t ^ 5 +
      (144192 / 25 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((18030418820362998640886600400073413020946749 /
            1000000000000000000000000000000000000 : ℝ) +
          (1639920623343697712315763237144655594888351 / 50000000000000000000000000000000000 : ℝ)
              * t +
          (15189242265862922149915244062851343 / 625000000000000000000000000 : ℝ) * t ^ 2 +
          (296719571612806187278514261028119 / 31250000000000000000000000 : ℝ) * t ^ 3 +
          (16195620285656479672971 / 7812500000000000 : ℝ) * t ^ 4 +
          (469108764114292819929 / 1953125000000000 : ℝ) * t ^ 5 + (288384 / 25 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4
      + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20)
          (-779 / 400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 /
          400000000 : ℝ) 1 (51815 / 100000) +
      (74597769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 /
          20) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2678383842717361 / 2204353800000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815
          / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-18484762124986164621958345797134915787733 /
      11815716429000000000000000000000000 : ℝ)) +
        √2 * (((169925242266075443755231614293684779515289 / 153604313577000000000000000000000000
            : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-43173303299 / 702000 : ℝ)) +
        √2 * (((61059403219 / 1404000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-24277067223796420307759 / 140400000000000000 : ℝ)) +
        √2 * (((4291796940194268618977 / 35100000000000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((1991408952624321455109993041435096615633665543727809161013981 /
          35262698250000000000000000000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((123042908811586160966515745600071 / 39000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((381382388161556041896776711425372195751550454845595939 /
            2875472750161440000000000000000000000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((195986971392121262281652810245450550577164239568369 /
            2089733103315000000000000000000000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((305608547389948295317281779742471672474520492247317 /
          9216258814620000000000000000000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((457140086686875758737747225669351037652111423388503655164379654424017 /
            3594340937701800000000000000000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid2Alpha (51815 / 100000) (19 / 20)
          (-779 / 400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid2Alpha (51815 / 100000) (19 / 20) (-514388231 /
          400000000 : ℝ) 1 (51815 / 100000) +
      (74597769 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid2Alpha (51815 / 100000) (19 /
          20) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (2678383842717361 / 2204353800000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid2Alpha (51815
          / 100000) (19 / 20) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) = X ^ 2 *
          M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid2Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-999760523672394319508729215598755400713 /
        2560071892950000000000000000000000 : ℝ) * X ^ 2 +
      (-496938560687486311 / 5850000000000 : ℝ) * X * Y + (-1771441193 / 117000 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid2_casimir_sigma : casimir3d (51815 / 100000) 0 = (-514388231 / 400000000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid2_casimir_eps : casimir3d (19 / 20) 0 = (-779 / 400 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid2_b2_eps : casimir3d_b2 (19 / 20) 0 = (703 / 702 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid2_b1_sigma : rpB1 (51815 / 100000) 0 ((19 / 20) - (51815 / 100000)) = (74597769
    / 103630000 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid2_b2_sigma : rpB2Scalar (51815 / 100000) ((19 / 20) - (51815 / 100000)) =
    (2678383842717361 / 2204353800000000 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid2_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid2Alpha (51815 / 100000) (19 /
    20) := by
  unfold mixedSigmaLead
  rw [mixedGrid2_casimir_sigma, mixedGrid2_b1_sigma, mixedGrid2_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid2_iso_sig

theorem mixedGrid2_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((51815 / 100000) : ℝ) -
    (19 / 20)) :=
  mixedGrid_kappa_p8 (by norm_num)

theorem mixedGrid2_isolated_nonneg (S : MixedCorrelator3DSolution (51815 / 100000) (19 / 20)) (x
    y : ℝ) :
    0 ≤ mixedPair mixedGrid2Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid2Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid2Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid2_kappa_le mixedGrid2_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid2_casimir_sigma, mixedGrid2_casimir_eps, mixedGrid2_b2_eps, mixedGrid2_b1_sigma,
        mixedGrid2_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid2_iso_core X Y
  · rw [mixedGrid2_casimir_eps]; exact mixedGrid2_iso_etail ht X Y
  · rw [mixedGrid2_casimir_sigma]; exact mixedGrid2_iso_sm ht
  · rw [mixedGrid2_casimir_sigma]; exact mixedGrid2_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(51815/100000, 19/20)``. -/
theorem mixedGrid2_excludes (S : MixedCorrelator3DSolution (51815 / 100000) (19 / 20)) : False :=
  S.exclusion mixedGrid2Alpha mixedGrid2Alpha_identity_pos (mixedGrid2_isolated_nonneg S)
    (fun i x y => mixedGrid2_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid2_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid2_excludes_exact (S : MixedCorrelator3DSolutionExact (51815 / 100000) (19 / 20))
    : False :=
  mixedGrid2_excludes S.toSolution

end MixedGrid2

/-! ### Grid point 3: `(Δ_σ, Δ_ε) = (53/100, 19/20)` -/

section MixedGrid3

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(53/100, 19/20)``. -/
def mixedGrid3Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 30, -1521 / 100]
  | ⟨1, _⟩ => ![30, 7 / 4, 1 / 10]
  | ⟨2, _⟩ => ![989 / 50, 1171 / 100, 1 / 50]
  | ⟨3, _⟩ => ![30, 302 / 25, 1 / 50]
  | ⟨4, _⟩ => ![129 / 25, 27 / 25, 0]

theorem mixedGrid3Alpha_identity :
    mixedPair mixedGrid3Alpha (mixedIdentityVec (53 / 100) (19 / 20)) = (58583 / 1562500) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid3Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid3Alpha_identity_pos : 0 < mixedPair mixedGrid3Alpha (mixedIdentityVec (53 / 100)
    (19 / 20)) := by
  rw [mixedGrid3Alpha_identity]; norm_num

theorem mixedGrid3_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (-1) (3 + x + t) =
      ((-67447549 / 156250 : ℝ) + (-164268 / 625 : ℝ) * x + (-164268 / 625 : ℝ) * t +
      (-27378 / 625 : ℝ) * x ^ 2 + (-54756 / 625 : ℝ) * x * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((5004801 / 15625 : ℝ) + (3333267 / 15625 : ℝ) * x + (3333267 / 15625 : ℝ) * t +
        (1332 / 25 : ℝ) * x ^ 2 + (2664 / 25 : ℝ) * x * t + (1332 / 25 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * x ^ 3 + (444 / 25 : ℝ) * x ^ 2 * t + (444 / 25 : ℝ) * x * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((33310255116293837 / 1562500000000000 : ℝ) +
      (60725139840036279 / 1562500000000000 : ℝ) * x +
      (60725139840036279 / 1562500000000000 : ℝ) * t +
      (19715311626921 / 625000000000 : ℝ) * x ^ 2 + (19715311626921 / 312500000000 : ℝ) * x * t +
      (19715311626921 / 625000000000 : ℝ) * t ^ 2 + (5232590180769 / 625000000000 : ℝ) * x ^ 3 +
      (15697770542307 / 625000000000 : ℝ) * x ^ 2 * t +
      (15697770542307 / 625000000000 : ℝ) * x * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-8871673583 / 156250 : ℝ) + (-14174788 / 625 : ℝ) * x + (-566932 / 25 : ℝ) * t +
      (-1417826 / 625 : ℝ) * x ^ 2 + (-566932 / 125 : ℝ) * x * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((168474364 / 3125 : ℝ) + (465674364 / 15625 : ℝ) * x + (465599364 / 15625 : ℝ) * t +
        (142684 / 25 : ℝ) * x ^ 2 + (285264 / 25 : ℝ) * x * t + (28524 / 5 : ℝ) * t ^ 2 +
        (9516 / 25 : ℝ) * x ^ 3 + (28532 / 25 : ℝ) * x ^ 2 * t + (28524 / 25 : ℝ) * x * t ^ 2 +
        (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1520631470511502067 / 78125000000000 : ℝ) +
      (7604832530420602067 / 390625000000000 : ℝ) * x +
      (7603110879991158317 / 390625000000000 : ℝ) * t +
      (3626815198330027 / 625000000000 : ℝ) * x ^ 2 +
      (1812736360349473 / 156250000000 : ℝ) * x * t +
      (725009691326047 / 125000000000 : ℝ) * t ^ 2 +
      (336441406487823 / 625000000000 : ℝ) * x ^ 3 +
      (1008758534038521 / 625000000000 : ℝ) * x ^ 2 * t +
      (1008475691326047 / 625000000000 : ℝ) * x * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x +
          0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-178095020647 / 78125 : ℝ) + (-17413106336 / 15625 : ℝ) * x +
      (-111131268 / 625 : ℝ) * x ^ 2 + (-228384 / 25 : ℝ) * x ^ 3) +
      √2 * (((125932561658 / 78125 : ℝ) + (12349304952 / 15625 : ℝ) * x +
        (79795112 / 625 : ℝ) * x ^ 2 + (171288 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-2021692368 / 3125 : ℝ) + (-5588092368 / 15625 : ℝ) * x + (-1712208 /
        25 : ℝ) * x ^ 2 +
      (-114192 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((25799686992680473 / 3906250000000000 : ℝ) +
      (643102662017523203 / 195312500000000 : ℝ) * x +
      (21450770015414193 / 7812500000000 : ℝ) * x ^ 2 +
      (173172658390407 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((-67447549 / 156250 : ℝ) + (-164268 / 625 : ℝ) * x + (-164268 / 625 : ℝ) * t +
      (-27378 / 625 : ℝ) * x ^ 2 + (-54756 / 625 : ℝ) * x * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((5004801 / 15625 : ℝ) + (3333267 / 15625 : ℝ) * x + (3333267 / 15625 : ℝ) * t +
        (1332 / 25 : ℝ) * x ^ 2 + (2664 / 25 : ℝ) * x * t + (1332 / 25 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * x ^ 3 + (444 / 25 : ℝ) * x ^ 2 * t + (444 / 25 : ℝ) * x * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((33310255116293837 / 1562500000000000 : ℝ) +
      (60725139840036279 / 1562500000000000 : ℝ) * x +
      (60725139840036279 / 1562500000000000 : ℝ) * t +
      (19715311626921 / 625000000000 : ℝ) * x ^ 2 + (19715311626921 / 312500000000 : ℝ) * x * t +
      (19715311626921 / 625000000000 : ℝ) * t ^ 2 + (5232590180769 / 625000000000 : ℝ) * x ^ 3 +
      (15697770542307 / 625000000000 : ℝ) * x ^ 2 * t +
      (15697770542307 / 625000000000 : ℝ) * x * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-8872417583 / 156250 : ℝ) + (-14174788 / 625 : ℝ) * x + (-566932 / 25 : ℝ) * t +
      (-1417826 / 625 : ℝ) * x ^ 2 + (-566932 / 125 : ℝ) * x * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((168504364 / 3125 : ℝ) + (465704364 / 15625 : ℝ) * x + (465629364 / 15625 : ℝ) * t +
        (142684 / 25 : ℝ) * x ^ 2 + (285264 / 25 : ℝ) * x * t + (28524 / 5 : ℝ) * t ^ 2 +
        (9516 / 25 : ℝ) * x ^ 3 + (28532 / 25 : ℝ) * x ^ 2 * t + (28524 / 25 : ℝ) * x * t ^ 2 +
        (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1521320130683279567 / 78125000000000 : ℝ) +
      (7605893190592379567 / 390625000000000 : ℝ) * x +
      (7604171540162935817 / 390625000000000 : ℝ) * t +
      (3626815198330027 / 625000000000 : ℝ) * x ^ 2 +
      (1812736360349473 / 156250000000 : ℝ) * x * t +
      (725009691326047 / 125000000000 : ℝ) * t ^ 2 +
      (336441406487823 / 625000000000 : ℝ) * x ^ 3 +
      (1008758534038521 / 625000000000 : ℝ) * x ^ 2 * t +
      (1008475691326047 / 625000000000 : ℝ) * x * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) 1 (3 + x +
          0 + 2) =
      ((-178119716647 / 78125 : ℝ) + (-17413826336 / 15625 : ℝ) * x +
      (-111131268 / 625 : ℝ) * x ^ 2 + (-228384 / 25 : ℝ) * x ^ 3) +
      √2 * (((125950225658 / 78125 : ℝ) + (12349844952 / 15625 : ℝ) * x +
        (79795112 / 625 : ℝ) * x ^ 2 + (171288 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-2022052368 / 3125 : ℝ) + (-5588452368 / 15625 : ℝ) * x + (-1712208 /
        25 : ℝ) * x ^ 2 +
      (-114192 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((40033105277864473 / 3906250000000000 : ℝ) +
      (643648603563520703 / 195312500000000 : ℝ) * x +
      (21450770015414193 / 7812500000000 : ℝ) * x ^ 2 +
      (173172658390407 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((-67447549 / 156250 : ℝ) + (-164268 / 625 : ℝ) * x + (-164268 / 625 : ℝ) * t +
      (-27378 / 625 : ℝ) * x ^ 2 + (-54756 / 625 : ℝ) * x * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((5004801 / 15625 : ℝ) + (3333267 / 15625 : ℝ) * x + (3333267 / 15625 : ℝ) * t +
        (1332 / 25 : ℝ) * x ^ 2 + (2664 / 25 : ℝ) * x * t + (1332 / 25 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * x ^ 3 + (444 / 25 : ℝ) * x ^ 2 * t + (444 / 25 : ℝ) * x * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((33310255116293837 / 1562500000000000 : ℝ) +
      (60725139840036279 / 1562500000000000 : ℝ) * x +
      (60725139840036279 / 1562500000000000 : ℝ) * t +
      (19715311626921 / 625000000000 : ℝ) * x ^ 2 + (19715311626921 / 312500000000 : ℝ) * x * t +
      (19715311626921 / 625000000000 : ℝ) * t ^ 2 + (5232590180769 / 625000000000 : ℝ) * x ^ 3 +
      (15697770542307 / 625000000000 : ℝ) * x ^ 2 * t +
      (15697770542307 / 625000000000 : ℝ) * x * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-8872417583 / 156250 : ℝ) + (-14177268 / 625 : ℝ) * x + (-566932 / 25 : ℝ) * t +
      (-1418322 / 625 : ℝ) * x ^ 2 + (-566932 / 125 : ℝ) * x * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((168504364 / 3125 : ℝ) + (465829364 / 15625 : ℝ) * x + (465629364 / 15625 : ℝ) * t +
        (142764 / 25 : ℝ) * x ^ 2 + (285304 / 25 : ℝ) * x * t + (28524 / 5 : ℝ) * t ^ 2 +
        (9524 / 25 : ℝ) * x ^ 3 + (5708 / 5 : ℝ) * x ^ 2 * t + (28524 / 25 : ℝ) * x * t ^ 2 +
        (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1521320130683279567 / 78125000000000 : ℝ) +
      (7608762607974785817 / 390625000000000 : ℝ) * x +
      (7604171540162935817 / 390625000000000 : ℝ) * t +
      (3629147625454767 / 625000000000 : ℝ) * x ^ 2 +
      (3626179827480131 / 312500000000 : ℝ) * x * t +
      (725009691326047 / 125000000000 : ℝ) * t ^ 2 +
      (336724249200297 / 625000000000 : ℝ) * x ^ 3 +
      (201808275350199 / 125000000000 : ℝ) * x ^ 2 * t +
      (1008475691326047 / 625000000000 : ℝ) * x * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
          x + 0 + 2) =
      ((-178119716647 / 78125 : ℝ) + (-17417942336 / 15625 : ℝ) * x +
      (-111188196 / 625 : ℝ) * x ^ 2 + (-228576 / 25 : ℝ) * x ^ 3) +
      √2 * (((125950225658 / 78125 : ℝ) + (12352788952 / 15625 : ℝ) * x +
        (79836664 / 625 : ℝ) * x ^ 2 + (171432 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-2022052368 / 3125 : ℝ) + (-5589952368 / 15625 : ℝ) * x + (-1713168 /
        25 : ℝ) * x ^ 2 +
      (-114288 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((40033105277864473 / 3906250000000000 : ℝ) +
      (644241662658736703 / 195312500000000 : ℝ) * x +
      (21473712539709171 / 7812500000000 : ℝ) * x ^ 2 +
      (173318242802673 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-115359049 / 156250 : ℝ) + (-219024 / 625 : ℝ) * x + (-219024 / 625 : ℝ) * t +
      (-27378 / 625 : ℝ) * x ^ 2 + (-54756 / 625 : ℝ) * x * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((9263068 / 15625 : ℝ) + (5275767 / 15625 : ℝ) * x + (5275767 / 15625 : ℝ) * t +
        (1776 / 25 : ℝ) * x ^ 2 + (3552 / 25 : ℝ) * x * t + (1776 / 25 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * x ^ 3 + (444 / 25 : ℝ) * x ^ 2 * t + (444 / 25 : ℝ) * x * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((39101287368888779 / 390625000000000 : ℝ) +
      (198546124330408779 / 1562500000000000 : ℝ) * x +
      (198546124330408779 / 1562500000000000 : ℝ) * t +
      (8853270542307 / 156250000000 : ℝ) * x ^ 2 + (8853270542307 / 78125000000 : ℝ) * x * t +
      (8853270542307 / 156250000000 : ℝ) * t ^ 2 + (5232590180769 / 625000000000 : ℝ) * x ^ 3 +
      (15697770542307 / 625000000000 : ℝ) * x ^ 2 * t +
      (15697770542307 / 625000000000 : ℝ) * x * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-5682681083 / 156250 : ℝ) + (-11339136 / 625 : ℝ) * x + (-2267728 / 125 : ℝ) * t +
      (-1417826 / 625 : ℝ) * x ^ 2 + (-566932 / 125 : ℝ) * x * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((459967456 / 15625 : ℝ) + (305171864 / 15625 : ℝ) * x + (305151864 / 15625 : ℝ) * t +
        (114136 / 25 : ℝ) * x ^ 2 + (9128 : ℝ) * x * t + (114096 / 25 : ℝ) * t ^ 2 +
        (9516 / 25 : ℝ) * x ^ 3 + (28532 / 25 : ℝ) * x ^ 2 * t + (28524 / 25 : ℝ) * x * t ^ 2 +
        (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((256950331950081971 / 48828125000000 : ℝ) +
      (1851247361531664471 / 195312500000000 : ℝ) * x +
      (1851048808141071971 / 195312500000000 : ℝ) * t +
      (1308745489433279 / 312500000000 : ℝ) * x ^ 2 +
      (104668567466417 / 12500000000 : ℝ) * x * t +
      (654143191326047 / 156250000000 : ℝ) * t ^ 2 +
      (336441406487823 / 625000000000 : ℝ) * x ^ 3 +
      (1008758534038521 / 625000000000 : ℝ) * x ^ 2 * t +
      (1008475691326047 / 625000000000 : ℝ) * x * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-178095020647 / 78125 : ℝ) + (-17411459936 / 15625 : ℝ) * x +
      (-111121668 / 625 : ℝ) * x ^ 2 + (-228384 / 25 : ℝ) * x ^ 3) +
      √2 * (((125932561658 / 78125 : ℝ) + (12348127352 / 15625 : ℝ) * x +
        (79787912 / 625 : ℝ) * x ^ 2 + (171288 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-2021692368 / 3125 : ℝ) + (-5587492368 / 15625 : ℝ) * x + (-1712016 /
        25 : ℝ) * x ^ 2 +
      (-114192 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((25799686992680473 / 3906250000000000 : ℝ) +
      (642865438379436803 / 195312500000000 : ℝ) * x +
      (21443490794800893 / 7812500000000 : ℝ) * x ^ 2 +
      (173172658390407 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (x + x ^ 2) (-1) (2 + x + 2) =
      ((-2108732601 / 78125 : ℝ) + (-222441408 / 15625 : ℝ) * x + (-1558404 / 625 : ℝ) * x ^ 2 +
      (-3552 / 25 : ℝ) * x ^ 3) +
      √2 * (((1491572744 / 78125 : ℝ) + (157341006 / 15625 : ℝ) * x + (1105536 / 625 : ℝ) * x ^ 2 +
        (2664 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-111156816 / 15625 : ℝ) + (-63309204 / 15625 : ℝ) * x + (-21312 / 25 :
        ℝ) * x ^ 2 +
      (-1776 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8372535327950541 / 976562500000000 : ℝ) + (3618830106977211 / 781250000000000 : ℝ) * x +
      (3953128818969 / 488281250000 : ℝ) * x ^ 2 + (2693311626921 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((-115359049 / 156250 : ℝ) + (-219024 / 625 : ℝ) * x + (-219024 / 625 : ℝ) * t +
      (-27378 / 625 : ℝ) * x ^ 2 + (-54756 / 625 : ℝ) * x * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((9263068 / 15625 : ℝ) + (5275767 / 15625 : ℝ) * x + (5275767 / 15625 : ℝ) * t +
        (1776 / 25 : ℝ) * x ^ 2 + (3552 / 25 : ℝ) * x * t + (1776 / 25 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * x ^ 3 + (444 / 25 : ℝ) * x ^ 2 * t + (444 / 25 : ℝ) * x * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((39101287368888779 / 390625000000000 : ℝ) +
      (198546124330408779 / 1562500000000000 : ℝ) * x +
      (198546124330408779 / 1562500000000000 : ℝ) * t +
      (8853270542307 / 156250000000 : ℝ) * x ^ 2 + (8853270542307 / 78125000000 : ℝ) * x * t +
      (8853270542307 / 156250000000 : ℝ) * t ^ 2 + (5232590180769 / 625000000000 : ℝ) * x ^ 3 +
      (15697770542307 / 625000000000 : ℝ) * x ^ 2 * t +
      (15697770542307 / 625000000000 : ℝ) * x * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-5682681083 / 156250 : ℝ) + (-11340624 / 625 : ℝ) * x + (-2267728 / 125 : ℝ) * t +
      (-1418322 / 625 : ℝ) * x ^ 2 + (-566932 / 125 : ℝ) * x * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((459967456 / 15625 : ℝ) + (305231864 / 15625 : ℝ) * x + (305151864 / 15625 : ℝ) * t +
        (114192 / 25 : ℝ) * x ^ 2 + (228224 / 25 : ℝ) * x * t + (114096 / 25 : ℝ) * t ^ 2 +
        (9524 / 25 : ℝ) * x ^ 3 + (5708 / 5 : ℝ) * x ^ 2 * t + (28524 / 25 : ℝ) * x * t ^ 2 +
        (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((256950331950081971 / 48828125000000 : ℝ) +
      (1851843021703441971 / 195312500000000 : ℝ) * x +
      (1851048808141071971 / 195312500000000 : ℝ) * t +
      (654743719463469 / 156250000000 : ℝ) * x ^ 2 +
      (163571153170571 / 19531250000 : ℝ) * x * t +
      (654143191326047 / 156250000000 : ℝ) * t ^ 2 +
      (336724249200297 / 625000000000 : ℝ) * x ^ 3 +
      (201808275350199 / 125000000000 : ℝ) * x ^ 2 * t +
      (1008475691326047 / 625000000000 : ℝ) * x * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) 1 (2 + x +
          1 + 2) =
      ((-178095020647 / 78125 : ℝ) + (-17413929536 / 15625 : ℝ) * x +
      (-111168996 / 625 : ℝ) * x ^ 2 + (-228576 / 25 : ℝ) * x ^ 3) +
      √2 * (((125932561658 / 78125 : ℝ) + (12349893752 / 15625 : ℝ) * x +
        (79822264 / 625 : ℝ) * x ^ 2 + (171432 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-2021692368 / 3125 : ℝ) + (-5588392368 / 15625 : ℝ) * x + (-1712784 /
        25 : ℝ) * x ^ 2 +
      (-114288 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((25799686992680473 / 3906250000000000 : ℝ) +
      (643221273836566403 / 195312500000000 : ℝ) * x +
      (21459154098482571 / 7812500000000 : ℝ) * x ^ 2 +
      (173318242802673 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (4 * x + 2 * x ^ 2) (-1) (2 +
          x + 2) =
      ((-2108732601 / 78125 : ℝ) + (-222441408 / 15625 : ℝ) * x + (-1558404 / 625 : ℝ) * x ^ 2 +
      (-3552 / 25 : ℝ) * x ^ 3) +
      √2 * (((1491572744 / 78125 : ℝ) + (157341006 / 15625 : ℝ) * x + (1105536 / 625 : ℝ) * x ^ 2 +
        (2664 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-111156816 / 15625 : ℝ) + (-63309204 / 15625 : ℝ) * x + (-21312 / 25 :
        ℝ) * x ^ 2 +
      (-1776 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8372535327950541 / 976562500000000 : ℝ) + (3618830106977211 / 781250000000000 : ℝ) * x +
      (3953128818969 / 488281250000 : ℝ) * x ^ 2 + (2693311626921 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-601892195563 / 156250 : ℝ) + (-1174544001 / 625 : ℝ) * x +
        (-7226937 / 25 : ℝ) * x ^ 2 + (-13824 : ℝ) * x ^ 3) +
        √2 * (((212988022374 / 78125 : ℝ) + (4169324036 / 3125 : ℝ) * x +
          (25927722 / 125 : ℝ) * x ^ 2 + (10272 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-574810253 / 2500 : ℝ) + (-13254402 / 125 : ℝ) * x + (-404726 / 25 : ℝ) * x ^ 2 +
        (-4032 / 5 : ℝ) * x ^ 3) +
        √2 * (((203237769 / 1250 : ℝ) + (3755163 / 50 : ℝ) * x + (289152 / 25 : ℝ) * x ^ 2 +
          (2996 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2692120219211 / 3906250 : ℝ) + (-26350593114 / 78125 : ℝ) * x +
        (-168495007 / 3125 : ℝ) * x ^ 2 + (-347904 / 125 : ℝ) * x ^ 3) +
        √2 * (((3807591527937 / 7812500 : ℝ) + (74728915143 / 312500 : ℝ) * x +
          (120718422 / 3125 : ℝ) * x ^ 2 + (258512 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((13222604108790223319 / 3906250000000000 : ℝ) +
        (589864815660653133 / 78125000000000 : ℝ) * x +
        (26632554687951057 / 6250000000000 : ℝ) * x ^ 2 +
        (2196255352077 / 3125000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1648280562115253 / 125000000000000 : ℝ) + (884164351001631 / 5000000000000 : ℝ) * x +
        (3278656239383 / 19531250000 : ℝ) * x ^ 2 + (5124595821513 / 125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3136366786993856110502608 / 3814697265625 : ℝ) +
      (229738773635593152169209 / 305175781250 : ℝ) * x +
      (2746619722772372361141 / 9765625000 : ℝ) * x ^ 2 +
      (2675591754927718464 / 48828125 : ℝ) * x ^ 3 + (11432920238646041 / 1953125 : ℝ) * x ^ 4 +
      (126328516427088 / 390625 : ℝ) * x ^ 5 + (111831498496 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((4435492228677789954115209 / 7629394531250 : ℝ) +
        (162449719213635487241533 / 305175781250 : ℝ) * x +
        (242768261654397969468 / 1220703125 : ℝ) * x ^ 2 +
        (1891898947110155683 / 48828125 : ℝ) * x ^ 3 + (8083760074880844 / 1953125 : ℝ) * x ^ 4 +
        (89302605828356 / 390625 : ℝ) * x ^ 5 + (78979682304 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((12556753313266034002274031 / 61035156250000 : ℝ) +
      (230203083427319165025009 / 1220703125000 : ℝ) * x +
      (6896453177795962996239 / 97656250000 : ℝ) * x ^ 2 +
      (674893976928600966 / 48828125 : ℝ) * x ^ 3 + (14537046559466308 / 9765625 : ℝ) * x ^ 4 +
      (32544234028872 / 390625 : ℝ) * x ^ 5 + (29343145856 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((15418024464640528476958588129 / 381469726562500000000000 : ℝ) +
          (8875942348874328678828883573 / 15258789062500000000000 : ℝ) * x +
          (16214993505504338078082327 / 15258789062500000000 : ℝ) * x ^ 2 +
          (2130263604699463408399723 / 2441406250000000000 : ℝ) * x ^ 3 +
          (9463821544838159236891 / 24414062500000000 : ℝ) * x ^ 4 +
          (444501359396380264409 / 4882812500000000 : ℝ) * x ^ 5 +
          (6707061973609076 / 762939453125 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-730768464 / 625 : ℝ) * X ^ 2 + (-6144751764 / 15625 : ℝ) * X * Y +
      (-1569492 / 25 : ℝ) * Y ^ 2 + (-2002414464 / 3125 : ℝ) * x * X ^ 2 +
      (-17010451764 / 78125 : ℝ) * x * X * Y + (-4039092 / 125 : ℝ) * x * Y ^ 2 +
      (-14493168 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-5216544 / 125 : ℝ) * x ^ 2 * X * Y +
      (-149184 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-6912 : ℝ) * x ^ 3 * X ^ 2 +
      (-347904 / 125 : ℝ) * x ^ 3 * X * Y + (-2016 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2278647809 / 31250 : ℝ) + (-17798391 / 625 : ℝ) * x + (-3653676 / 125 : ℝ) * t +
        (-66807 / 25 : ℝ) * x ^ 2 + (-3653676 / 625 : ℝ) * x * t + (-1826838 / 625 : ℝ) * t ^ 2) +
        √2 * (((10149562 / 125 : ℝ) + (27811312 / 625 : ℝ) * x + (28952062 / 625 : ℝ) * t +
          (201294 / 25 : ℝ) * x ^ 2 + (442134 / 25 : ℝ) * x * t + (45126 / 5 : ℝ) * t ^ 2 +
          (480 : ℝ) * x ^ 3 + (42084 / 25 : ℝ) * x ^ 2 * t + (45126 / 25 : ℝ) * x * t ^ 2 +
          (15042 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2511879 / 500 : ℝ) + (-49294 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-994 / 5 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43597 / 10 : ℝ) + (112197 / 50 : ℝ) * x + (111597 / 50 : ℝ) * t +
          (2072 / 5 : ℝ) * x ^ 2 + (4092 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (412 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11135607273 / 781250 : ℝ) + (-3558142 / 625 : ℝ) * x + (-711554 / 125 : ℝ) * t +
        (-355901 / 625 : ℝ) * x ^ 2 + (-711554 / 625 : ℝ) * x * t + (-355777 / 625 : ℝ) * t ^ 2) +
        √2 * (((170687549 / 12500 : ℝ) + (472512549 / 62500 : ℝ) * x + (472437549 / 62500 : ℝ) * t +
          (36226 / 25 : ℝ) * x ^ 2 + (72426 / 25 : ℝ) * x * t + (7242 / 5 : ℝ) * t ^ 2 +
          (2416 / 25 : ℝ) * x ^ 3 + (7244 / 25 : ℝ) * x ^ 2 * t + (7242 / 25 : ℝ) * x * t ^ 2 +
          (2414 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((261952849825759097 / 6250000000000 : ℝ) +
        (134579647610647059 / 3906250000000 : ℝ) * x +
        (1133800936948855347 / 31250000000000 : ℝ) * t +
        (10893285241185339 / 1250000000000 : ℝ) * x ^ 2 +
        (23956242959244879 / 1250000000000 : ℝ) * x * t +
        (2460154860775431 / 250000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (1487894088969477 / 625000000000 : ℝ) * x ^ 2 * t +
        (3190890060775431 / 1250000000000 : ℝ) * x * t ^ 2 +
        (1063630020258477 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1141788867864489 / 1000000000000 : ℝ) + (6008251905722689 / 5000000000000 : ℝ) * x +
        (5958199091980489 / 5000000000000 : ℝ) * t + (24203131265383 / 62500000000 : ℝ) * x ^ 2 +
        (95554047430451 / 125000000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (14566399692411 / 125000000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((76022034012522207899 / 152587890625 : ℝ) + (113282360993264139 / 244140625 : ℝ) * x +
      (94008451609276131 / 195312500 : ℝ) * t + (69989104043058013 / 390625000 : ℝ) * x ^ 2 +
      (372214100175976131 / 976562500 : ℝ) * x * t +
      (383111685926776131 / 1953125000 : ℝ) * t ^ 2 + (14490537248872 / 390625 : ℝ) * x ^ 3 +
      (47532057874596 / 390625 : ℝ) * x ^ 2 * t + (50094333688068 / 390625 : ℝ) * x * t ^ 2 +
      (682623374908 / 15625 : ℝ) * t ^ 3 + (344098055713 / 78125 : ℝ) * x ^ 4 +
      (7773783697852 / 390625 : ℝ) * x ^ 3 * t + (12603790573466 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (1756253734908 / 78125 : ℝ) * x * t ^ 3 + (445728593727 / 78125 : ℝ) * t ^ 4 +
      (180363536 / 625 : ℝ) * x ^ 5 + (212345984 / 125 : ℝ) * x ^ 4 * t +
      (2362697616 / 625 : ℝ) * x ^ 3 * t ^ 2 + (2526946336 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (1309684944 / 625 : ℝ) * x * t ^ 4 + (52813968 / 125 : ℝ) * t ^ 5 +
      (5125888 / 625 : ℝ) * x ^ 6 + (38351584 / 625 : ℝ) * x ^ 5 * t +
      (22116944 / 125 : ℝ) * x ^ 4 * t ^ 2 + (161827552 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (128480168 / 625 : ℝ) * x ^ 2 * t ^ 4 + (52813968 / 625 : ℝ) * x * t ^ 5 +
      (8802328 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((821634046815988999 / 2441406250 : ℝ) + (3667298021024820249 / 12207031250 : ℝ) * x +
        (3802284787409988999 / 12207031250 : ℝ) * t + (1046483166884888 / 9765625 : ℝ) * x ^ 2 +
        (2226709285363493 / 9765625 : ℝ) * x * t + (228803490798512 / 1953125 : ℝ) * t ^ 2 +
        (37322165030459 / 1953125 : ℝ) * x ^ 3 + (613143810151303 / 9765625 : ℝ) * x ^ 2 * t +
        (645546445048512 / 9765625 : ℝ) * x * t ^ 2 + (219154922349504 / 9765625 : ℝ) * t ^ 3 +
        (26582184804 / 15625 : ℝ) * x ^ 4 + (120599600624 / 15625 : ℝ) * x ^ 3 * t +
        (39117422232 / 3125 : ℝ) * x ^ 2 * t ^ 2 + (27180064144 / 3125 : ℝ) * x * t ^ 3 +
        (1371716084 / 625 : ℝ) * t ^ 4 + (940408868 / 15625 : ℝ) * x ^ 5 +
        (5579748084 / 15625 : ℝ) * x ^ 4 * t + (2489174632 / 3125 : ℝ) * x ^ 3 * t ^ 2 +
        (2658679656 / 3125 : ℝ) * x ^ 2 * t ^ 3 + (1371716084 / 3125 : ℝ) * x * t ^ 4 +
        (1371716084 / 15625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((26177067430622599 / 156250000 : ℝ) + (66300502200572599 / 390625000 :
          ℝ) * x +
      (69041025051122599 / 390625000 : ℝ) * t + (280750863587422599 / 3906250000 : ℝ) * x ^ 2 +
      (299618272332022599 / 1953125000 : ℝ) * x * t +
      (309265043033122599 / 3906250000 : ℝ) * t ^ 2 + (6376769798878 / 390625 : ℝ) * x ^ 3 +
      (20966696229136 / 390625 : ℝ) * x ^ 2 * t + (22139430164898 / 390625 : ℝ) * x * t ^ 2 +
      (1511041571928 / 78125 : ℝ) * t ^ 3 + (819818278308 / 390625 : ℝ) * x ^ 4 +
      (741610503516 / 78125 : ℝ) * x ^ 3 * t + (6016958755718 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (4195117471928 / 390625 : ℝ) * x * t ^ 3 + (1065442267982 / 390625 : ℝ) * t ^ 4 +
      (90181768 / 625 : ℝ) * x ^ 5 + (106172992 / 125 : ℝ) * x ^ 4 * t +
      (1181348808 / 625 : ℝ) * x ^ 3 * t ^ 2 + (1263473168 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (654842472 / 625 : ℝ) * x * t ^ 4 + (26406984 / 125 : ℝ) * t ^ 5 +
      (2562944 / 625 : ℝ) * x ^ 6 + (19175792 / 625 : ℝ) * x ^ 5 * t +
      (11058472 / 125 : ℝ) * x ^ 4 * t ^ 2 + (80913776 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (64240084 / 625 : ℝ) * x ^ 2 * t ^ 4 + (26406984 / 625 : ℝ) * x * t ^ 5 +
      (4401164 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2719326594000991388265987119 / 122070312500000000000 : ℝ) +
          (23888772552028588363127568369 / 610351562500000000000 : ℝ) * x +
          (24914275559669833581379987119 / 610351562500000000000 : ℝ) * t +
          (1686105710409180119579291 / 61035156250000000 : ℝ) * x ^ 2 +
          (28654926546061594063490333 / 488281250000000000 : ℝ) * x * t +
          (186045894123852889615067 / 6103515625000000 : ℝ) * t ^ 2 +
          (983558714045015820173379 / 97656250000000000 : ℝ) * x ^ 3 +
          (16059257742978968878560943 / 488281250000000000 : ℝ) * x ^ 2 * t +
          (265170159740546041063923 / 7629394531250000 : ℝ) * x * t ^ 2 +
          (91177926459762241198391 / 7629394531250000 : ℝ) * t ^ 3 +
          (390334060938645724081 / 195312500000000 : ℝ) * x ^ 4 +
          (438742990918774028359 / 48828125000000 : ℝ) * x ^ 3 * t +
          (284437097136804182299 / 19531250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (99411668929740170929 / 9765625000000 : ℝ) * x * t ^ 3 +
          (20324115751105208501 / 7812500000000 : ℝ) * t ^ 4 +
          (39739367808649710177 / 195312500000000 : ℝ) * x ^ 5 +
          (233153657311792256501 / 195312500000000 : ℝ) * x ^ 4 * t +
          (51832897226833465349 / 19531250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (55467442827881294117 / 19531250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (57606565378405208501 / 39062500000000 : ℝ) * x * t ^ 4 +
          (58273081378405208501 / 195312500000000 : ℝ) * t ^ 5 + (5125888 / 625 : ℝ) * x ^ 6 +
          (38351584 / 625 : ℝ) * x ^ 5 * t + (22116944 / 125 : ℝ) * x ^ 4 * t ^ 2 +
          (161827552 / 625 : ℝ) * x ^ 3 * t ^ 3 + (128480168 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (52813968 / 625 : ℝ) * x * t ^ 5 + (8802328 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) ((3 + x) * x) (3 + x + 2 + t) X Y = X
      ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-48433890981 / 15625 : ℝ) + (-969583974 / 625 : ℝ) * x + (-6033582 / 25 : ℝ) *
      x ^ 2 +
        (-11520 : ℝ) * x ^ 3) +
        √2 * (((34263809854 / 15625 : ℝ) + (688376808 / 625 : ℝ) * x + (4340808 / 25 : ℝ) * x ^ 2 +
          (8640 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-48185831 / 250 : ℝ) + (-2216888 / 25 : ℝ) * x + (-13524 : ℝ) * x ^ 2 +
        (-672 : ℝ) * x ^ 3) +
        √2 * (((17037457 / 125 : ℝ) + (1570701 / 25 : ℝ) * x + (9680 : ℝ) * x ^ 2 +
          (504 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-224709227207 / 390625 : ℝ) + (-4400841494 / 15625 : ℝ) * x +
        (-28141818 / 625 : ℝ) * x ^ 2 + (-57984 / 25 : ℝ) * x ^ 3) +
        √2 * (((158903375588 / 390625 : ℝ) + (6242913141 / 31250 : ℝ) * x +
          (20210312 / 625 : ℝ) * x ^ 2 + (43488 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1122680649682479699 / 781250000000000 : ℝ) +
        (49098048682118937 / 7812500000000 : ℝ) * x +
        (1315594315552437 / 312500000000 : ℝ) * x ^ 2 + (218376618399 / 312500000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((168725769569309 / 12500000000000 : ℝ) + (441865662812137 / 2500000000000 : ℝ) * x +
        (206984104677 / 1250000000 : ℝ) * x ^ 2 + (509545442931 / 12500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((162768210452529171684701 / 305175781250 : ℝ) +
      (3055192845550915944793 / 6103515625 : ℝ) * x +
      (18615202828425702869 / 97656250 : ℝ) * x ^ 2 + (73611170828275536 / 1953125 : ℝ) * x ^ 3 +
      (317976348429476 / 78125 : ℝ) * x ^ 4 + (3537558937152 / 15625 : ℝ) * x ^ 5 +
      (3137043456 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((57547250733633440148318 / 152587890625 : ℝ) +
        (2160346386767591547744 / 6103515625 : ℝ) * x +
        (6581447321318491442 / 48828125 : ℝ) * x ^ 2 +
        (52050100994478188 / 1953125 : ℝ) * x ^ 3 + (224824605953136 / 78125 : ℝ) * x ^ 4 +
        (2500445465616 / 15625 : ℝ) * x ^ 5 + (2214383616 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((20356606839528167998006 / 152587890625 : ℝ) +
      (765154274204508916842 / 6103515625 : ℝ) * x +
      (46752232895749206471 / 976562500 : ℝ) * x ^ 2 +
      (18590273017596624 / 1953125 : ℝ) * x ^ 3 + (405482021706848 / 390625 : ℝ) * x ^ 4 +
      (916342423488 / 15625 : ℝ) * x ^ 5 + (830393856 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((69026944249227579641373079 / 3814697265625000000000 : ℝ) +
          (2634289935951445593605827 / 9536743164062500000 : ℝ) * x +
          (733807867978343540921201 / 1220703125000000000 : ℝ) * x ^ 2 +
          (15150982946962991407907 / 24414062500000000 : ℝ) * x ^ 3 +
          (82317293161819085551 / 244140625000000 : ℝ) * x ^ 4 +
          (4359524019621371481 / 48828125000000 : ℝ) * x ^ 5 +
          (265239938512404 / 30517578125 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 +
          x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-116319144 / 125 : ℝ) * X ^ 2 + (-1024305294 / 3125 : ℝ) * X * Y +
      (-263022 / 5 : ℝ) * Y ^ 2 + (-328260144 / 625 : ℝ) * x * X ^ 2 +
      (-2835255294 / 15625 : ℝ) * x * X * Y + (-674622 / 25 : ℝ) * x * Y ^ 2 +
      (-2415528 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-869424 / 25 : ℝ) * x ^ 2 * X * Y +
      (-24864 / 5 : ℝ) * x ^ 2 * Y ^ 2 + (-5760 : ℝ) * x ^ 3 * X ^ 2 +
      (-57984 / 25 : ℝ) * x ^ 3 * X * Y + (-336 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2231648909 / 31250 : ℝ) + (-17798391 / 625 : ℝ) * x + (-3653676 / 125 : ℝ) * t +
        (-66807 / 25 : ℝ) * x ^ 2 + (-3653676 / 625 : ℝ) * x * t + (-1826838 / 625 : ℝ) * t ^ 2) +
        √2 * (((9693262 / 125 : ℝ) + (27355012 / 625 : ℝ) * x + (28495762 / 625 : ℝ) * t +
          (201294 / 25 : ℝ) * x ^ 2 + (442134 / 25 : ℝ) * x * t + (45126 / 5 : ℝ) * t ^ 2 +
          (480 : ℝ) * x ^ 3 + (42084 / 25 : ℝ) * x ^ 2 * t + (45126 / 25 : ℝ) * x * t ^ 2 +
          (15042 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2518839 / 500 : ℝ) + (-49294 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-994 / 5 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43837 / 10 : ℝ) + (112437 / 50 : ℝ) * x + (111837 / 50 : ℝ) * t +
          (2072 / 5 : ℝ) * x ^ 2 + (4092 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (28 : ℝ) * x ^ 3 + (412 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11136537273 / 781250 : ℝ) + (-3558142 / 625 : ℝ) * x + (-711554 / 125 : ℝ) * t +
        (-355901 / 625 : ℝ) * x ^ 2 + (-711554 / 625 : ℝ) * x * t + (-355777 / 625 : ℝ) * t ^ 2) +
        √2 * (((170717549 / 12500 : ℝ) + (472542549 / 62500 : ℝ) * x + (472467549 / 62500 : ℝ) * t +
          (36226 / 25 : ℝ) * x ^ 2 + (72426 / 25 : ℝ) * x * t + (7242 / 5 : ℝ) * t ^ 2 +
          (2416 / 25 : ℝ) * x ^ 3 + (7244 / 25 : ℝ) * x ^ 2 * t + (7242 / 25 : ℝ) * x * t ^ 2 +
          (2414 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((239087347400287547 / 6250000000000 : ℝ) +
        (522185949229852461 / 15625000000000 : ℝ) * x +
        (1101535654523383797 / 31250000000000 : ℝ) * t +
        (10893285241185339 / 1250000000000 : ℝ) * x ^ 2 +
        (23956242959244879 / 1250000000000 : ℝ) * x * t +
        (2460154860775431 / 250000000000 : ℝ) * t ^ 2 + (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (1487894088969477 / 625000000000 : ℝ) * x ^ 2 * t +
        (3190890060775431 / 1250000000000 : ℝ) * x * t ^ 2 +
        (1063630020258477 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1161809993361369 / 1000000000000 : ℝ) + (6042193031219569 / 5000000000000 : ℝ) * x +
        (5992140217477369 / 5000000000000 : ℝ) * t + (24203131265383 / 62500000000 : ℝ) * x ^ 2 +
        (95554047430451 / 125000000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (989949493659 / 25000000000 : ℝ) * x ^ 3 +
        (14566399692411 / 125000000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((141413693711923103923 / 305175781250 : ℝ) + (107768563329029139 / 244140625 : ℝ) * x +
      (89635727408956131 / 195312500 : ℝ) * t + (67728604782282013 / 390625000 : ℝ) * x ^ 2 +
      (361107766475656131 / 976562500 : ℝ) * x * t +
      (372073801726456131 / 1953125000 : ℝ) * t ^ 2 + (14212066268872 / 390625 : ℝ) * x ^ 3 +
      (46717636114596 / 390625 : ℝ) * x ^ 2 * t + (49291776508068 / 390625 : ℝ) * x * t ^ 2 +
      (671959118908 / 15625 : ℝ) * t ^ 3 + (341249459713 / 78125 : ℝ) * x ^ 4 +
      (7718637097852 / 390625 : ℝ) * x ^ 3 * t + (12522895993466 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (1745589478908 / 78125 : ℝ) * x * t ^ 3 + (443062529727 / 78125 : ℝ) * t ^ 4 +
      (180363536 / 625 : ℝ) * x ^ 5 + (212345984 / 125 : ℝ) * x ^ 4 * t +
      (2362697616 / 625 : ℝ) * x ^ 3 * t ^ 2 + (2526946336 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (1309684944 / 625 : ℝ) * x * t ^ 4 + (52813968 / 125 : ℝ) * t ^ 5 +
      (5125888 / 625 : ℝ) * x ^ 6 + (38351584 / 625 : ℝ) * x ^ 5 * t +
      (22116944 / 125 : ℝ) * x ^ 4 * t ^ 2 + (161827552 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (128480168 / 625 : ℝ) * x ^ 2 * t ^ 4 + (52813968 / 625 : ℝ) * x * t ^ 5 +
      (8802328 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((767427146811921499 / 2441406250 : ℝ) + (3512710803770752749 / 12207031250 : ℝ) * x +
        (3648758537405921499 / 12207031250 : ℝ) * t + (1022193843524888 / 9765625 : ℝ) * x ^ 2 +
        (2178866242603493 / 9765625 : ℝ) * x * t + (224036161998512 / 1953125 : ℝ) * t ^ 2 +
        (36993026126459 / 1953125 : ℝ) * x ^ 3 + (608319896431303 / 9765625 : ℝ) * x ^ 2 * t +
        (640779116248512 / 9765625 : ℝ) * x * t ^ 2 + (217565812749504 / 9765625 : ℝ) * t ^ 3 +
        (26582184804 / 15625 : ℝ) * x ^ 4 + (120599600624 / 15625 : ℝ) * x ^ 3 * t +
        (39117422232 / 3125 : ℝ) * x ^ 2 * t ^ 2 + (27180064144 / 3125 : ℝ) * x * t ^ 3 +
        (1371716084 / 625 : ℝ) * t ^ 4 + (940408868 / 15625 : ℝ) * x ^ 5 +
        (5579748084 / 15625 : ℝ) * x ^ 4 * t + (2489174632 / 3125 : ℝ) * x ^ 3 * t ^ 2 +
        (2658679656 / 3125 : ℝ) * x ^ 2 * t ^ 3 + (1371716084 / 3125 : ℝ) * x * t ^ 4 +
        (1371716084 / 15625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((23970959250182599 / 156250000 : ℝ) + (62393879270132599 / 390625000 :
          ℝ) * x +
      (65168626870682599 / 390625000 : ℝ) * t + (269962323906982599 / 3906250000 : ℝ) * x ^ 2 +
      (289012264651582599 / 1953125000 : ℝ) * x * t +
      (298727484852682599 / 3906250000 : ℝ) * t ^ 2 + (6237534308878 / 390625 : ℝ) * x ^ 3 +
      (20559485349136 / 390625 : ℝ) * x ^ 2 * t + (21738151574898 / 390625 : ℝ) * x * t ^ 2 +
      (1484380931928 / 78125 : ℝ) * t ^ 3 + (812696788308 / 390625 : ℝ) * x ^ 4 +
      (736095843516 / 78125 : ℝ) * x ^ 3 * t + (5976511465718 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (4168456831928 / 390625 : ℝ) * x * t ^ 3 + (1058777107982 / 390625 : ℝ) * t ^ 4 +
      (90181768 / 625 : ℝ) * x ^ 5 + (106172992 / 125 : ℝ) * x ^ 4 * t +
      (1181348808 / 625 : ℝ) * x ^ 3 * t ^ 2 + (1263473168 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (654842472 / 625 : ℝ) * x * t ^ 4 + (26406984 / 125 : ℝ) * t ^ 5 +
      (2562944 / 625 : ℝ) * x ^ 6 + (19175792 / 625 : ℝ) * x ^ 5 * t +
      (11058472 / 125 : ℝ) * x ^ 4 * t ^ 2 + (80913776 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (64240084 / 625 : ℝ) * x ^ 2 * t ^ 4 + (26406984 / 625 : ℝ) * x * t ^ 5 +
      (4401164 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2300183526768903421515019619 / 122070312500000000000 : ℝ) +
          (21035245352005378399126600869 / 610351562500000000000 : ℝ) * x +
          (22105457680524573014629019619 / 610351562500000000000 : ℝ) * t +
          (1547592016642588564559291 / 61035156250000000 : ℝ) * x ^ 2 +
          (26484773692737507431930333 / 488281250000000000 : ℝ) * x * t +
          (172621321764367797565067 / 6103515625000000 : ℝ) * t ^ 2 +
          (937214604142200261749379 / 97656250000000000 : ℝ) * x ^ 3 +
          (15382332753307716771240943 / 488281250000000000 : ℝ) * x ^ 2 * t +
          (254762418760299768051423 / 7629394531250000 : ℝ) * x * t ^ 2 +
          (87726504856971816860891 / 7629394531250000 : ℝ) * t ^ 3 +
          (383212570938645724081 / 195312500000000 : ℝ) * x ^ 4 +
          (431849665918774028359 / 48828125000000 : ℝ) * x ^ 3 * t +
          (280392368136804182299 / 19531250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (98078636929740170929 / 9765625000000 : ℝ) * x * t ^ 3 +
          (20057509351105208501 / 7812500000000 : ℝ) * t ^ 4 +
          (39739367808649710177 / 195312500000000 : ℝ) * x ^ 5 +
          (233153657311792256501 / 195312500000000 : ℝ) * x ^ 4 * t +
          (51832897226833465349 / 19531250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (55467442827881294117 / 19531250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (57606565378405208501 / 39062500000000 : ℝ) * x * t ^ 4 +
          (58273081378405208501 / 195312500000000 : ℝ) * t ^ 5 + (5125888 / 625 : ℝ) * x ^ 6 +
          (38351584 / 625 : ℝ) * x ^ 5 * t + (22116944 / 125 : ℝ) * x ^ 4 * t ^ 2 +
          (161827552 / 625 : ℝ) * x ^ 3 * t ^ 3 + (128480168 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (52813968 / 625 : ℝ) * x * t ^ 5 + (8802328 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-48433890981 / 15625 : ℝ) + (-909854304 / 625 : ℝ) * x +
        (-129767616 / 625 : ℝ) * x ^ 2 + (-214992 / 25 : ℝ) * x ^ 3) +
        √2 * (((34263809854 / 15625 : ℝ) + (645515028 / 625 : ℝ) * x + (93103344 / 625 : ℝ) * x ^
            2 +
          (161244 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-48185831 / 250 : ℝ) + (-2234108 / 25 : ℝ) * x + (-343944 / 25 : ℝ) * x ^ 2 +
        (-3456 / 5 : ℝ) * x ^ 3) +
        √2 * (((17037457 / 125 : ℝ) + (1582981 / 25 : ℝ) * x + (246256 / 25 : ℝ) * x ^ 2 +
          (2592 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-224709227207 / 390625 : ℝ) + (-4401870494 / 15625 : ℝ) * x +
        (-1126242 / 25 : ℝ) * x ^ 2 + (-58032 / 25 : ℝ) * x ^ 3) +
        √2 * (((158903375588 / 390625 : ℝ) + (6244385141 / 31250 : ℝ) * x +
          (808828 / 25 : ℝ) * x ^ 2 + (43524 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1122680649682479699 / 781250000000000 : ℝ) +
        (76045082781257409 / 15625000000000 : ℝ) * x +
        (11877473667497283 / 3906250000000 : ℝ) * x ^ 2 +
        (326036291269707 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((168725769569309 / 12500000000000 : ℝ) + (456519917402497 / 2500000000000 : ℝ) * x +
        (26966093843667 / 156250000000 : ℝ) * x ^ 2 + (655129855197 / 15625000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((162768210452529171684701 / 305175781250 : ℝ) +
      (2853913894533093413668 / 6103515625 : ℝ) * x +
      (79914989258776559847 / 488281250 : ℝ) * x ^ 2 +
      (282039885954677504 / 9765625 : ℝ) * x ^ 3 + (1027811798475916 / 390625 : ℝ) * x ^ 4 +
      (340274328192 / 3125 : ℝ) * x ^ 5 + (738116064 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((57547250733633440148318 / 152587890625 : ℝ) +
        (2018020722061443052244 / 6103515625 : ℝ) * x +
        (28254151192655780746 / 244140625 : ℝ) * x ^ 2 +
        (199430741687703032 / 9765625 : ℝ) * x ^ 3 + (726749765658576 / 390625 : ℝ) * x ^ 4 +
        (240568065936 / 3125 : ℝ) * x ^ 5 + (521023104 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((20356606839528167998006 / 152587890625 : ℝ) +
      (714443507756578068342 / 6103515625 : ℝ) * x +
      (40089655498463647319 / 976562500 : ℝ) * x ^ 2 +
      (71052609675250576 / 9765625 : ℝ) * x ^ 3 + (261199836434216 / 390625 : ℝ) * x ^ 4 +
      (87826081248 / 3125 : ℝ) * x ^ 5 + (195383664 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((69026944249227579641373079 / 3814697265625000000000 : ℝ) +
          (20252874002218881403837741 / 76293945312500000000 : ℝ) * x +
          (2270479985563539978151613 / 6103515625000000000 : ℝ) * x ^ 2 +
          (13914402658910473455399 / 61035156250000000 : ℝ) * x ^ 3 +
          (101323203347025756341 / 1220703125000000 : ℝ) * x ^ 4 +
          (186583343070971601 / 9765625000000 : ℝ) * x ^ 5 +
          (499267191357333 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-116319144 / 125 : ℝ) * X ^ 2 + (-1024305294 / 3125 : ℝ) * X * Y +
      (-263022 / 5 : ℝ) * Y ^ 2 + (-305445144 / 625 : ℝ) * x * X ^ 2 +
      (-2836005294 / 15625 : ℝ) * x * X * Y + (-680622 / 25 : ℝ) * x * Y ^ 2 +
      (-2050488 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-869904 / 25 : ℝ) * x ^ 2 * X * Y +
      (-25344 / 5 : ℝ) * x ^ 2 * Y ^ 2 + (-107496 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-58032 / 25 : ℝ) * x ^ 3 * X * Y + (-1728 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2231648909 / 31250 : ℝ) + (-17015076 / 625 : ℝ) * x + (-3653676 / 125 : ℝ) * t +
        (-1513512 / 625 : ℝ) * x ^ 2 + (-3653676 / 625 : ℝ) * x * t +
        (-1826838 / 625 : ℝ) * t ^ 2) +
        √2 * (((9693262 / 125 : ℝ) + (25453762 / 625 : ℝ) * x + (28495762 / 625 : ℝ) * t +
          (170874 / 25 : ℝ) * x ^ 2 + (426924 / 25 : ℝ) * x * t + (45126 / 5 : ℝ) * t ^ 2 +
          (8958 / 25 : ℝ) * x ^ 3 + (39042 / 25 : ℝ) * x ^ 2 * t + (45126 / 25 : ℝ) * x * t ^ 2 +
          (15042 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2518839 / 500 : ℝ) + (-49584 / 25 : ℝ) * x + (-9824 / 5 : ℝ) * t +
        (-5028 / 25 : ℝ) * x ^ 2 + (-9824 / 25 : ℝ) * x * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((43837 / 10 : ℝ) + (113437 / 50 : ℝ) * x + (111837 / 50 : ℝ) * t +
          (2112 / 5 : ℝ) * x ^ 2 + (4112 / 5 : ℝ) * x * t + (408 : ℝ) * t ^ 2 +
          (144 / 5 : ℝ) * x ^ 3 + (416 / 5 : ℝ) * x ^ 2 * t + (408 / 5 : ℝ) * x * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11136537273 / 781250 : ℝ) + (-3558762 / 625 : ℝ) * x + (-711554 / 125 : ℝ) * t +
        (-14241 / 25 : ℝ) * x ^ 2 + (-711554 / 625 : ℝ) * x * t + (-355777 / 625 : ℝ) * t ^ 2) +
        √2 * (((170717549 / 12500 : ℝ) + (472667549 / 62500 : ℝ) * x + (472467549 / 62500 : ℝ) * t +
          (36246 / 25 : ℝ) * x ^ 2 + (72436 / 25 : ℝ) * x * t + (7242 / 5 : ℝ) * t ^ 2 +
          (2418 / 25 : ℝ) * x ^ 3 + (7246 / 25 : ℝ) * x ^ 2 * t + (7242 / 25 : ℝ) * x * t ^ 2 +
          (2414 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((239087347400287547 / 6250000000000 : ℝ) +
        (949098971686906797 / 31250000000000 : ℝ) * x +
        (1101535654523383797 / 31250000000000 : ℝ) * t +
        (9055592412820569 / 1250000000000 : ℝ) * x ^ 2 +
        (11440366772531247 / 625000000000 : ℝ) * x * t +
        (2460154860775431 / 250000000000 : ℝ) * t ^ 2 +
        (633426254585523 / 1250000000000 : ℝ) * x ^ 3 +
        (2760686295102477 / 1250000000000 : ℝ) * x ^ 2 * t +
        (3190890060775431 / 1250000000000 : ℝ) * x * t ^ 2 +
        (1063630020258477 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1161809993361369 / 1000000000000 : ℝ) + (6125614387456569 / 5000000000000 : ℝ) * x +
        (5992140217477369 / 5000000000000 : ℝ) * t + (3095654755821 / 7812500000 : ℝ) * x ^ 2 +
        (24065288552909 / 31250000000 : ℝ) * x * t + (4756489168087 / 12500000000 : ℝ) * t ^ 2 +
        (1272792206133 / 31250000000 : ℝ) * x ^ 3 +
        (1838477631081 / 15625000000 : ℝ) * x ^ 2 * t +
        (7212489168087 / 62500000000 : ℝ) * x * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((141413693711923103923 / 305175781250 : ℝ) + (402566947101676391 / 976562500 : ℝ) * x +
      (89635727408956131 / 195312500 : ℝ) * t + (290101298864983999 / 1953125000 : ℝ) * x ^ 2 +
      (342831041057656131 / 976562500 : ℝ) * x * t +
      (372073801726456131 / 1953125000 : ℝ) * t ^ 2 + (10810826623836 / 390625 : ℝ) * x ^ 3 +
      (41529809797716 / 390625 : ℝ) * x ^ 2 * t + (47449847491348 / 390625 : ℝ) * x * t ^ 2 +
      (671959118908 / 15625 : ℝ) * t ^ 3 + (1085346515043 / 390625 : ℝ) * x ^ 4 +
      (6287209141164 / 390625 : ℝ) * x ^ 3 * t + (11483811165122 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (1701155078908 / 78125 : ℝ) * x * t ^ 3 + (443062529727 / 78125 : ℝ) * t ^ 4 +
      (84680208 / 625 : ℝ) * x ^ 5 + (767371344 / 625 : ℝ) * x ^ 4 * t +
      (2039606048 / 625 : ℝ) * x ^ 3 * t ^ 2 + (2384756256 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (1291911184 / 625 : ℝ) * x * t ^ 4 + (52813968 / 125 : ℝ) * t ^ 5 +
      (1206072 / 625 : ℝ) * x ^ 6 + (23402448 / 625 : ℝ) * x ^ 5 * t +
      (88891144 / 625 : ℝ) * x ^ 4 * t ^ 2 + (147608544 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (124925416 / 625 : ℝ) * x ^ 2 * t ^ 4 + (52813968 / 625 : ℝ) * x * t ^ 5 +
      (8802328 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((767427146811921499 / 2441406250 : ℝ) + (3285964581045471499 / 12207031250 : ℝ) * x +
        (3648758537405921499 / 12207031250 : ℝ) * t + (882125414502798 / 9765625 : ℝ) * x ^ 2 +
        (2076373946967448 / 9765625 : ℝ) * x * t + (224036161998512 / 1953125 : ℝ) * t ^ 2 +
        (143730450655086 / 9765625 : ℝ) * x ^ 3 + (547834349754094 / 9765625 : ℝ) * x ^ 2 * t +
        (620915246248512 / 9765625 : ℝ) * x * t ^ 2 + (217565812749504 / 9765625 : ℝ) * t ^ 3 +
        (17797602708 / 15625 : ℝ) * x ^ 4 + (101334124368 / 15625 : ℝ) * x ^ 3 * t +
        (36574846872 / 3125 : ℝ) * x ^ 2 * t ^ 2 + (26756301584 / 3125 : ℝ) * x * t ^ 3 +
        (1371716084 / 625 : ℝ) * t ^ 4 + (98802468 / 3125 : ℝ) * x ^ 5 +
        (4285826436 / 15625 : ℝ) * x ^ 4 * t + (2234917096 / 3125 : ℝ) * x ^ 3 * t ^ 2 +
        (2573927144 / 3125 : ℝ) * x ^ 2 * t ^ 3 + (1371716084 / 3125 : ℝ) * x * t ^ 4 +
        (1371716084 / 15625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((23970959250182599 / 156250000 : ℝ) + (57769299935882599 / 390625000 :
          ℝ) * x +
      (65168626870682599 / 390625000 : ℝ) * t + (227806219776482599 / 3906250000 : ℝ) * x ^ 2 +
      (272820230983082599 / 1953125000 : ℝ) * x * t +
      (298727484852682599 / 3906250000 : ℝ) * t ^ 2 + (4664949288768 / 390625 : ℝ) * x ^ 3 +
      (18132347530656 / 390625 : ℝ) * x ^ 2 * t + (20858880901528 / 390625 : ℝ) * x * t ^ 2 +
      (1484380931928 / 78125 : ℝ) * t ^ 3 + (510925928634 / 390625 : ℝ) * x ^ 4 +
      (2981442773232 / 390625 : ℝ) * x ^ 3 * t + (5465307818544 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (4057370831928 / 390625 : ℝ) * x * t ^ 3 + (1058777107982 / 390625 : ℝ) * t ^ 4 +
      (42340104 / 625 : ℝ) * x ^ 5 + (383685672 / 625 : ℝ) * x ^ 4 * t +
      (1019803024 / 625 : ℝ) * x ^ 3 * t ^ 2 + (1192378128 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (645955592 / 625 : ℝ) * x * t ^ 4 + (26406984 / 125 : ℝ) * t ^ 5 +
      (603036 / 625 : ℝ) * x ^ 6 + (11701224 / 625 : ℝ) * x ^ 5 * t +
      (44445572 / 625 : ℝ) * x ^ 4 * t ^ 2 + (73804272 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (62462708 / 625 : ℝ) * x ^ 2 * t ^ 4 + (26406984 / 625 : ℝ) * x * t ^ 5 +
      (4401164 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2300183526768903421515019619 / 122070312500000000000 : ℝ) +
          (19251558137806720706622569619 / 610351562500000000000 : ℝ) * x +
          (22105457680524573014629019619 / 610351562500000000000 : ℝ) * t +
          (5074819235374597973561519 / 244140625000000000 : ℝ) * x ^ 2 +
          (3074213838766909225141211 / 61035156250000000 : ℝ) * x * t +
          (172621321764367797565067 / 6103515625000000 : ℝ) * t ^ 2 +
          (1675127823812200581868383 / 244140625000000000 : ℝ) * x ^ 3 +
          (6587261939575796181765407 / 244140625000000000 : ℝ) * x ^ 2 * t +
          (240733925742606963832673 / 7629394531250000 : ℝ) * x * t ^ 2 +
          (87726504856971816860891 / 7629394531250000 : ℝ) * t ^ 3 +
          (228053118427692313437 / 195312500000000 : ℝ) * x ^ 4 +
          (338063351979477356013 / 48828125000000 : ℝ) * x ^ 3 * t +
          (250911530203886750779 / 19531250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (94397120553430384969 / 9765625000000 : ℝ) * x * t ^ 3 +
          (20057509351105208501 / 7812500000000 : ℝ) * t ^ 4 +
          (3545915621972300577 / 39062500000000 : ℝ) * x ^ 5 +
          (164040121602525761529 / 195312500000000 : ℝ) * x ^ 4 * t +
          (43983626075261722197 / 19531250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (51773116277357379733 / 19531250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (56495705378405208501 / 39062500000000 : ℝ) * x * t ^ 4 +
          (58273081378405208501 / 195312500000000 : ℝ) * t ^ 5 + (1206072 / 625 : ℝ) * x ^ 6 +
          (23402448 / 625 : ℝ) * x ^ 5 * t + (88891144 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (147608544 / 625 : ℝ) * x ^ 3 * t ^ 3 + (124925416 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (52813968 / 625 : ℝ) * x * t ^ 5 + (8802328 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (53 / 100) (19 / 20) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid3Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid3_OS_O1 hx ht,
      fun _ ht => mixedGrid3_OS_O4 hx ht, mixedGrid3_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid3_OElo_O1 hx ht,
      fun _ ht => mixedGrid3_OElo_O4 hx ht, mixedGrid3_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid3_OEhi_O1 hx ht,
      fun _ ht => mixedGrid3_OEhi_O4 hx ht, mixedGrid3_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid3_OOlo_O6 hx ht,
      fun _ ht => mixedGrid3_OOlo_O4 hx ht, mixedGrid3_OOlo_O3 hx, mixedGrid3_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid3_OOhi_O6 hx ht,
      fun _ ht => mixedGrid3_OOhi_O4 hx ht, mixedGrid3_OOhi_O3 hx, mixedGrid3_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid3_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (53 / 100) (19 / 20) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid3Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid3_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid3_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid3_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid3_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid3_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid3_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid3_iso_sig :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (882 / 1325 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (659599 / 573750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20)
          (-13091 / 10000 : ℝ) 1 ((53 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (882 / 1325 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (659599 / 573750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20)
          (-13091 / 10000 : ℝ) 1 ((53 / 100) + 2) =
      ((-17278314058120267879 / 31675781250000 : ℝ)) +
      √2 * (((4889455685839756157 / 12670312500000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-684027640167831149 / 5279296875000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((340892027358596816311101209 / 1267031250000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid3_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) (-1) ((53 / 100) + 3 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) (-1) ((53 / 100) +
      3 + t) =
      ((-1822713581 / 3125000 : ℝ) + (-4832217 / 15625 : ℝ) * t + (-27378 / 625 : ℝ) * t ^ 2) +
      √2 * (((2807621153 / 6250000 : ℝ) + (17174667 / 62500 : ℝ) * t + (39183 / 625 : ℝ) * t ^ 2 +
        (148 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((32514875056949681261 / 625000000000000000 : ℝ) +
      (495977900058848079 / 6250000000000000 : ℝ) * t +
      (2803513001434371 / 62500000000000 : ℝ) * t ^ 2 +
      (5232590180769 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 +
      t) =
      ((-145688411077 / 3125000 : ℝ) + (-64205049 / 3125 : ℝ) * t + (-283466 / 125 : ℝ) * t ^ 2) +
      √2 * (((257033589351 / 6250000 : ℝ) + (1542966653 / 62500 : ℝ) * t +
        (3230343 / 625 : ℝ) * t ^ 2 + (9508 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((7212356589082540632187 / 625000000000000000 : ℝ) +
      (89798338695724564761 / 6250000000000000 : ℝ) * t +
      (315106488170699291 / 62500000000000 : ℝ) * t ^ 2 +
      (336158563775349 / 625000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid3_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-17987682187 / 250000 : ℝ) + (-90428481 / 3125 : ℝ) * t + (-1826838 / 625 : ℝ)
      * t ^ 2) +
        √2 * (((2001895731 / 25000 : ℝ) + (114155659 / 2500 : ℝ) * t + (2233737 / 250 : ℝ) * t ^ 2 +
          (15042 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-4921491 / 1000 : ℝ) + (-243144 / 125 : ℝ) * t + (-4912 / 25 : ℝ) * t ^ 2) +
        √2 * (((1696563 / 400 : ℝ) + (1094893 / 500 : ℝ) * t + (10098 / 25 : ℝ) * t ^ 2 +
          (136 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-87312452709 / 6250000 : ℝ) + (-35221923 / 6250 : ℝ) * t + (-355777 / 625 : ℝ)
      * t ^ 2) +
        √2 * (((16599864501 / 1250000 : ℝ) + (231710287 / 31250 : ℝ) * t +
          (358479 / 250 : ℝ) * t ^ 2 + (2414 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((103233987453080524247 / 2500000000000000 : ℝ) +
        (8909769637908495183 / 250000000000000 : ℝ) * t +
        (242824596016767669 / 25000000000000 : ℝ) * t ^ 2 +
        (1063630020258477 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((43070600401513431 / 40000000000000 : ℝ) +
        (57583652994397641 / 50000000000000 : ℝ) * t +
        (468436427640613 / 1250000000000 : ℝ) * t ^ 2 +
        (2404163056029 / 62500000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((18964905427455712580019 / 39062500000000 : ℝ) +
      (18323751770218153413 / 39062500000 : ℝ) * t +
      (747981733766600037 / 3906250000 : ℝ) * t ^ 2 + (33419277501291 / 781250 : ℝ) * t ^ 3 +
      (876766064159 / 156250 : ℝ) * t ^ 4 + (1307145708 / 3125 : ℝ) * t ^ 5 +
      (8802328 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((2564256743002115874207 / 7812500000000 : ℝ) +
        (118723275723030128393 / 390625000000 : ℝ) * t +
        (44764969901419251 / 390625000 : ℝ) * t ^ 2 + (430811082283633 / 19531250 : ℝ) * t ^ 3 +
        (33949973079 / 15625 : ℝ) * t ^ 4 + (1371716084 / 15625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((255122971528526427249 / 1562500000000 : ℝ) +
      (13444343553323684727 / 78125000000 : ℝ) * t +
      (602881742219950223 / 7812500000 : ℝ) * t ^ 2 + (147740217837597 / 7812500 : ℝ) * t ^ 3 +
      (4188313455453 / 1562500 : ℝ) * t ^ 4 + (653572854 / 3125 : ℝ) * t ^ 5 +
      (4401164 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((8328721105659204483198528623367 / 390625000000000000000000 : ℝ) +
          (766872550224606302363334267233 / 19531250000000000000000 : ℝ) * t +
          (574547291127020366268931131 / 19531250000000000000 : ℝ) * t ^ 2 +
          (11311153107157753475073673 / 976562500000000000 : ℝ) * t ^ 3 +
          (1983204702257115641599 / 781250000000000 : ℝ) * t ^ 4 +
          (57447863128405208501 / 195312500000000 : ℝ) * t ^ 5 + (8802328 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 / 400 : ℝ) ((19 / 20) + 4 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 /
          400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ)
          1 (53 / 100) +
      (882 / 1325 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (659599 / 573750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20)
          (-13091 / 10000 : ℝ) 1 ((53 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-95575751032213018989173 / 61767773437500000 : ℝ)) +
        √2 * (((13516976381173201869817 / 12353554687500000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-43173303299 / 702000 : ℝ)) +
        √2 * (((61059403219 / 1404000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-733989347715737 / 4387500000 : ℝ)) +
        √2 * (((519016711678889 / 4387500000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((3632912202630980438477712980123510901984527 /
          60556640625000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((123042908811586160966515745600071 / 39000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3883967548821042463817700620538043 / 28907317968750000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((211259983687881362633734943669533 / 2223639843750000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((2489865899619579967064138690503 / 74121328125000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((211418959508786155167400200850439153729501459299979 /
            1156292718750000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 / 400 : ℝ) (19 / 20) X Y +
      (703 / 702 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid3Alpha (53 / 100) (19 / 20) (-779 /
          400 : ℝ) ((19 / 20) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 / 10000 : ℝ)
          1 (53 / 100) +
      (882 / 1325 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (659599 / 573750 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid3Alpha (53 / 100) (19 / 20)
          (-13091 / 10000 : ℝ) 1 ((53 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22
          := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid3Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-1990811540512055310769 / 5147314453125000 : ℝ) * X ^ 2 +
      (-2999716143323 / 36562500 : ℝ) * X * Y + (-1771441193 / 117000 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid3_casimir_sigma : casimir3d (53 / 100) 0 = (-13091 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid3_casimir_eps : casimir3d (19 / 20) 0 = (-779 / 400 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid3_b2_eps : casimir3d_b2 (19 / 20) 0 = (703 / 702 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid3_b1_sigma : rpB1 (53 / 100) 0 ((19 / 20) - (53 / 100)) = (882 / 1325 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid3_b2_sigma : rpB2Scalar (53 / 100) ((19 / 20) - (53 / 100)) = (659599 / 573750 :
    ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid3_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid3Alpha (53 / 100) (19 / 20) := by
  unfold mixedSigmaLead
  rw [mixedGrid3_casimir_sigma, mixedGrid3_b1_sigma, mixedGrid3_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid3_iso_sig

theorem mixedGrid3_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((53 / 100) : ℝ) - (19 /
    20)) :=
  mixedGrid_kappa_p8 (by norm_num)

theorem mixedGrid3_isolated_nonneg (S : MixedCorrelator3DSolution (53 / 100) (19 / 20)) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid3Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid3Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid3Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid3_kappa_le mixedGrid3_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid3_casimir_sigma, mixedGrid3_casimir_eps, mixedGrid3_b2_eps, mixedGrid3_b1_sigma,
        mixedGrid3_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid3_iso_core X Y
  · rw [mixedGrid3_casimir_eps]; exact mixedGrid3_iso_etail ht X Y
  · rw [mixedGrid3_casimir_sigma]; exact mixedGrid3_iso_sm ht
  · rw [mixedGrid3_casimir_sigma]; exact mixedGrid3_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(53/100, 19/20)``. -/
theorem mixedGrid3_excludes (S : MixedCorrelator3DSolution (53 / 100) (19 / 20)) : False :=
  S.exclusion mixedGrid3Alpha mixedGrid3Alpha_identity_pos (mixedGrid3_isolated_nonneg S)
    (fun i x y => mixedGrid3_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid3_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid3_excludes_exact (S : MixedCorrelator3DSolutionExact (53 / 100) (19 / 20)) :
    False :=
  mixedGrid3_excludes S.toSolution

end MixedGrid3

/-! ### Grid point 4: `(Δ_σ, Δ_ε) = (51/100, 1)` -/

section MixedGrid4

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(51/100, 1)``. -/
def mixedGrid4Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 30, -100767 / 5000]
  | ⟨1, _⟩ => ![30, 957 / 625, 867 / 10000]
  | ⟨2, _⟩ => ![292441 / 10000, 22139 / 2000, -767 / 2500]
  | ⟨3, _⟩ => ![138203 / 5000, 55833 / 5000, -3749 / 10000]
  | ⟨4, _⟩ => ![-18664 / 625, -13591 / 10000, -25223 / 10000]

theorem mixedGrid4Alpha_identity :
    mixedPair mixedGrid4Alpha (mixedIdentityVec (51 / 100) 1) = (50649 / 78125000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid4Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid4Alpha_identity_pos : 0 < mixedPair mixedGrid4Alpha (mixedIdentityVec (51 / 100)
    1) := by
  rw [mixedGrid4Alpha_identity]; norm_num

theorem mixedGrid4_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (-1) (3 + x + t) =
      ((-24731886747 / 312500000 : ℝ) + (-4597899 / 125000 : ℝ) * x +
      (-4447071 / 62500 : ℝ) * t + (-12569 / 31250 : ℝ) * x ^ 2 +
      (-1482357 / 62500 : ℝ) * x * t + (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((153207663 / 2500000 : ℝ) + (133239221 / 2500000 : ℝ) * x +
        (145497221 / 2500000 : ℝ) * t + (19521 / 1250 : ℝ) * x ^ 2 + (45171 / 1250 : ℝ) * x * t +
        (23607 / 1250 : ℝ) * t ^ 2 + (971 / 625 : ℝ) * x ^ 3 + (3594 / 625 : ℝ) * x ^ 2 * t +
        (7869 / 1250 : ℝ) * x * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1881326089761244131 / 250000000000000000 : ℝ) +
      (9647073337781371377 / 250000000000000000 : ℝ) * x +
      (2788130322534517377 / 250000000000000000 : ℝ) * t +
      (2710410295102477 / 125000000000000 : ℝ) * x ^ 2 +
      (3423430082581527 / 125000000000000 : ℝ) * x * t +
      (1856176956686859 / 125000000000000 : ℝ) * t ^ 2 +
      (137320136906127 / 62500000000000 : ℝ) * x ^ 3 +
      (254134177157889 / 31250000000000 : ℝ) * x ^ 2 * t +
      (1112844652228953 / 125000000000000 : ℝ) * x * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-34070473803473 / 625000000 : ℝ) + (-2712747679 / 125000 : ℝ) * x +
      (-272166433 / 12500 : ℝ) * t + (-33649277 / 15625 : ℝ) * x ^ 2 +
      (-272166433 / 62500 : ℝ) * x * t + (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((128639646443 / 2500000 : ℝ) + (353386596443 / 12500000 : ℝ) * x +
        (354409146443 / 12500000 : ℝ) * t + (6718549 / 1250 : ℝ) * x ^ 2 +
        (13525719 / 1250 : ℝ) * x * t + (1354617 / 250 : ℝ) * t ^ 2 +
        (222361 / 625 : ℝ) * x ^ 3 + (26956 / 25 : ℝ) * x ^ 2 * t +
        (1354617 / 1250 : ℝ) * x * t ^ 2 + (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4564203744428032914991 / 250000000000000000 : ℝ) +
      (22848934954946460064991 / 1250000000000000000 : ℝ) * x +
      (22904378852766604414991 / 1250000000000000000 : ℝ) * t +
      (680952095524740113 / 125000000000000 : ℝ) * x ^ 2 +
      (1368492659060559403 / 125000000000000 : ℝ) * x * t +
      (137138486721696229 / 25000000000000 : ℝ) * t ^ 2 +
      (31446594194215557 / 62500000000000 : ℝ) * x ^ 3 +
      (953038519681143 / 625000000000 : ℝ) * x ^ 2 * t +
      (191571773321696229 / 125000000000000 : ℝ) * x * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 0 + 2)
          := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-681666546240257 / 312500000 : ℝ) + (-828459847727 / 781250 : ℝ) * x +
      (-2621251686 / 15625 : ℝ) * x ^ 2 + (-5336664 / 625 : ℝ) * x ^ 3) +
      √2 * (((241005798497719 / 156250000 : ℝ) + (4699963125387 / 6250000 : ℝ) * x +
        (1881769849 / 15625 : ℝ) * x ^ 2 + (4002498 / 625 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-385918939329 / 625000 : ℝ) + (-1060159789329 / 3125000 : ℝ) * x +
      (-40311294 / 625 : ℝ) * x ^ 2 + (-2668332 / 625 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((39572515708130923403 / 15625000000000000000 : ℝ) +
      (1907281274518825488719 / 625000000000000000 : ℝ) * x +
      (3997275571474698213 / 1562500000000000 : ℝ) * x ^ 2 +
      (16186147747940013 / 31250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((-3250671747 / 312500000 : ℝ) + (-4597899 / 125000 : ℝ) * x + (-4447071 / 62500 : ℝ) * t +
      (-12569 / 31250 : ℝ) * x ^ 2 + (-1482357 / 62500 : ℝ) * x * t +
      (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((128691663 / 2500000 : ℝ) + (125067221 / 2500000 : ℝ) * x +
        (137325221 / 2500000 : ℝ) * t + (19521 / 1250 : ℝ) * x ^ 2 + (45171 / 1250 : ℝ) * x * t +
        (23607 / 1250 : ℝ) * t ^ 2 + (971 / 625 : ℝ) * x ^ 3 + (3594 / 625 : ℝ) * x ^ 2 * t +
        (7869 / 1250 : ℝ) * x * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((15599212120254952131 / 250000000000000000 : ℝ) +
      (8491378014612607377 / 250000000000000000 : ℝ) * x +
      (1632434999365753377 / 250000000000000000 : ℝ) * t +
      (2710410295102477 / 125000000000000 : ℝ) * x ^ 2 +
      (3423430082581527 / 125000000000000 : ℝ) * x * t +
      (1856176956686859 / 125000000000000 : ℝ) * t ^ 2 +
      (137320136906127 / 62500000000000 : ℝ) * x ^ 3 +
      (254134177157889 / 31250000000000 : ℝ) * x ^ 2 * t +
      (1112844652228953 / 125000000000000 : ℝ) * x * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-33981307293473 / 625000000 : ℝ) + (-2712747679 / 125000 : ℝ) * x +
      (-272166433 / 12500 : ℝ) * t + (-33649277 / 15625 : ℝ) * x ^ 2 +
      (-272166433 / 62500 : ℝ) * x * t + (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((128230626443 / 2500000 : ℝ) + (352977576443 / 12500000 : ℝ) * x +
        (354000126443 / 12500000 : ℝ) * t + (6718549 / 1250 : ℝ) * x ^ 2 +
        (13525719 / 1250 : ℝ) * x * t + (1354617 / 250 : ℝ) * t ^ 2 +
        (222361 / 625 : ℝ) * x ^ 3 + (26956 / 25 : ℝ) * x ^ 2 * t +
        (1354617 / 1250 : ℝ) * x * t ^ 2 + (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4542026185299975174991 / 250000000000000000 : ℝ) +
      (22791090791818402324991 / 1250000000000000000 : ℝ) * x +
      (22846534689638546674991 / 1250000000000000000 : ℝ) * t +
      (680952095524740113 / 125000000000000 : ℝ) * x ^ 2 +
      (1368492659060559403 / 125000000000000 : ℝ) * x * t +
      (137138486721696229 / 25000000000000 : ℝ) * t ^ 2 +
      (31446594194215557 / 62500000000000 : ℝ) * x ^ 3 +
      (953038519681143 / 625000000000 : ℝ) * x ^ 2 * t +
      (191571773321696229 / 125000000000000 : ℝ) * x * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0 + 2) =
      ((-679636987650257 / 312500000 : ℝ) + (-827846317727 / 781250 : ℝ) * x +
      (-2621251686 / 15625 : ℝ) * x ^ 2 + (-5336664 / 625 : ℝ) * x ^ 3) +
      √2 * (((240288376967719 / 156250000 : ℝ) + (4696281945387 / 6250000 : ℝ) * x +
        (1881769849 / 15625 : ℝ) * x ^ 2 + (4002498 / 625 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-384691879329 / 625000 : ℝ) + (-1058932729329 / 3125000 : ℝ) * x +
      (-40311294 / 625 : ℝ) * x ^ 2 + (-2668332 / 625 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((58776249484548313403 / 15625000000000000000 : ℝ) +
      (1877507806366305828719 / 625000000000000000 : ℝ) * x +
      (3997275571474698213 / 1562500000000000 : ℝ) * x ^ 2 +
      (16186147747940013 / 31250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((-3250671747 / 312500000 : ℝ) + (1281253 / 62500 : ℝ) * x + (-4447071 / 62500 : ℝ) * t +
      (276361 / 25000 : ℝ) * x ^ 2 + (-1482357 / 62500 : ℝ) * x * t +
      (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((128691663 / 2500000 : ℝ) + (104637221 / 2500000 : ℝ) * x +
        (137325221 / 2500000 : ℝ) * t + (14073 / 1250 : ℝ) * x ^ 2 + (20883 / 625 : ℝ) * x * t +
        (23607 / 1250 : ℝ) * t ^ 2 + (1261 / 1250 : ℝ) * x ^ 3 + (6507 / 1250 : ℝ) * x ^ 2 * t +
        (7869 / 1250 : ℝ) * x * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((15599212120254952131 / 250000000000000000 : ℝ) +
      (19922949706690697377 / 250000000000000000 : ℝ) * x +
      (1632434999365753377 / 250000000000000000 : ℝ) * t +
      (3372027746323301 / 125000000000000 : ℝ) * x ^ 2 +
      (1470945182297271 / 62500000000000 : ℝ) * x * t +
      (1856176956686859 / 125000000000000 : ℝ) * t ^ 2 +
      (178332330214857 / 125000000000000 : ℝ) * x ^ 3 +
      (920228765034159 / 125000000000000 : ℝ) * x ^ 2 * t +
      (1112844652228953 / 125000000000000 : ℝ) * x * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-33981307293473 / 625000000 : ℝ) + (-1348943297 / 62500 : ℝ) * x +
      (-272166433 / 12500 : ℝ) * t + (-266221999 / 125000 : ℝ) * x ^ 2 +
      (-272166433 / 62500 : ℝ) * x * t + (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((128230626443 / 2500000 : ℝ) + (351273326443 / 12500000 : ℝ) * x +
        (354000126443 / 12500000 : ℝ) * t + (6650379 / 1250 : ℝ) * x ^ 2 +
        (6745817 / 625 : ℝ) * x * t + (1354617 / 250 : ℝ) * t ^ 2 + (87581 / 250 : ℝ) * x ^ 3 +
        (1340983 / 1250 : ℝ) * x ^ 2 * t + (1354617 / 1250 : ℝ) * x * t ^ 2 +
        (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4542026185299975174991 / 250000000000000000 : ℝ) +
      (22698684295451495074991 / 1250000000000000000 : ℝ) * x +
      (22846534689638546674991 / 1250000000000000000 : ℝ) * t +
      (674283618670063823 / 125000000000000 : ℝ) * x ^ 2 +
      (681836156066610629 / 62500000000000 : ℝ) * x * t +
      (137138486721696229 / 25000000000000 : ℝ) * t ^ 2 +
      (12385823800592697 / 25000000000000 : ℝ) * x ^ 3 +
      (189643634550760971 / 125000000000000 : ℝ) * x ^ 2 * t +
      (191571773321696229 / 125000000000000 : ℝ) * x * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x
          + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0 +
          2) =
      ((-679636987650257 / 312500000 : ℝ) + (-1647236141329 / 1562500 : ℝ) * x +
      (-10376452791 / 62500 : ℝ) * x ^ 2 + (-1050972 / 125 : ℝ) * x ^ 3) +
      √2 * (((240288376967719 / 156250000 : ℝ) + (4672367894387 / 6250000 : ℝ) * x +
        (3724287397 / 31250 : ℝ) * x ^ 2 + (788229 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-384691879329 / 625000 : ℝ) + (-1053819979329 / 3125000 : ℝ) * x +
      (-39902274 / 625 : ℝ) * x ^ 2 + (-525486 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((58776249484548313403 / 15625000000000000000 : ℝ) +
      (1878147930825519741719 / 625000000000000000 : ℝ) * x +
      (7871135150106445089 / 3125000000000000 : ℝ) * x ^ 2 +
      (6375214205334273 / 12500000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-50673134247 / 312500000 : ℝ) + (-417071 / 5000 : ℝ) * x + (-1482357 / 15625 : ℝ) * t +
      (-12569 / 31250 : ℝ) * x ^ 2 + (-1482357 / 62500 : ℝ) * x * t +
      (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((87791221 / 625000 : ℝ) + (250215221 / 2500000 : ℝ) * x +
        (255663221 / 2500000 : ℝ) * t + (28071 / 1250 : ℝ) * x ^ 2 + (62271 / 1250 : ℝ) * x * t +
        (15738 / 625 : ℝ) * t ^ 2 + (971 / 625 : ℝ) * x ^ 3 + (3594 / 625 : ℝ) * x ^ 2 * t +
        (7869 / 1250 : ℝ) * x * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2280926690122195377 / 62500000000000000 : ℝ) +
      (14532225904960683377 / 250000000000000000 : ℝ) * x +
      (12438527453739859377 / 250000000000000000 : ℝ) * t +
      (3919562890928827 / 125000000000000 : ℝ) * x ^ 2 +
      (5841735274234227 / 125000000000000 : ℝ) * x * t +
      (742255402228953 / 31250000000000 : ℝ) * t ^ 2 +
      (137320136906127 / 62500000000000 : ℝ) * x ^ 3 +
      (254134177157889 / 31250000000000 : ℝ) * x ^ 2 * t +
      (1112844652228953 / 125000000000000 : ℝ) * x * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-21822984318473 / 625000000 : ℝ) + (-2174359247 / 125000 : ℝ) * x +
      (-272166433 / 15625 : ℝ) * t + (-33649277 / 15625 : ℝ) * x ^ 2 +
      (-272166433 / 62500 : ℝ) * x * t + (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((88001136443 / 3125000 : ℝ) + (232220936443 / 12500000 : ℝ) * x +
        (232493616443 / 12500000 : ℝ) * t + (5384383 / 1250 : ℝ) * x ^ 2 +
        (10830119 / 1250 : ℝ) * x * t + (2709234 / 625 : ℝ) * t ^ 2 +
        (222361 / 625 : ℝ) * x ^ 3 + (26956 / 25 : ℝ) * x ^ 2 * t +
        (1354617 / 1250 : ℝ) * x * t ^ 2 + (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1533747906929846044991 / 312500000000000000 : ℝ) +
      (11097407308395238644991 / 1250000000000000000 : ℝ) * x +
      (11106247913813943804991 / 1250000000000000000 : ℝ) * t +
      (492272530359446771 / 125000000000000 : ℝ) * x ^ 2 +
      (987277251188102203 / 125000000000000 : ℝ) * x * t +
      (123530165071696229 / 31250000000000 : ℝ) * t ^ 2 +
      (31446594194215557 / 62500000000000 : ℝ) * x ^ 3 +
      (953038519681143 / 625000000000 : ℝ) * x ^ 2 * t +
      (191571773321696229 / 125000000000000 : ℝ) * x * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-681666546240257 / 312500000 : ℝ) + (-415075573276 / 390625 : ℝ) * x +
      (-2625341886 / 15625 : ℝ) * x ^ 2 + (-5336664 / 625 : ℝ) * x ^ 3) +
      √2 * (((241005798497719 / 156250000 : ℝ) + (4709528745787 / 6250000 : ℝ) * x +
        (1884837499 / 15625 : ℝ) * x ^ 2 + (4002498 / 625 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-385918939329 / 625000 : ℝ) + (-1062204889329 / 3125000 : ℝ) * x +
      (-40393098 / 625 : ℝ) * x ^ 2 + (-2668332 / 625 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((39572515708130923403 / 15625000000000000000 : ℝ) +
      (1907025224735139923519 / 625000000000000000 : ℝ) * x +
      (4022086794935131263 / 1562500000000000 : ℝ) * x ^ 2 +
      (16186147747940013 / 31250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2) =
      ((-960570179223 / 156250000 : ℝ) + (-301256742 / 78125 : ℝ) * x +
      (-8534421 / 15625 : ℝ) * x ^ 2 + (-23304 / 625 : ℝ) * x ^ 3) +
      √2 * (((680256397357 / 156250000 : ℝ) + (3410083989 / 1250000 : ℝ) * x +
        (6211689 / 15625 : ℝ) * x ^ 2 + (17478 / 625 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-263373663 / 156250 : ℝ) + (-750645663 / 625000 : ℝ) * x + (-168426 /
        625 : ℝ) * x ^ 2 +
      (-11652 / 625 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((145764380822522265609 / 15625000000000000000 : ℝ) +
      (247915406458989393 / 125000000000000000 : ℝ) * x +
      (25023382902454293 / 1562500000000000 : ℝ) * x ^ 2 +
      (70681232155143 / 31250000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((-50673134247 / 312500000 : ℝ) + (-1532633 / 31250 : ℝ) * x + (-1482357 / 15625 : ℝ) * t +
      (276361 / 25000 : ℝ) * x ^ 2 + (-1482357 / 62500 : ℝ) * x * t +
      (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((87791221 / 625000 : ℝ) + (233871221 / 2500000 : ℝ) * x +
        (255663221 / 2500000 : ℝ) * t + (11652 / 625 : ℝ) * x ^ 2 + (30114 / 625 : ℝ) * x * t +
        (15738 / 625 : ℝ) * t ^ 2 + (1261 / 1250 : ℝ) * x ^ 3 + (6507 / 1250 : ℝ) * x ^ 2 * t +
        (7869 / 1250 : ℝ) * x * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2280926690122195377 / 62500000000000000 : ℝ) +
      (20813321258623155377 / 250000000000000000 : ℝ) * x +
      (12438527453739859377 / 250000000000000000 : ℝ) * t +
      (584686035718381 / 15625000000000 : ℝ) * x ^ 2 +
      (1388202860860509 / 31250000000000 : ℝ) * x * t +
      (742255402228953 / 31250000000000 : ℝ) * t ^ 2 +
      (178332330214857 / 125000000000000 : ℝ) * x ^ 3 +
      (920228765034159 / 125000000000000 : ℝ) * x ^ 2 * t +
      (1112844652228953 / 125000000000000 : ℝ) * x * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-21822984318473 / 625000000 : ℝ) + (-541360649 / 31250 : ℝ) * x +
      (-272166433 / 15625 : ℝ) * t + (-266221999 / 125000 : ℝ) * x ^ 2 +
      (-272166433 / 62500 : ℝ) * x * t + (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((88001136443 / 3125000 : ℝ) + (231402896443 / 12500000 : ℝ) * x +
        (232493616443 / 12500000 : ℝ) * t + (2668332 / 625 : ℝ) * x ^ 2 +
        (5404834 / 625 : ℝ) * x * t + (2709234 / 625 : ℝ) * t ^ 2 + (87581 / 250 : ℝ) * x ^ 3 +
        (1340983 / 1250 : ℝ) * x ^ 2 * t + (1354617 / 1250 : ℝ) * x * t ^ 2 +
        (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1533747906929846044991 / 312500000000000000 : ℝ) +
      (11070885492139123164991 / 1250000000000000000 : ℝ) * x +
      (11106247913813943804991 / 1250000000000000000 : ℝ) * t +
      (61062032707646671 / 15625000000000 : ℝ) * x ^ 2 +
      (246096260757924829 / 31250000000000 : ℝ) * x * t +
      (123530165071696229 / 31250000000000 : ℝ) * t ^ 2 +
      (12385823800592697 / 25000000000000 : ℝ) * x ^ 3 +
      (189643634550760971 / 125000000000000 : ℝ) * x ^ 2 * t +
      (191571773321696229 / 125000000000000 : ℝ) * x * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1 + 2) =
      ((-681666546240257 / 312500000 : ℝ) + (-1655228396629 / 1562500 : ℝ) * x +
      (-10409174391 / 62500 : ℝ) * x ^ 2 + (-1050972 / 125 : ℝ) * x ^ 3) +
      √2 * (((241005798497719 / 156250000 : ℝ) + (4695180315187 / 6250000 : ℝ) * x +
        (3736557997 / 31250 : ℝ) * x ^ 2 + (788229 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-385918939329 / 625000 : ℝ) + (-1059137239329 / 3125000 : ℝ) * x +
      (-40065882 / 625 : ℝ) * x ^ 2 + (-525486 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((39572515708130923403 / 15625000000000000000 : ℝ) +
      (1907409299410668271319 / 625000000000000000 : ℝ) * x +
      (7970380043948177289 / 3125000000000000 : ℝ) * x ^ 2 +
      (6375214205334273 / 12500000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2) =
      ((-960570179223 / 156250000 : ℝ) + (-962664033 / 312500 : ℝ) * x +
      (-3105711 / 12500 : ℝ) * x ^ 2 + (-15132 / 625 : ℝ) * x ^ 3) +
      √2 * (((680256397357 / 156250000 : ℝ) + (2751524829 / 1250000 : ℝ) * x +
        (1203207 / 6250 : ℝ) * x ^ 2 + (11349 / 625 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-263373663 / 156250 : ℝ) + (-701613663 / 625000 : ℝ) * x + (-139824 /
        625 : ℝ) * x ^ 2 +
      (-7566 / 625 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((145764380822522265609 / 15625000000000000000 : ℝ) +
      (4058759836959508473 / 125000000000000000 : ℝ) * x +
      (14873615773852059 / 625000000000000 : ℝ) * x ^ 2 +
      (91790971933713 / 62500000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x +
          2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-31897894000569 / 7812500 : ℝ) + (-12357237213 / 6250 : ℝ) * x +
        (-373474551 / 1250 : ℝ) * x ^ 2 + (-13824 : ℝ) * x ^ 3) +
        √2 * (((22576698273099 / 7812500 : ℝ) + (438662499953 / 312500 : ℝ) * x +
          (669848427 / 3125 : ℝ) * x ^ 2 + (10272 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-520830003 / 2500 : ℝ) + (-296565336 / 3125 : ℝ) * x + (-35809989 / 2500 : ℝ)
      * x ^ 2 +
        (-2204928 / 3125 : ℝ) * x ^ 3) +
        √2 * (((1473169257 / 10000 : ℝ) + (3360107427 / 50000 : ℝ) * x +
          (63919233 / 6250 : ℝ) * x ^ 2 + (1638384 / 3125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-128487385677183 / 195312500 : ℝ) + (-9995885535153 / 31250000 : ℝ) * x +
        (-31656519461 / 625000 : ℝ) * x ^ 2 + (-8039952 / 3125 : ℝ) * x ^ 3) +
        √2 * (((1453690886157663 / 3125000000 : ℝ) + (28340426052161 / 125000000 : ℝ) * x +
          (11334151053 / 312500 : ℝ) * x ^ 2 + (5974131 / 3125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((3037889078296392968463 / 781250000000000000 : ℝ) +
        (250059608666208756861 / 31250000000000000 : ℝ) * x +
        (1362235269561089199 / 312500000000000 : ℝ) * x ^ 2 +
        (2196255352077 / 3125000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((5593091593605909 / 1000000000000000 : ℝ) +
        (686411828356472199 / 5000000000000000 : ℝ) * x +
        (87047370488806221 / 625000000000000 : ℝ) * x ^ 2 +
        (700605457312563 / 19531250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((4084387032462343749433118995839 / 4882812500000000000 : ℝ) +
      (74086170082822039135668692289 / 97656250000000000 : ℝ) * x +
      (437565750831764097325383979 / 1562500000000000 : ℝ) * x ^ 2 +
      (52516431649719251552721 / 976562500000 : ℝ) * x ^ 3 +
      (441212240662517241199 / 78125000000 : ℝ) * x ^ 4 +
      (74638970415019989 / 244140625 : ℝ) * x ^ 5 + (64415831827374 / 9765625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((180506105806088722059484827921 / 305175781250000000 : ℝ) +
        (26193397181186618314618127709 / 48828125000000000 : ℝ) * x +
        (77351133682922331168297669 / 390625000000000 : ℝ) * x ^ 2 +
        (297073000163700800566351 / 7812500000000 : ℝ) * x ^ 3 +
        (77990825055865201749 / 19531250000 : ℝ) * x ^ 4 +
        (211051306460919297 / 976562500 : ℝ) * x ^ 5 + (45492924636576 / 9765625 : ℝ) * x ^ 6))
            := by
      rw [hM11, hM22, hM12]
      linear_combination (((2044195035063953086336681378431 / 9765625000000000000 : ℝ) +
      (37120853531032590763391140257 / 195312500000000000 : ℝ) * x +
      (1098717439087440797824657631 / 15625000000000000 : ℝ) * x ^ 2 +
      (52985822002115541897771 / 3906250000000 : ℝ) * x ^ 3 +
      (280490433558074435691 / 195312500000 : ℝ) * x ^ 4 +
      (38456928579188457 / 488281250 : ℝ) * x ^ 5 + (16901885194839 / 9765625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((330276327561074210423910940039401 / 15258789062500000000000000000 : ℝ) +
          (1375148542088276644606391466100629 / 2441406250000000000000000000 : ℝ) * x +
          (20769404191250048682047662995389 / 19531250000000000000000000 : ℝ) * x ^ 2 +
          (339367466619004418541536626231 / 390625000000000000000000 : ℝ) * x ^ 3 +
          (368881520941041060965169869 / 976562500000000000000 : ℝ) * x ^ 4 +
          (4213085251508336997237657 / 48828125000000000000 : ℝ) * x ^ 5 +
          (123626271870294053733 / 15258789062500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x + 2) X
          Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-19445584158 / 15625 : ℝ) * X ^ 2 + (-582330044907 / 1562500 : ℝ) * X *
        Y +
      (-70462953 / 1250 : ℝ) * Y ^ 2 + (-52793905158 / 78125 : ℝ) * x * X ^ 2 +
      (-1599133394907 / 7812500 : ℝ) * x * X * Y + (-178524513 / 6250 : ℝ) * x * Y ^ 2 +
      (-374786568 / 3125 : ℝ) * x ^ 2 * X ^ 2 + (-121544028 / 3125 : ℝ) * x ^ 2 * X * Y +
      (-16318476 / 3125 : ℝ) * x ^ 2 * Y ^ 2 + (-6912 : ℝ) * x ^ 3 * X ^ 2 +
      (-8039952 / 3125 : ℝ) * x ^ 3 * X * Y + (-1102464 / 3125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-119973426267 / 1562500 : ℝ) + (-931584519 / 31250 : ℝ) * x +
        (-96211692 / 3125 : ℝ) * t + (-3441369 / 1250 : ℝ) * x ^ 2 +
        (-96211692 / 15625 : ℝ) * x * t + (-48105846 / 15625 : ℝ) * t ^ 2) +
        √2 * (((1080310231 / 12500 : ℝ) + (2932994731 / 62500 : ℝ) * x +
          (3084145231 / 62500 : ℝ) * t + (5205369 / 625 : ℝ) * x ^ 2 +
          (11720709 / 625 : ℝ) * x * t + (1202301 / 125 : ℝ) * t ^ 2 + (480 : ℝ) * x ^ 3 +
          (1101534 / 625 : ℝ) * x ^ 2 * t + (1202301 / 625 : ℝ) * x * t ^ 2 +
          (400767 / 625 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-460089 / 100 : ℝ) + (-1124124 / 625 : ℝ) * x + (-448089 / 250 : ℝ) * t +
        (-453291 / 2500 : ℝ) * x ^ 2 + (-448089 / 1250 : ℝ) * x * t +
        (-448089 / 2500 : ℝ) * t ^ 2) +
        √2 * (((7829217 / 2000 : ℝ) + (19836057 / 10000 : ℝ) * x + (19732017 / 10000 : ℝ) * t +
          (453291 / 1250 : ℝ) * x ^ 2 + (895311 / 1250 : ℝ) * x * t + (89271 / 250 : ℝ) * t ^ 2 +
          (15312 / 625 : ℝ) * x ^ 3 + (45069 / 625 : ℝ) * x ^ 2 * t +
          (89271 / 1250 : ℝ) * x * t ^ 2 + (29757 / 1250 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-134132905961 / 9765625 : ℝ) + (-1371163403 / 250000 : ℝ) * x +
        (-27404059 / 5000 : ℝ) * t + (-68670223 / 125000 : ℝ) * x ^ 2 +
        (-27404059 / 25000 : ℝ) * x * t + (-27404059 / 50000 : ℝ) * t ^ 2) +
        √2 * (((64703338323 / 5000000 : ℝ) + (177681488323 / 25000000 : ℝ) * x +
          (178243838323 / 25000000 : ℝ) * t + (3376223 / 2500 : ℝ) * x ^ 2 +
          (6801183 / 2500 : ℝ) * x * t + (681243 / 500 : ℝ) * t ^ 2 + (55833 / 625 : ℝ) * x ^ 3 +
          (338747 / 1250 : ℝ) * x ^ 2 * t + (681243 / 2500 : ℝ) * x * t ^ 2 +
          (227081 / 2500 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((56800197011126760747 / 1250000000000000 : ℝ) +
        (228471188893994987247 / 6250000000000000 : ℝ) * x +
        (243740617399895655747 / 6250000000000000 : ℝ) * t +
        (564081893694036453 / 62500000000000 : ℝ) * x ^ 2 +
        (1272711794839212033 / 62500000000000 : ℝ) * x * t +
        (131546361225101337 / 12500000000000 : ℝ) * t ^ 2 +
        (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (77890216110583779 / 31250000000000 : ℝ) * x ^ 2 * t +
        (170031038025101337 / 62500000000000 : ℝ) * x * t ^ 2 +
        (56677012675033779 / 62500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((187040486413776429 / 200000000000000 : ℝ) +
        (1006643683334437509 / 1000000000000000 : ℝ) * x +
        (998172605431540029 / 1000000000000000 : ℝ) * t +
        (41440477990025967 / 125000000000000 : ℝ) * x ^ 2 +
        (81807195873904707 / 125000000000000 : ℝ) * x * t +
        (8143935892633227 / 25000000000000 : ℝ) * t ^ 2 +
        (135340237918809 / 3906250000000 : ℝ) * x ^ 3 +
        (6373719104245353 / 62500000000000 : ℝ) * x ^ 2 * t +
        (12624825892633227 / 125000000000000 : ℝ) * x * t ^ 2 +
        (4208275297544409 / 125000000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((98892777481435203862308367 / 195312500000000000 : ℝ) +
      (72964911429548978372131 / 156250000000000 : ℝ) * x +
      (15220889439390175592951 / 31250000000000 : ℝ) * t +
      (11135163349513716003907 / 62500000000000 : ℝ) * x ^ 2 +
      (59766659071930333442951 / 156250000000000 : ℝ) * x * t +
      (61746525048865137092951 / 312500000000000 : ℝ) * t ^ 2 +
      (284240113351156561 / 7812500000 : ℝ) * x ^ 3 +
      (1888926056229209317 / 15625000000 : ℝ) * x ^ 2 * t +
      (4008599621653801617 / 31250000000 : ℝ) * x * t ^ 2 +
      (136890479609949923 / 3125000000 : ℝ) * t ^ 3 +
      (13294342420649127 / 3125000000 : ℝ) * x ^ 4 +
      (19096769062636327 / 976562500 : ℝ) * x ^ 3 * t +
      (500190003237090539 / 15625000000 : ℝ) * x ^ 2 * t ^ 2 +
      (350234776854349923 / 15625000000 : ℝ) * x * t ^ 3 +
      (356086521564949923 / 62500000000 : ℝ) * t ^ 4 + (106891861497 / 390625 : ℝ) * x ^ 5 +
      (257788854001 / 156250 : ℝ) * x ^ 4 * t + (5813015521533 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
      (3131894103709 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (814670476443 / 390625 : ℝ) * x * t ^ 4 +
      (131517625173 / 312500 : ℝ) * t ^ 5 + (2952552222 / 390625 : ℝ) * x ^ 6 +
      (22948254714 / 390625 : ℝ) * x ^ 5 * t + (26992012837 / 156250 : ℝ) * x ^ 4 * t ^ 2 +
      (199690226253 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
      (638082310163 / 3125000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 1562500 : ℝ) * x * t ^ 5 +
      (43839208391 / 3125000 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((16734417710001553972569 / 48828125000000 : ℝ) +
        (592126133845009047477427 / 1953125000000000 : ℝ) * x +
        (308850868624542244312151 / 976562500000000 : ℝ) * t +
        (333966281881038694173 / 3125000000000 : ℝ) * x ^ 2 +
        (718446285435301033403 / 3125000000000 : ℝ) * x * t +
        (74152255769087917457 / 625000000000 : ℝ) * t ^ 2 +
        (5866462457117565543 / 312500000000 : ℝ) * x ^ 3 +
        (49008461477771491767 / 781250000000 : ℝ) * x ^ 2 * t +
        (208209240991490717457 / 3125000000000 : ℝ) * x * t ^ 2 +
        (70892288247124305819 / 3125000000000 : ℝ) * t ^ 3 +
        (256000789848097 / 156250000 : ℝ) * x ^ 4 +
        (1191126374605849 / 156250000 : ℝ) * x ^ 3 * t +
        (1958732501254083 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
        (85647125659786 / 9765625 : ℝ) * x * t ^ 3 + (27704921794457 / 12500000 : ℝ) * t ^ 4 +
        (2200330045641 / 39062500 : ℝ) * x ^ 5 + (27141555496981 / 78125000 : ℝ) * x ^ 4 * t +
        (123632529806011 / 156250000 : ℝ) * x ^ 3 * t ^ 2 +
        (133560582583527 / 156250000 : ℝ) * x ^ 2 * t ^ 3 +
        (27704921794457 / 62500000 : ℝ) * x * t ^ 4 + (27704921794457 / 312500000 : ℝ) * t ^ 5))
            := by
      rw [hM11, hM22, hM12]
      linear_combination (((4271461235678526547671 / 25000000000000 : ℝ) +
      (10699488311630154097671 / 62500000000000 : ℝ) * x +
      (11198599683186845047671 / 62500000000000 : ℝ) * t +
      (44727827399695218747671 / 625000000000000 : ℝ) * x ^ 2 +
      (48137264739031737147671 / 312500000000000 : ℝ) * x * t +
      (49866955570970119047671 / 625000000000000 : ℝ) * t ^ 2 +
      (500812038000236191 / 31250000000 : ℝ) * x ^ 3 +
      (416637584744566963 / 7812500000 : ℝ) * x ^ 2 * t +
      (1771083170626114401 / 31250000000 : ℝ) * x * t ^ 2 +
      (30293980041641637 / 1562500000 : ℝ) * t ^ 3 +
      (15846900913305091 / 7812500000 : ℝ) * x ^ 4 +
      (145750789929387001 / 15625000000 : ℝ) * x ^ 3 * t +
      (477452081222003549 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (83630054352741637 / 7812500000 : ℝ) * x * t ^ 3 +
      (85092990530391637 / 31250000000 : ℝ) * t ^ 4 + (106891861497 / 781250 : ℝ) * x ^ 5 +
      (257788854001 / 312500 : ℝ) * x ^ 4 * t + (5813015521533 / 3125000 : ℝ) * x ^ 3 * t ^ 2 +
      (3131894103709 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (814670476443 / 781250 : ℝ) * x * t ^ 4 +
      (131517625173 / 625000 : ℝ) * t ^ 5 + (1476276111 / 390625 : ℝ) * x ^ 6 +
      (11474127357 / 390625 : ℝ) * x ^ 5 * t + (26992012837 / 312500 : ℝ) * x ^ 4 * t ^ 2 +
      (199690226253 / 1562500 : ℝ) * x ^ 3 * t ^ 3 +
      (638082310163 / 6250000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 3125000 : ℝ) * x * t ^ 5 +
      (43839208391 / 6250000 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((52857694317127078334722272982289 / 2441406250000000000000000 : ℝ) +
          (3733429187305764891762745484680187 / 97656250000000000000000000 : ℝ) * x +
          (1943585390963586462711569578476031 / 48828125000000000000000000 : ℝ) * t +
          (4222926113094941056716416099413 / 156250000000000000000000 : ℝ) * x ^ 2 +
          (8964835036723564270123399791043 / 156250000000000000000000 : ℝ) * x * t +
          (931296215400777187781131976617 / 31250000000000000000000 : ℝ) * t ^ 2 +
          (153658688199875104348041546383 / 15625000000000000000000 : ℝ) * x ^ 3 +
          (1256893595910912264729204453727 / 39062500000000000000000 : ℝ) * x ^ 2 * t +
          (5320381487118407544921698776617 / 156250000000000000000000 : ℝ) * x * t ^ 2 +
          (1831682205135722633851372325539 / 156250000000000000000000 : ℝ) * t ^ 3 +
          (15133866602464267628310457 / 7812500000000000000 : ℝ) * x ^ 4 +
          (68548798827285011866281969 / 7812500000000000000 : ℝ) * x ^ 3 * t +
          (111591698201144042652490123 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (2444335221175880872663733 / 244140625000000000 : ℝ) * x * t ^ 3 +
          (1601831408329582424613617 / 625000000000000000 : ℝ) * t ^ 4 +
          (378872477872114669970721 / 1953125000000000000 : ℝ) * x ^ 5 +
          (4525523555629001432741261 / 3906250000000000000 : ℝ) * x ^ 4 * t +
          (20322937587514482667626691 / 7812500000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (21874781672640104871254287 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (4558330004224083194613617 / 3125000000000000000 : ℝ) * x * t ^ 4 +
          (4616847451330083194613617 / 15625000000000000000 : ℝ) * t ^ 5 +
          (2952552222 / 390625 : ℝ) * x ^ 6 + (22948254714 / 390625 : ℝ) * x ^ 5 * t +
          (26992012837 / 156250 : ℝ) * x ^ 4 * t ^ 2 +
          (199690226253 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
          (638082310163 / 3125000 : ℝ) * x ^ 2 * t ^ 4 +
          (131517625173 / 1562500 : ℝ) * x * t ^ 5 + (43839208391 / 3125000 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 ((3 + x) * x) (3 + x + 2 + t) X Y = X ^ 2 *
      M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x
          + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2543572045203 / 781250 : ℝ) + (-25427044473 / 15625 : ℝ) * x +
        (-155901177 / 625 : ℝ) * x ^ 2 + (-11520 : ℝ) * x ^ 3) +
        √2 * (((899655065551 / 390625 : ℝ) + (36100214307 / 31250 : ℝ) * x +
          (112141788 / 625 : ℝ) * x ^ 2 + (8640 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-109139358 / 625 : ℝ) + (-19841061 / 250 : ℝ) * x + (-14958603 / 1250 : ℝ) * x
      ^ 2 +
        (-367488 / 625 : ℝ) * x ^ 3) +
        √2 * (((154351449 / 1250 : ℝ) + (281080809 / 5000 : ℝ) * x + (5349354 / 625 : ℝ) * x ^ 2 +
          (275616 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-42820241450759 / 78125000 : ℝ) + (-417015197947 / 1562500 : ℝ) * x +
        (-2643765807 / 62500 : ℝ) * x ^ 2 + (-1339992 / 625 : ℝ) * x ^ 3) +
        √2 * (((30274900408581 / 78125000 : ℝ) + (2365420006707 / 12500000 : ℝ) * x +
          (474361747 / 15625 : ℝ) * x ^ 2 + (1004994 / 625 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((51837255559557691587 / 39062500000000000 : ℝ) +
        (19932373142291082759 / 3125000000000000 : ℝ) * x +
        (67281512450532939 / 15625000000000 : ℝ) * x ^ 2 +
        (218376618399 / 312500000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((719654726137413 / 125000000000000 : ℝ) +
        (68707220973155733 / 500000000000000 : ℝ) * x +
        (4291373835910449 / 31250000000000 : ℝ) * x ^ 2 +
        (69662141269281 / 1953125000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3274912057301905600401456797 / 6103515625000000 : ℝ) +
      (122292070142755775642080141 / 244140625000000 : ℝ) * x +
      (2953331534003647004128811 / 15625000000000 : ℝ) * x ^ 2 +
      (180216642192855499053 / 4882812500 : ℝ) * x ^ 3 +
      (3065329144301480591 / 781250000 : ℝ) * x ^ 4 + (2090063341519956 / 9765625 : ℝ) * x ^ 5 +
      (1806961959864 / 390625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((1157856254343481698016812021 / 3051757812500000 : ℝ) +
        (172946995969466432954068731 / 488281250000000 : ℝ) * x +
        (261039214302592048965887 / 1953125000000 : ℝ) * x ^ 2 +
        (2038884643078821989759 / 78125000000 : ℝ) * x ^ 3 +
        (135458512842686586 / 48828125 : ℝ) * x ^ 4 + (1477313648322273 / 9765625 : ℝ) * x ^ 5 +
        (1275502559904 / 390625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((819218692350337416749066439 / 6103515625000000 : ℝ) +
      (61257593127686112166897233 / 488281250000000 : ℝ) * x +
      (7417280929756908213118359 / 156250000000000 : ℝ) * x ^ 2 +
      (182038842985641596043 / 19531250000 : ℝ) * x ^ 3 +
      (1954289014798187749 / 1953125000 : ℝ) * x ^ 4 + (541403146906164 / 9765625 : ℝ) * x ^ 5 +
      (478313459964 / 390625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((523594709995802064457539131501 / 152587890625000000000000000 : ℝ) +
          (7650630646271417765750856203011 / 24414062500000000000000000 : ℝ) * x +
          (62228535546334009546281673447 / 97656250000000000000000 : ℝ) * x ^ 2 +
          (2398035765616378852236616679 / 3906250000000000000000 : ℝ) * x ^ 3 +
          (395137922243990514994133 / 1220703125000000000 : ℝ) * x ^ 4 +
          (41317208675989518555513 / 488281250000000000 : ℝ) * x ^ 5 +
          (4888969995866889357 / 610351562500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2)
          X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-3059550093 / 3125 : ℝ) * X ^ 2 + (-193435194969 / 625000 : ℝ) * X * Y +
      (-23612499 / 500 : ℝ) * Y ^ 2 + (-8617603593 / 15625 : ℝ) * x * X ^ 2 +
      (-532369644969 / 3125000 : ℝ) * x * X * Y + (-59633019 / 2500 : ℝ) * x * Y ^ 2 +
      (-62464428 / 625 : ℝ) * x ^ 2 * X ^ 2 + (-20257338 / 625 : ℝ) * x ^ 2 * X * Y +
      (-2719746 / 625 : ℝ) * x ^ 2 * Y ^ 2 + (-5760 : ℝ) * x ^ 3 * X ^ 2 +
      (-1339992 / 625 : ℝ) * x ^ 3 * X * Y + (-183744 / 625 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-116920186167 / 1562500 : ℝ) + (-931584519 / 31250 : ℝ) * x +
        (-96211692 / 3125 : ℝ) * t + (-3441369 / 1250 : ℝ) * x ^ 2 +
        (-96211692 / 15625 : ℝ) * x * t + (-48105846 / 15625 : ℝ) * t ^ 2) +
        √2 * (((1019850031 / 12500 : ℝ) + (2872534531 / 62500 : ℝ) * x +
          (3023685031 / 62500 : ℝ) * t + (5205369 / 625 : ℝ) * x ^ 2 +
          (11720709 / 625 : ℝ) * x * t + (1202301 / 125 : ℝ) * t ^ 2 + (480 : ℝ) * x ^ 3 +
          (1101534 / 625 : ℝ) * x ^ 2 * t + (1202301 / 625 : ℝ) * x * t ^ 2 +
          (400767 / 625 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11533437 / 2500 : ℝ) + (-1124124 / 625 : ℝ) * x + (-448089 / 250 : ℝ) * t +
        (-453291 / 2500 : ℝ) * x ^ 2 + (-448089 / 1250 : ℝ) * x * t +
        (-448089 / 2500 : ℝ) * t ^ 2) +
        √2 * (((7870833 / 2000 : ℝ) + (19877673 / 10000 : ℝ) * x + (19773633 / 10000 : ℝ) * t +
          (453291 / 1250 : ℝ) * x ^ 2 + (895311 / 1250 : ℝ) * x * t + (89271 / 250 : ℝ) * t ^ 2 +
          (15312 / 625 : ℝ) * x ^ 3 + (45069 / 625 : ℝ) * x ^ 2 * t +
          (89271 / 1250 : ℝ) * x * t ^ 2 + (29757 / 1250 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1073663530813 / 78125000 : ℝ) + (-1371163403 / 250000 : ℝ) * x +
        (-27404059 / 5000 : ℝ) * t + (-68670223 / 125000 : ℝ) * x ^ 2 +
        (-27404059 / 25000 : ℝ) * x * t + (-27404059 / 50000 : ℝ) * t ^ 2) +
        √2 * (((64478398323 / 5000000 : ℝ) + (177456548323 / 25000000 : ℝ) * x +
          (178018898323 / 25000000 : ℝ) * t + (3376223 / 2500 : ℝ) * x ^ 2 +
          (6801183 / 2500 : ℝ) * x * t + (681243 / 500 : ℝ) * t ^ 2 + (55833 / 625 : ℝ) * x ^ 3 +
          (338747 / 1250 : ℝ) * x ^ 2 * t + (681243 / 2500 : ℝ) * x * t ^ 2 +
          (227081 / 2500 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((50692425608766493347 / 1250000000000000 : ℝ) +
        (219920825411634719847 / 6250000000000000 : ℝ) * x +
        (235190253917535388347 / 6250000000000000 : ℝ) * t +
        (564081893694036453 / 62500000000000 : ℝ) * x ^ 2 +
        (1272711794839212033 / 62500000000000 : ℝ) * x * t +
        (131546361225101337 / 12500000000000 : ℝ) * t ^ 2 +
        (424264068711 / 625000000 : ℝ) * x ^ 3 +
        (77890216110583779 / 31250000000000 : ℝ) * x ^ 2 * t +
        (170031038025101337 / 62500000000000 : ℝ) * x * t ^ 2 +
        (56677012675033779 / 62500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((190428917574935421 / 200000000000000 : ℝ) +
        (1012529074495596501 / 1000000000000000 : ℝ) * x +
        (1004057996592699021 / 1000000000000000 : ℝ) * t +
        (41440477990025967 / 125000000000000 : ℝ) * x ^ 2 +
        (81807195873904707 / 125000000000000 : ℝ) * x * t +
        (8143935892633227 / 25000000000000 : ℝ) * t ^ 2 +
        (135340237918809 / 3906250000000 : ℝ) * x ^ 3 +
        (6373719104245353 / 62500000000000 : ℝ) * x ^ 2 * t +
        (12624825892633227 / 125000000000000 : ℝ) * x * t ^ 2 +
        (4208275297544409 / 125000000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((90999056806699579768248367 / 195312500000000000 : ℝ) +
      (68956440922260670982131 / 156250000000000 : ℝ) * x +
      (14426376338929454132951 / 31250000000000 : ℝ) * t +
      (10732270187626011699907 / 62500000000000 : ℝ) * x ^ 2 +
      (57788963480915611982951 / 156250000000000 : ℝ) * x * t +
      (59781663006284415632951 / 312500000000000 : ℝ) * t ^ 2 +
      (278110308424486561 / 7812500000 : ℝ) * x ^ 3 +
      (1853131132049129317 / 15625000000 : ℝ) * x ^ 2 * t +
      (3938122014157921617 / 31250000000 : ℝ) * x * t ^ 2 +
      (134549781725709923 / 3125000000 : ℝ) * t ^ 3 +
      (13168751827481127 / 3125000000 : ℝ) * x ^ 4 +
      (18945128133023827 / 976562500 : ℝ) * x ^ 3 * t +
      (496636177915950539 / 15625000000 : ℝ) * x ^ 2 * t ^ 2 +
      (347894078970109923 / 15625000000 : ℝ) * x * t ^ 3 +
      (353745823680709923 / 62500000000 : ℝ) * t ^ 4 + (106891861497 / 390625 : ℝ) * x ^ 5 +
      (257788854001 / 156250 : ℝ) * x ^ 4 * t + (5813015521533 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
      (3131894103709 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (814670476443 / 390625 : ℝ) * x * t ^ 4 +
      (131517625173 / 312500 : ℝ) * t ^ 5 + (2952552222 / 390625 : ℝ) * x ^ 6 +
      (22948254714 / 390625 : ℝ) * x ^ 5 * t + (26992012837 / 156250 : ℝ) * x ^ 4 * t ^ 2 +
      (199690226253 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
      (638082310163 / 3125000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 1562500 : ℝ) * x * t ^ 5 +
      (43839208391 / 3125000 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((61802949435862165160901 / 195312500000000 : ℝ) +
        (563045584845588821018677 / 1953125000000000 : ℝ) * x +
        (36801074717684617947847 / 122070312500000 : ℝ) * t +
        (324863774875533814173 / 3125000000000 : ℝ) * x ^ 2 +
        (700513068121119553403 / 3125000000000 : ℝ) * x * t +
        (72365206269135037457 / 625000000000 : ℝ) * t ^ 2 +
        (5804803396630713543 / 312500000000 : ℝ) * x ^ 3 +
        (48556472243228881767 / 781250000000 : ℝ) * x ^ 2 * t +
        (206422191491537837457 / 3125000000000 : ℝ) * x * t ^ 2 +
        (70296605080473345819 / 3125000000000 : ℝ) * t ^ 3 +
        (256000789848097 / 156250000 : ℝ) * x ^ 4 +
        (1191126374605849 / 156250000 : ℝ) * x ^ 3 * t +
        (1958732501254083 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
        (85647125659786 / 9765625 : ℝ) * x * t ^ 3 + (27704921794457 / 12500000 : ℝ) * t ^ 4 +
        (2200330045641 / 39062500 : ℝ) * x ^ 5 + (27141555496981 / 78125000 : ℝ) * x ^ 4 * t +
        (123632529806011 / 156250000 : ℝ) * x ^ 3 * t ^ 2 +
        (133560582583527 / 156250000 : ℝ) * x ^ 2 * t ^ 3 +
        (27704921794457 / 62500000 : ℝ) * x * t ^ 4 + (27704921794457 / 312500000 : ℝ) * t ^ 5))
            := by
      rw [hM11, hM22, hM12]
      linear_combination (((3869605428746373787671 / 25000000000000 : ℝ) +
      (9998628494951001337671 / 62500000000000 : ℝ) * x +
      (10504156640724692287671 / 62500000000000 : ℝ) * t +
      (42815979070855065987671 / 625000000000000 : ℝ) * x ^ 2 +
      (46259639206015584387671 / 312500000000000 : ℝ) * x * t +
      (48002163586387966287671 / 625000000000000 : ℝ) * t ^ 2 +
      (488552428146896191 / 31250000000 : ℝ) * x ^ 3 +
      (407688853699546963 / 7812500000 : ℝ) * x ^ 2 * t +
      (1735844366878174401 / 31250000000 : ℝ) * x * t ^ 2 +
      (29708805570581637 / 1562500000 : ℝ) * t ^ 3 +
      (15689912671845091 / 7812500000 : ℝ) * x ^ 4 +
      (144537662492487001 / 15625000000 : ℝ) * x ^ 3 * t +
      (473898255900863549 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (83044879881681637 / 7812500000 : ℝ) * x * t ^ 3 +
      (84507816059331637 / 31250000000 : ℝ) * t ^ 4 + (106891861497 / 781250 : ℝ) * x ^ 5 +
      (257788854001 / 312500 : ℝ) * x ^ 4 * t + (5813015521533 / 3125000 : ℝ) * x ^ 3 * t ^ 2 +
      (3131894103709 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (814670476443 / 781250 : ℝ) * x * t ^ 4 +
      (131517625173 / 625000 : ℝ) * t ^ 5 + (1476276111 / 390625 : ℝ) * x ^ 6 +
      (11474127357 / 390625 : ℝ) * x ^ 5 * t + (26992012837 / 312500 : ℝ) * x ^ 4 * t ^ 2 +
      (199690226253 / 1562500 : ℝ) * x ^ 3 * t ^ 3 +
      (638082310163 / 6250000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 3125000 : ℝ) * x * t ^ 5 +
      (43839208391 / 6250000 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((179824375970896792469531894974781 / 9765625000000000000000000 : ℝ) +
          (3284440460072383923755503965771437 / 97656250000000000000000000 : ℝ) * x +
          (215422679901693193674292641440207 / 6103515625000000000000000 : ℝ) * t +
          (3859337651317878427480136819413 / 156250000000000000000000 : ℝ) * x ^ 2 +
          (8255209402850007136354435911043 / 156250000000000000000000 : ℝ) * x * t +
          (861173493116593045128164696617 / 31250000000000000000000 : ℝ) * t ^ 2 +
          (145759032325740847551632934383 / 15625000000000000000000 : ℝ) * x ^ 3 +
          (1199366750737707956629355043727 / 39062500000000000000000 : ℝ) * x ^ 2 * t +
          (5094356931612895548268731496617 / 156250000000000000000000 : ℝ) * x * t ^ 2 +
          (1756768471581685301633716565539 / 156250000000000000000000 : ℝ) * t ^ 3 +
          (14819890119544267628310457 / 7812500000000000000 : ℝ) * x ^ 4 +
          (67335671390385011866281969 / 7812500000000000000 : ℝ) * x ^ 3 * t +
          (109814785540574042652490123 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (2407761816734630872663733 / 244140625000000000 : ℝ) * x * t ^ 3 +
          (1578424429487182424613617 / 625000000000000000 : ℝ) * t ^ 4 +
          (378872477872114669970721 / 1953125000000000000 : ℝ) * x ^ 5 +
          (4525523555629001432741261 / 3906250000000000000 : ℝ) * x ^ 4 * t +
          (20322937587514482667626691 / 7812500000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (21874781672640104871254287 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (4558330004224083194613617 / 3125000000000000000 : ℝ) * x * t ^ 4 +
          (4616847451330083194613617 / 15625000000000000000 : ℝ) * t ^ 5 +
          (2952552222 / 390625 : ℝ) * x ^ 6 + (22948254714 / 390625 : ℝ) * x ^ 5 * t +
          (26992012837 / 156250 : ℝ) * x ^ 4 * t ^ 2 +
          (199690226253 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
          (638082310163 / 3125000 : ℝ) * x ^ 2 * t ^ 4 +
          (131517625173 / 1562500 : ℝ) * x * t ^ 5 + (43839208391 / 3125000 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y = X ^
      2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3
          + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2543572045203 / 781250 : ℝ) + (-23457553458 / 15625 : ℝ) * x +
        (-3201330222 / 15625 : ℝ) * x ^ 2 + (-4781592 / 625 : ℝ) * x ^ 3) +
        √2 * (((899655065551 / 390625 : ℝ) + (33272692287 / 31250 : ℝ) * x +
          (2294066748 / 15625 : ℝ) * x ^ 2 + (3586194 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-109139358 / 625 : ℝ) + (-19991919 / 250 : ℝ) * x + (-15213501 / 1250 : ℝ) * x
      ^ 2 +
        (-377892 / 625 : ℝ) * x ^ 3) +
        √2 * (((154351449 / 1250 : ℝ) + (283230969 / 5000 : ℝ) * x + (5442123 / 625 : ℝ) * x ^ 2 +
          (283419 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-42820241450759 / 78125000 : ℝ) + (-831578815769 / 3125000 : ℝ) * x +
        (-5245424973 / 125000 : ℝ) * x ^ 2 + (-1317498 / 625 : ℝ) * x ^ 3) +
        √2 * (((30274900408581 / 78125000 : ℝ) + (2358132659707 / 12500000 : ℝ) * x +
          (1881724391 / 62500 : ℝ) * x ^ 2 + (1976247 / 1250 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((51837255559557691587 / 39062500000000000 : ℝ) +
        (13958577283909244019 / 3125000000000000 : ℝ) * x +
        (1074252150091026819 / 390625000000000 : ℝ) * x ^ 2 +
        (14502609604495989 / 31250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((719654726137413 / 125000000000000 : ℝ) +
        (71069764299703653 / 500000000000000 : ℝ) * x +
        (8957365468571151 / 62500000000000 : ℝ) * x ^ 2 +
        (2292299363334303 / 62500000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((3274912057301905600401456797 / 6103515625000000 : ℝ) +
      (112856770541703841785316891 / 244140625000000 : ℝ) * x +
      (12327389326237914200124207 / 78125000000000 : ℝ) * x ^ 2 +
      (2619909674448064758107 / 97656250000 : ℝ) * x ^ 3 +
      (7177799497289272223 / 3125000000 : ℝ) * x ^ 4 + (808170844428171 / 9765625 : ℝ) * x ^ 5 +
      (60455726451 / 156250 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((1157856254343481698016812021 / 3051757812500000 : ℝ) +
        (159603470733252850161652231 / 488281250000000 : ℝ) * x +
        (2179188949919915397604913 / 19531250000000 : ℝ) * x ^ 2 +
        (14820307016864196514873 / 781250000000 : ℝ) * x ^ 3 +
        (1268829116550309237 / 781250000 : ℝ) * x ^ 4 +
        (4571149360885269 / 78125000 : ℝ) * x ^ 5 + (21337315218 / 78125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((819218692350337416749066439 / 6103515625000000 : ℝ) +
      (56506415905460080981504233 / 488281250000000 : ℝ) * x +
      (6183251719543141174847207 / 156250000000000 : ℝ) * x ^ 2 +
      (2638968290012270652907 / 390625000000 : ℝ) * x ^ 3 +
      (4556997042764848009 / 7812500000 : ℝ) * x ^ 4 + (833627117051271 / 39062500 : ℝ) * x ^ 5 +
      (32005972827 / 312500 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((523594709995802064457539131501 / 152587890625000000000000000 : ℝ) +
          (7408476104980911761076540766511 / 24414062500000000000000000 : ℝ) * x +
          (438179705178993799680824001353 / 976562500000000000000000 : ℝ) * x ^ 2 +
          (9910684984598744053700836113 / 39062500000000000000000 : ℝ) * x ^ 3 +
          (2726467711850660080514797 / 39062500000000000000 : ℝ) * x ^ 4 +
          (39266679837574852270989 / 3906250000000000000 : ℝ) * x ^ 5 +
          (1308566485680842529 / 1953125000000000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x +
          2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-3059550093 / 3125 : ℝ) * X ^ 2 + (-193435194969 / 625000 : ℝ) * X * Y +
      (-23612499 / 500 : ℝ) * Y ^ 2 + (-7861851093 / 15625 : ℝ) * x * X ^ 2 +
      (-529557894969 / 3125000 : ℝ) * x * X * Y + (-60153219 / 2500 : ℝ) * x * Y ^ 2 +
      (-50372388 / 625 : ℝ) * x ^ 2 * X ^ 2 + (-20032398 / 625 : ℝ) * x ^ 2 * X * Y +
      (-2771766 / 625 : ℝ) * x ^ 2 * Y ^ 2 + (-2390796 / 625 : ℝ) * x ^ 3 * X ^ 2 +
      (-1317498 / 625 : ℝ) * x ^ 3 * X * Y + (-188946 / 625 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-116920186167 / 1562500 : ℝ) + (-440348592 / 15625 : ℝ) * x +
        (-96211692 / 3125 : ℝ) * t + (-37928379 / 15625 : ℝ) * x ^ 2 +
        (-96211692 / 15625 : ℝ) * x * t + (-48105846 / 15625 : ℝ) * t ^ 2) +
        √2 * (((1019850031 / 12500 : ℝ) + (2620617031 / 62500 : ℝ) * x +
          (3023685031 / 62500 : ℝ) * t + (4197699 / 625 : ℝ) * x ^ 2 +
          (11216874 / 625 : ℝ) * x * t + (1202301 / 125 : ℝ) * t ^ 2 +
          (199233 / 625 : ℝ) * x ^ 3 + (1000767 / 625 : ℝ) * x ^ 2 * t +
          (1202301 / 625 : ℝ) * x * t ^ 2 + (400767 / 625 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11533437 / 2500 : ℝ) + (-2261253 / 1250 : ℝ) * x + (-448089 / 250 : ℝ) * t +
        (-458493 / 2500 : ℝ) * x ^ 2 + (-448089 / 1250 : ℝ) * x * t +
        (-448089 / 2500 : ℝ) * t ^ 2) +
        √2 * (((7870833 / 2000 : ℝ) + (20051073 / 10000 : ℝ) * x + (19773633 / 10000 : ℝ) * t +
          (461961 / 1250 : ℝ) * x ^ 2 + (449823 / 625 : ℝ) * x * t + (89271 / 250 : ℝ) * t ^ 2 +
          (31491 / 1250 : ℝ) * x ^ 3 + (18201 / 250 : ℝ) * x ^ 2 * t +
          (89271 / 1250 : ℝ) * x * t ^ 2 + (29757 / 1250 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1073663530813 / 78125000 : ℝ) + (-686382079 / 125000 : ℝ) * x +
        (-27404059 / 5000 : ℝ) * t + (-137660597 / 250000 : ℝ) * x ^ 2 +
        (-27404059 / 25000 : ℝ) * x * t + (-27404059 / 50000 : ℝ) * t ^ 2) +
        √2 * (((64478398323 / 5000000 : ℝ) + (176519298323 / 25000000 : ℝ) * x +
          (178018898323 / 25000000 : ℝ) * t + (3338733 / 2500 : ℝ) * x ^ 2 +
          (3391219 / 1250 : ℝ) * x * t + (681243 / 500 : ℝ) * t ^ 2 +
          (219583 / 2500 : ℝ) * x ^ 3 + (134749 / 500 : ℝ) * x ^ 2 * t +
          (681243 / 2500 : ℝ) * x * t ^ 2 + (227081 / 2500 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((50692425608766493347 / 1250000000000000 : ℝ) +
        (194471777901800272347 / 6250000000000000 : ℝ) * x +
        (235190253917535388347 / 6250000000000000 : ℝ) * t +
        (441930769654698663 / 62500000000000 : ℝ) * x ^ 2 +
        (600729382909771569 / 31250000000000 : ℝ) * x * t +
        (131546361225101337 / 12500000000000 : ℝ) * t ^ 2 +
        (28175801067166221 / 62500000000000 : ℝ) * x ^ 3 +
        (141529826417233779 / 62500000000000 : ℝ) * x ^ 2 * t +
        (170031038025101337 / 62500000000000 : ℝ) * x * t ^ 2 +
        (56677012675033779 / 62500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((190428917574935421 / 200000000000000 : ℝ) +
        (1026647537667092301 / 1000000000000000 : ℝ) * x +
        (1004057996592699021 / 1000000000000000 : ℝ) * t +
        (42406501148600757 / 125000000000000 : ℝ) * x ^ 2 +
        (41210128726596051 / 62500000000000 : ℝ) * x * t +
        (8143935892633227 / 25000000000000 : ℝ) * t ^ 2 +
        (4453499929259367 / 125000000000000 : ℝ) * x ^ 3 +
        (2574010104869637 / 25000000000000 : ℝ) * x ^ 2 * t +
        (12624825892633227 / 125000000000000 : ℝ) * x * t ^ 2 +
        (4208275297544409 / 125000000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((90999056806699579768248367 / 195312500000000000 : ℝ) +
      (63664039634949671511091 / 156250000000000 : ℝ) * x +
      (14426376338929454132951 / 31250000000000 : ℝ) * t +
      (44792348934523062936119 / 312500000000000 : ℝ) * x ^ 2 +
      (54467797605300939232951 / 156250000000000 : ℝ) * x * t +
      (59781663006284415632951 / 312500000000000 : ℝ) * t ^ 2 +
      (403267281065887933 / 15625000000 : ℝ) * x ^ 3 +
      (1620794737503792407 / 15625000000 : ℝ) * x ^ 2 * t +
      (1887084809067814081 / 15625000000 : ℝ) * x * t ^ 2 +
      (134549781725709923 / 3125000000 : ℝ) * t ^ 3 +
      (30618774257063031 / 12500000000 : ℝ) * x ^ 4 +
      (239753843781872541 / 15625000000 : ℝ) * x ^ 3 * t +
      (901572293319292387 / 31250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (338141171119109923 / 15625000000 : ℝ) * x * t ^ 3 +
      (353745823680709923 / 62500000000 : ℝ) * t ^ 4 + (163781452149 / 1562500 : ℝ) * x ^ 5 +
      (1768423940497 / 1562500 : ℝ) * x ^ 4 * t + (2462992570537 / 781250 : ℝ) * x ^ 3 * t ^ 2 +
      (2936835946689 / 781250 : ℝ) * x ^ 2 * t ^ 3 + (3209917366517 / 1562500 : ℝ) * x * t ^ 4 +
      (131517625173 / 312500 : ℝ) * t ^ 5 + (395135467 / 625000 : ℝ) * x ^ 6 +
      (50642462713 / 1562500 : ℝ) * x ^ 5 * t + (420666437789 / 3125000 : ℝ) * x ^ 4 * t ^ 2 +
      (180184410551 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
      (618576494461 / 3125000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 1562500 : ℝ) * x * t ^ 5 +
      (43839208391 / 3125000 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((61802949435862165160901 / 195312500000000 : ℝ) +
        (65011612556247547180069 / 244140625000000 : ℝ) * x +
        (36801074717684617947847 / 122070312500000 : ℝ) * t +
        (272074796126068660283 / 3125000000000 : ℝ) * x ^ 2 +
        (330974038585367425729 / 1562500000000 : ℝ) * x * t +
        (72365206269135037457 / 625000000000 : ℝ) * t ^ 2 +
        (42566673187239145041 / 3125000000000 : ℝ) * x ^ 3 +
        (171524985858067436679 / 3125000000000 : ℝ) * x ^ 2 * t +
        (198976151908400837457 / 3125000000000 : ℝ) * x * t ^ 2 +
        (70296605080473345819 / 3125000000000 : ℝ) * t ^ 3 +
        (306297149421541 / 312500000 : ℝ) * x ^ 4 + (96548021463817 / 15625000 : ℝ) * x ^ 3 * t +
        (1809811709591343 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
        (672766939306393 / 78125000 : ℝ) * x * t ^ 3 + (27704921794457 / 12500000 : ℝ) * t ^ 4 +
        (7151901632173 / 312500000 : ℝ) * x ^ 5 + (78259377699937 / 312500000 : ℝ) * x ^ 4 * t +
        (108740450639737 / 156250000 : ℝ) * x ^ 3 * t ^ 2 +
        (128596556194769 / 156250000 : ℝ) * x ^ 2 * t ^ 3 +
        (27704921794457 / 62500000 : ℝ) * x * t ^ 4 + (27704921794457 / 312500000 : ℝ) * t ^ 5))
            := by
      rw [hM11, hM22, hM12]
      linear_combination (((3869605428746373787671 / 25000000000000 : ℝ) +
      (9156081585328183087671 / 62500000000000 : ℝ) * x +
      (10504156640724692287671 / 62500000000000 : ℝ) * t +
      (35224436599830656487671 / 625000000000000 : ℝ) * x ^ 2 +
      (43355431905394947887671 / 312500000000000 : ℝ) * x * t +
      (48002163586387966287671 / 625000000000000 : ℝ) * t ^ 2 +
      (43547977549409637 / 3906250000 : ℝ) * x ^ 3 +
      (176887170406576549 / 3906250000 : ℝ) * x ^ 2 * t +
      (414509438654242009 / 7812500000 : ℝ) * x * t ^ 2 +
      (29708805570581637 / 1562500000 : ℝ) * t ^ 3 +
      (36055119303789091 / 31250000000 : ℝ) * x ^ 4 +
      (14210934558652591 / 1953125000 : ℝ) * x ^ 3 * t +
      (107220535448636819 / 7812500000 : ℝ) * x ^ 2 * t ^ 2 +
      (80606652918931637 / 7812500000 : ℝ) * x * t ^ 3 +
      (84507816059331637 / 31250000000 : ℝ) * t ^ 4 + (163781452149 / 3125000 : ℝ) * x ^ 5 +
      (1768423940497 / 3125000 : ℝ) * x ^ 4 * t + (2462992570537 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
      (2936835946689 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (3209917366517 / 3125000 : ℝ) * x * t ^ 4 +
      (131517625173 / 625000 : ℝ) * t ^ 5 + (395135467 / 1250000 : ℝ) * x ^ 6 +
      (50642462713 / 3125000 : ℝ) * x ^ 5 * t + (420666437789 / 6250000 : ℝ) * x ^ 4 * t ^ 2 +
      (180184410551 / 1562500 : ℝ) * x ^ 3 * t ^ 3 +
      (618576494461 / 6250000 : ℝ) * x ^ 2 * t ^ 4 + (131517625173 / 3125000 : ℝ) * x * t ^ 5 +
      (43839208391 / 6250000 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((179824375970896792469531894974781 / 9765625000000000000000000 : ℝ) +
          (376737887018483995670859183789789 / 12207031250000000000000000 : ℝ) * x +
          (215422679901693193674292641440207 / 6103515625000000000000000 : ℝ) * t +
          (3157581134098542285894727552323 / 156250000000000000000000 : ℝ) * x ^ 2 +
          (3830500094495067472404542076249 / 78125000000000000000000 : ℝ) * x * t +
          (861173493116593045128164696617 / 31250000000000000000000 : ℝ) * t ^ 2 +
          (1022754484319344326729093942121 / 156250000000000000000000 : ℝ) * x ^ 3 +
          (4079299310662090535595816673199 / 156250000000000000000000 : ℝ) * x ^ 2 * t +
          (4801109459725961620548034496617 / 156250000000000000000000 : ℝ) * x * t ^ 2 +
          (1756768471581685301633716565539 / 156250000000000000000000 : ℝ) * t ^ 3 +
          (16614988679814956054038621 / 15625000000000000000 : ℝ) * x ^ 4 +
          (5160716120339359957879777 / 781250000000000000 : ℝ) * x ^ 3 * t +
          (97420060076912536848076183 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (36963486285378316208085233 / 3906250000000000000 : ℝ) * x * t ^ 3 +
          (1578424429487182424613617 / 625000000000000000 : ℝ) * t ^ 4 +
          (1132098707238664262477413 / 15625000000000000000 : ℝ) * x ^ 5 +
          (12150465738636508226421497 / 15625000000000000000 : ℝ) * x ^ 4 * t +
          (16940814701668549362185297 / 7812500000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (20275209774589793769440489 / 7812500000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (4460800925714083194613617 / 3125000000000000000 : ℝ) * x * t ^ 4 +
          (4616847451330083194613617 / 15625000000000000000 : ℝ) * t ^ 5 +
          (395135467 / 625000 : ℝ) * x ^ 6 + (50642462713 / 1562500 : ℝ) * x ^ 5 * t +
          (420666437789 / 3125000 : ℝ) * x ^ 4 * t ^ 2 +
          (180184410551 / 781250 : ℝ) * x ^ 3 * t ^ 3 +
          (618576494461 / 3125000 : ℝ) * x ^ 2 * t ^ 4 +
          (131517625173 / 1562500 : ℝ) * x * t ^ 5 + (43839208391 / 3125000 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y =
      X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51 / 100) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid4Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid4_OS_O1 hx ht,
      fun _ ht => mixedGrid4_OS_O4 hx ht, mixedGrid4_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid4_OElo_O1 hx ht,
      fun _ ht => mixedGrid4_OElo_O4 hx ht, mixedGrid4_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid4_OEhi_O1 hx ht,
      fun _ ht => mixedGrid4_OEhi_O4 hx ht, mixedGrid4_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid4_OOlo_O6 hx ht,
      fun _ ht => mixedGrid4_OOlo_O4 hx ht, mixedGrid4_OOlo_O3 hx, mixedGrid4_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid4_OOhi_O6 hx ht,
      fun _ ht => mixedGrid4_OOhi_O4 hx ht, mixedGrid4_OOhi_O3 hx, mixedGrid4_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid4_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51 / 100) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid4Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid4_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid4_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid4_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid4_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid4_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid4_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid4_iso_sig :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (2401 / 2550 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ)
          (-1) ((51 / 100) + 1) +
      (757401 / 755000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (2401 / 2550 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ)
          (-1) ((51 / 100) + 1) +
      (757401 / 755000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2) =
      ((-10845869703361655271457 / 24065625000000000 : ℝ)) +
      √2 * (((5115844477794296559183 / 16043750000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-257689435299083077709 / 2406562500000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1295052369378294817727190023113 / 4813125000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid4_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) (-1) ((51 / 100) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) (-1) ((51 / 100) + 3 + t) =
      ((-41582319591 / 312500000 : ℝ) + (-520307307 / 6250000 : ℝ) * t +
      (-1482357 / 125000 : ℝ) * t ^ 2) +
      √2 * (((123229201797 / 1250000000 : ℝ) + (997392793 / 12500000 : ℝ) * t +
        (2762019 / 125000 : ℝ) * t ^ 2 + (2623 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((794313009734697557889 / 125000000000000000000 : ℝ) +
      (36991180087069399941 / 1250000000000000000 : ℝ) * t +
      (242372772932362503 / 12500000000000000 : ℝ) * t ^ 2 +
      (370948217409651 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 + t) =
      ((-27748004089631 / 625000000 : ℝ) + (-122747061283 / 6250000 : ℝ) * t +
      (-272166433 / 125000 : ℝ) * t ^ 2) +
      √2 * (((9713182459783 / 250000000 : ℝ) + (291371917943 / 12500000 : ℝ) * t +
        (610932267 / 125000 : ℝ) * t ^ 2 + (451539 / 1250 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((263731273254711568716571 / 25000000000000000000 : ℝ) +
      (16656799548274935260491 / 1250000000000000000 : ℝ) * t +
      (59182226468084999279 / 12500000000000000 : ℝ) * t ^ 2 +
      (63857257773898743 / 125000000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid4_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) (1 + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-120991172967 / 1562500 : ℝ) + (-96211692 / 3125 : ℝ) * t +
        (-48105846 / 15625 : ℝ) * t ^ 2) +
        √2 * (((1100463631 / 12500 : ℝ) + (3104298631 / 62500 : ℝ) * t +
          (1202301 / 125 : ℝ) * t ^ 2 + (400767 / 625 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11491821 / 2500 : ℝ) + (-448089 / 250 : ℝ) * t + (-448089 / 2500 : ℝ) * t ^ 2) +
        √2 * (((1563069 / 400 : ℝ) + (3943629 / 2000 : ℝ) * t + (89271 / 250 : ℝ) * t ^ 2 +
          (29757 / 1250 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1072863153313 / 78125000 : ℝ) + (-27404059 / 5000 : ℝ) * t +
        (-27404059 / 50000 : ℝ) * t ^ 2) +
        √2 * (((64778318323 / 5000000 : ℝ) + (178318818323 / 25000000 : ℝ) * t +
          (681243 / 500 : ℝ) * t ^ 2 + (227081 / 2500 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((58836120811913516547 / 1250000000000000 : ℝ) +
        (246590738560682411547 / 6250000000000000 : ℝ) * t +
        (131546361225101337 / 12500000000000 : ℝ) * t ^ 2 +
        (56677012675033779 / 62500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((37182201872011353 / 40000000000000 : ℝ) +
        (199242161675564073 / 200000000000000 : ℝ) * t +
        (8143935892633227 / 25000000000000 : ℝ) * t ^ 2 +
        (4208275297544409 / 125000000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((101504070481355578510328367 / 195312500000000000 : ℝ) +
      (15484586379682949412951 / 31250000000000 : ℝ) * t +
      (62400338303197910912951 / 312500000000000 : ℝ) * t ^ 2 +
      (137670712238029923 / 3125000000 : ℝ) * t ^ 3 +
      (356866754193029923 / 62500000000 : ℝ) * t ^ 4 + (131517625173 / 312500 : ℝ) * t ^ 5 +
      (43839208391 / 3125000 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((68640533208796916133401 / 195312500000000 : ℝ) +
        (78414061871576673638819 / 244140625000000 : ℝ) * t +
        (74747938935738877457 / 625000000000 : ℝ) * t ^ 2 +
        (71090849302674625819 / 3125000000000 : ℝ) * t ^ 3 +
        (27704921794457 / 12500000 : ℝ) * t ^ 4 + (27704921794457 / 312500000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4404272411461777467671 / 25000000000000 : ℝ) +
      (11428939937480095967671 / 62500000000000 : ℝ) * t +
      (50487412139303369967671 / 625000000000000 : ℝ) * t ^ 2 +
      (30489038198661637 / 1562500000 : ℝ) * t ^ 3 +
      (85288048687411637 / 31250000000 : ℝ) * t ^ 4 + (131517625173 / 625000 : ℝ) * t ^ 5 +
      (43839208391 / 6250000 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((221584874424009969567662174247281 / 9765625000000000000000000 : ℝ) +
          (503955065559243229730741602698539 / 12207031250000000000000000 : ℝ) * t +
          (954556380176091901998787736617 / 31250000000000000000000 : ℝ) * t ^ 2 +
          (1856653449653735077923924245539 / 156250000000000000000000 : ℝ) * t ^ 3 +
          (1609633734610382424613617 / 625000000000000000 : ℝ) * t ^ 4 +
          (4616847451330083194613617 / 15625000000000000000 : ℝ) * t ^ 5 +
          (43839208391 / 3125000 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) (1 + 4 + t) X Y = X ^ 2 * M11 + 2 * X
      * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 (51 /
          100) +
      (2401 / 2550 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ)
          (-1) ((51 / 100) + 1) +
      (757401 / 755000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-31294308265320849351457 / 20215125000000000 : ℝ)) +
        √2 * (((4917431009276207013061 / 4492250000000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-36583629 / 625 : ℝ)) +
        √2 * (((103476489 / 2500 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-13037365094809 / 78125000 : ℝ)) +
        √2 * (((18437481234487 / 156250000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((2217768934343380821108120123031146375707767 /
          1443937500000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((834532637595928320601607602509 / 625000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((11106818415500511149714260335637 / 88476562500000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((934591087658185219507831333919033 / 10528710937500000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((220289744721193292376908940567949 / 7019140625000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((30475209260691330158498909308285286553241034269 /
            60164062500000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid4Alpha (51 / 100) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ) 1 (51 /
          100) +
      (2401 / 2550 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 / 10000 : ℝ)
          (-1) ((51 / 100) + 1) +
      (757401 / 755000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid4Alpha (51 / 100) 1 (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid4Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-792420294274890277709 / 2021512500000000 : ℝ) * X ^ 2 +
      (-256008224907 / 3125000 : ℝ) * X * Y + (-36058041 / 2500 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid4_casimir_sigma : casimir3d (51 / 100) 0 = (-12699 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid4_casimir_eps : casimir3d 1 0 = (-2 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid4_b2_eps : casimir3d_b2 1 0 = (1 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid4_b1_sigma : rpB1 (51 / 100) 0 (1 - (51 / 100)) = (2401 / 2550 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid4_b2_sigma : rpB2Scalar (51 / 100) (1 - (51 / 100)) = (757401 / 755000 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid4_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid4Alpha (51 / 100) 1 := by
  unfold mixedSigmaLead
  rw [mixedGrid4_casimir_sigma, mixedGrid4_b1_sigma, mixedGrid4_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid4_iso_sig

theorem mixedGrid4_kappa_le : (25 / 21 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((51 / 100) : ℝ) - 1) :=
  mixedGrid_kappa_p9 (by norm_num)

theorem mixedGrid4_isolated_nonneg (S : MixedCorrelator3DSolution (51 / 100) 1) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid4Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid4Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid4Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid4_kappa_le mixedGrid4_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid4_casimir_sigma, mixedGrid4_casimir_eps, mixedGrid4_b2_eps, mixedGrid4_b1_sigma,
        mixedGrid4_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid4_iso_core X Y
  · rw [mixedGrid4_casimir_eps]; exact mixedGrid4_iso_etail ht X Y
  · rw [mixedGrid4_casimir_sigma]; exact mixedGrid4_iso_sm ht
  · rw [mixedGrid4_casimir_sigma]; exact mixedGrid4_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(51/100, 1)``. -/
theorem mixedGrid4_excludes (S : MixedCorrelator3DSolution (51 / 100) 1) : False :=
  S.exclusion mixedGrid4Alpha mixedGrid4Alpha_identity_pos (mixedGrid4_isolated_nonneg S)
    (fun i x y => mixedGrid4_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid4_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid4_excludes_exact (S : MixedCorrelator3DSolutionExact (51 / 100) 1) : False :=
  mixedGrid4_excludes S.toSolution

end MixedGrid4

/-! ### Grid point 5: `(Δ_σ, Δ_ε) = (53/100, 1)` -/

section MixedGrid5

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(53/100, 1)``. -/
def mixedGrid5Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 4789 / 200, -1053 / 50]
  | ⟨1, _⟩ => ![30, 1531 / 1000, 87 / 1000]
  | ⟨2, _⟩ => ![30, 9097 / 1000, -79 / 1000]
  | ⟨3, _⟩ => ![30, 229 / 25, -79 / 1000]
  | ⟨4, _⟩ => ![-2161 / 125, -1103 / 1000, -123 / 200]

theorem mixedGrid5Alpha_identity :
    mixedPair mixedGrid5Alpha (mixedIdentityVec (53 / 100) 1) = (87111 / 12500000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid5Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid5Alpha_identity_pos : 0 < mixedPair mixedGrid5Alpha (mixedIdentityVec (53 / 100)
    1) := by
  rw [mixedGrid5Alpha_identity]; norm_num

theorem mixedGrid5_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (-1) (3 + x + t) =
      ((5011426047 / 250000000 : ℝ) + (54573 / 6250 : ℝ) * x + (4224 / 3125 : ℝ) * t +
      (16783 / 6250 : ℝ) * x ^ 2 + (1408 / 3125 : ℝ) * x * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((5442207 / 2500000 : ℝ) + (47174069 / 2500000 : ℝ) * x + (47174069 / 2500000 : ℝ) * t +
        (1134 / 125 : ℝ) * x ^ 2 + (2268 / 125 : ℝ) * x * t + (1134 / 125 : ℝ) * t ^ 2 +
        (126 / 125 : ℝ) * x ^ 3 + (378 / 125 : ℝ) * x ^ 2 * t + (378 / 125 : ℝ) * x * t ^ 2 +
        (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((5781070341862495059 / 250000000000000000 : ℝ) +
      (8854340817197818353 / 250000000000000000 : ℝ) * x +
      (7009340817197818353 / 250000000000000000 : ℝ) * t +
      (96968908986379 / 6250000000000 : ℝ) * x ^ 2 +
      (81593908986379 / 3125000000000 : ℝ) * x * t +
      (81593908986379 / 6250000000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * x ^ 3 +
      (26728636328793 / 6250000000000 : ℝ) * x ^ 2 * t +
      (26728636328793 / 6250000000000 : ℝ) * x * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-2230745662999 / 50000000 : ℝ) + (-55578832 / 3125 : ℝ) * x + (-89011 / 5 : ℝ) * t +
      (-11091013 / 6250 : ℝ) * x ^ 2 + (-89011 / 25 : ℝ) * x * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((20986279267 / 500000 : ℝ) + (57610879267 / 2500000 : ℝ) * x +
        (57658279267 / 2500000 : ℝ) * t + (548816 / 125 : ℝ) * x ^ 2 +
        (1099686 / 125 : ℝ) * x * t + (110016 / 25 : ℝ) * t ^ 2 + (36514 / 125 : ℝ) * x ^ 3 +
        (109858 / 125 : ℝ) * x ^ 2 * t + (110016 / 125 : ℝ) * x * t ^ 2 +
        (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((737162413308574238279 / 50000000000000000 : ℝ) +
      (3701102119945204438279 / 250000000000000000 : ℝ) * x +
      (3703562052230838238279 / 250000000000000000 : ℝ) * t +
      (3464517315285337 / 781250000000 : ℝ) * x ^ 2 +
      (55506792777420791 / 6250000000000 : ℝ) * x * t +
      (173563467621403 / 39062500000 : ℝ) * t ^ 2 +
      (2581929700818909 / 6250000000000 : ℝ) * x ^ 3 +
      (7768133676742173 / 6250000000000 : ℝ) * x ^ 2 * t +
      (243103311371403 / 195312500000 : ℝ) * x * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 0 + 2)
          := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-44548158087391 / 25000000 : ℝ) + (-270649260401 / 312500 : ℝ) * x +
      (-429108717 / 3125 : ℝ) * x ^ 2 + (-876336 / 125 : ℝ) * x ^ 3) +
      √2 * (((15750174266477 / 12500000 : ℝ) + (767683227003 / 1250000 : ℝ) * x +
        (308020378 / 3125 : ℝ) * x ^ 2 + (657252 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-62958837801 / 125000 : ℝ) + (-172832637801 / 625000 : ℝ) * x +
      (-6585792 / 125 : ℝ) * x ^ 2 + (-438168 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3101364723983967049 / 1250000000000000000 : ℝ) +
      (307098962761000867711 / 125000000000000000 : ℝ) * x +
      (324893952696698793 / 156250000000000 : ℝ) * x ^ 2 +
      (1328967307370181 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((8701426047 / 250000000 : ℝ) + (54573 / 6250 : ℝ) * x + (4224 / 3125 : ℝ) * t +
      (16783 / 6250 : ℝ) * x ^ 2 + (1408 / 3125 : ℝ) * x * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((5442207 / 2500000 : ℝ) + (47174069 / 2500000 : ℝ) * x + (47174069 / 2500000 : ℝ) * t +
        (1134 / 125 : ℝ) * x ^ 2 + (2268 / 125 : ℝ) * x * t + (1134 / 125 : ℝ) * t ^ 2 +
        (126 / 125 : ℝ) * x ^ 3 + (378 / 125 : ℝ) * x ^ 2 * t + (378 / 125 : ℝ) * x * t ^ 2 +
        (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((9471070341862495059 / 250000000000000000 : ℝ) +
      (8854340817197818353 / 250000000000000000 : ℝ) * x +
      (7009340817197818353 / 250000000000000000 : ℝ) * t +
      (96968908986379 / 6250000000000 : ℝ) * x ^ 2 +
      (81593908986379 / 3125000000000 : ℝ) * x * t +
      (81593908986379 / 6250000000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * x ^ 3 +
      (26728636328793 / 6250000000000 : ℝ) * x ^ 2 * t +
      (26728636328793 / 6250000000000 : ℝ) * x * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-2229048286999 / 50000000 : ℝ) + (-55578832 / 3125 : ℝ) * x + (-89011 / 5 : ℝ) * t +
      (-11091013 / 6250 : ℝ) * x ^ 2 + (-89011 / 25 : ℝ) * x * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((20967319267 / 500000 : ℝ) + (57591919267 / 2500000 : ℝ) * x +
        (57639319267 / 2500000 : ℝ) * t + (548816 / 125 : ℝ) * x ^ 2 +
        (1099686 / 125 : ℝ) * x * t + (110016 / 25 : ℝ) * t ^ 2 + (36514 / 125 : ℝ) * x ^ 3 +
        (109858 / 125 : ℝ) * x ^ 2 * t + (110016 / 125 : ℝ) * x * t ^ 2 +
        (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((736178440394320718279 / 50000000000000000 : ℝ) +
      (3698420771030950918279 / 250000000000000000 : ℝ) * x +
      (3700880703316584718279 / 250000000000000000 : ℝ) * t +
      (3464517315285337 / 781250000000 : ℝ) * x ^ 2 +
      (55506792777420791 / 6250000000000 : ℝ) * x * t +
      (173563467621403 / 39062500000 : ℝ) * t ^ 2 +
      (2581929700818909 / 6250000000000 : ℝ) * x ^ 3 +
      (7768133676742173 / 6250000000000 : ℝ) * x ^ 2 * t +
      (243103311371403 / 195312500000 : ℝ) * x * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0 + 2) =
      ((-44510129703391 / 25000000 : ℝ) + (-270592380401 / 312500 : ℝ) * x +
      (-429108717 / 3125 : ℝ) * x ^ 2 + (-876336 / 125 : ℝ) * x ^ 3) +
      √2 * (((15736739738477 / 12500000 : ℝ) + (767512587003 / 1250000 : ℝ) * x +
        (308020378 / 3125 : ℝ) * x ^ 2 + (657252 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-62901957801 / 125000 : ℝ) + (-172775757801 / 625000 : ℝ) * x +
      (-6585792 / 125 : ℝ) * x ^ 2 + (-438168 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4591394560032831049 / 1250000000000000000 : ℝ) +
      (305718822532719187711 / 125000000000000000 : ℝ) * x +
      (324893952696698793 / 156250000000000 : ℝ) * x ^ 2 +
      (1328967307370181 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((8701426047 / 250000000 : ℝ) + (65724 / 3125 : ℝ) * x + (4224 / 3125 : ℝ) * t +
      (16079 / 3125 : ℝ) * x ^ 2 + (1408 / 3125 : ℝ) * x * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((5442207 / 2500000 : ℝ) + (47174069 / 2500000 : ℝ) * x + (47174069 / 2500000 : ℝ) * t +
        (1134 / 125 : ℝ) * x ^ 2 + (2268 / 125 : ℝ) * x * t + (1134 / 125 : ℝ) * t ^ 2 +
        (126 / 125 : ℝ) * x ^ 3 + (378 / 125 : ℝ) * x ^ 2 * t + (378 / 125 : ℝ) * x * t ^ 2 +
        (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((9471070341862495059 / 250000000000000000 : ℝ) +
      (11929340817197818353 / 250000000000000000 : ℝ) * x +
      (7009340817197818353 / 250000000000000000 : ℝ) * t +
      (112343908986379 / 6250000000000 : ℝ) * x ^ 2 +
      (81593908986379 / 3125000000000 : ℝ) * x * t +
      (81593908986379 / 6250000000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * x ^ 3 +
      (26728636328793 / 6250000000000 : ℝ) * x ^ 2 * t +
      (26728636328793 / 6250000000000 : ℝ) * x * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-2229048286999 / 50000000 : ℝ) + (-55490427 / 3125 : ℝ) * x + (-89011 / 5 : ℝ) * t +
      (-11055651 / 6250 : ℝ) * x ^ 2 + (-89011 / 25 : ℝ) * x * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((20967319267 / 500000 : ℝ) + (57512919267 / 2500000 : ℝ) * x +
        (57639319267 / 2500000 : ℝ) * t + (547236 / 125 : ℝ) * x ^ 2 +
        (1098896 / 125 : ℝ) * x * t + (110016 / 25 : ℝ) * t ^ 2 + (36356 / 125 : ℝ) * x ^ 3 +
        (4388 / 5 : ℝ) * x ^ 2 * t + (110016 / 125 : ℝ) * x * t ^ 2 + (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((736178440394320718279 / 50000000000000000 : ℝ) +
      (3694320883888227918279 / 250000000000000000 : ℝ) * x +
      (3700880703316584718279 / 250000000000000000 : ℝ) * t +
      (13819888825427733 / 3125000000000 : ℝ) * x ^ 2 +
      (6931366417713397 / 781250000000 : ℝ) * x * t +
      (173563467621403 / 39062500000 : ℝ) * t ^ 2 +
      (1285378706838093 / 3125000000000 : ℝ) * x ^ 3 +
      (155139227791989 / 125000000000 : ℝ) * x ^ 2 * t +
      (243103311371403 / 195312500000 : ℝ) * x * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x
          + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0 +
          2) =
      ((-44510129703391 / 25000000 : ℝ) + (-270196251401 / 312500 : ℝ) * x +
      (-427842459 / 3125 : ℝ) * x ^ 2 + (-872544 / 125 : ℝ) * x ^ 3) +
      √2 * (((15736739738477 / 12500000 : ℝ) + (766393043003 / 1250000 : ℝ) * x +
        (307105106 / 3125 : ℝ) * x ^ 2 + (654408 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-62901957801 / 125000 : ℝ) + (-172538757801 / 625000 : ℝ) * x +
      (-6566832 / 125 : ℝ) * x ^ 2 + (-436272 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4591394560032831049 / 1250000000000000000 : ℝ) +
      (305842991685723259711 / 125000000000000000 : ℝ) * x +
      (323487348913823061 / 156250000000000 : ℝ) * x ^ 2 +
      (661608361542837 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((5405666047 / 250000000 : ℝ) + (26639 / 6250 : ℝ) * x + (5632 / 3125 : ℝ) * t +
      (16783 / 6250 : ℝ) * x ^ 2 + (1408 / 3125 : ℝ) * x * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((19454069 / 625000 : ℝ) + (100094069 / 2500000 : ℝ) * x +
        (100094069 / 2500000 : ℝ) * t + (1512 / 125 : ℝ) * x ^ 2 + (3024 / 125 : ℝ) * x * t +
        (1512 / 125 : ℝ) * t ^ 2 + (126 / 125 : ℝ) * x ^ 3 + (378 / 125 : ℝ) * x ^ 2 * t +
        (378 / 125 : ℝ) * x * t ^ 2 + (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4102637334058178353 / 62500000000000000 : ℝ) +
      (15220998989259858353 / 250000000000000000 : ℝ) * x +
      (14605998989259858353 / 250000000000000000 : ℝ) * t +
      (30924386328793 / 1562500000000 : ℝ) * x ^ 2 +
      (27080636328793 / 781250000000 : ℝ) * x * t +
      (27080636328793 / 1562500000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * x ^ 3 +
      (26728636328793 / 6250000000000 : ℝ) * x ^ 2 * t +
      (26728636328793 / 6250000000000 : ℝ) * x * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-1429646662999 / 50000000 : ℝ) + (-44487819 / 3125 : ℝ) * x + (-356044 / 25 : ℝ) * t +
      (-11091013 / 6250 : ℝ) * x ^ 2 + (-89011 / 25 : ℝ) * x * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((14385319267 / 625000 : ℝ) + (37842759267 / 2500000 : ℝ) * x +
        (37855399267 / 2500000 : ℝ) * t + (439274 / 125 : ℝ) * x ^ 2 +
        (175994 / 25 : ℝ) * x * t + (440064 / 125 : ℝ) * t ^ 2 + (36514 / 125 : ℝ) * x ^ 3 +
        (109858 / 125 : ℝ) * x ^ 2 * t + (110016 / 125 : ℝ) * x * t ^ 2 +
        (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((247333031892636718279 / 62500000000000000 : ℝ) +
      (1792748819289439998279 / 250000000000000000 : ℝ) * x +
      (1793121905232275678279 / 250000000000000000 : ℝ) * t +
      (19970349419825969 / 6250000000000 : ℝ) * x ^ 2 +
      (7994105084787289 / 1250000000000 : ℝ) * x * t +
      (156178506683903 / 48828125000 : ℝ) * t ^ 2 +
      (2581929700818909 / 6250000000000 : ℝ) * x ^ 3 +
      (7768133676742173 / 6250000000000 : ℝ) * x ^ 2 * t +
      (243103311371403 / 195312500000 : ℝ) * x * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-44548158087391 / 25000000 : ℝ) + (-270807712001 / 312500 : ℝ) * x +
      (-429298317 / 3125 : ℝ) * x ^ 2 + (-876336 / 125 : ℝ) * x ^ 3) +
      √2 * (((15750174266477 / 12500000 : ℝ) + (768131044603 / 1250000 : ℝ) * x +
        (308162578 / 3125 : ℝ) * x ^ 2 + (657252 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-62958837801 / 125000 : ℝ) + (-172927437801 / 625000 : ℝ) * x +
      (-6589584 / 125 : ℝ) * x ^ 2 + (-438168 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3101364723983967049 / 1250000000000000000 : ℝ) +
      (307049295099799238911 / 125000000000000000 : ℝ) * x +
      (325469011125149493 / 156250000000000 : ℝ) * x ^ 2 +
      (1328967307370181 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (x + x ^ 2) (-1) (2 + x + 2) =
      ((-45066456777 / 125000000 : ℝ) + (-276588707 / 312500 : ℝ) * x +
      (-756153 / 3125 : ℝ) * x ^ 2 + (-3024 / 125 : ℝ) * x ^ 3) +
      √2 * (((16315622609 / 62500000 : ℝ) + (791553021 / 1250000 : ℝ) * x +
        (560802 / 3125 : ℝ) * x ^ 2 + (2268 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-58362207 / 156250 : ℝ) + (-300282207 / 625000 : ℝ) * x + (-18144 / 125
        : ℝ) * x ^ 2 +
      (-1512 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((54054638365840362333 / 6250000000000000000 : ℝ) +
      (1307018963314541977 / 125000000000000000 : ℝ) * x +
      (1847039710211037 / 156250000000000 : ℝ) * x ^ 2 +
      (4585908986379 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((5405666047 / 250000000 : ℝ) + (36382 / 3125 : ℝ) * x + (5632 / 3125 : ℝ) * t +
      (16079 / 3125 : ℝ) * x ^ 2 + (1408 / 3125 : ℝ) * x * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((19454069 / 625000 : ℝ) + (100094069 / 2500000 : ℝ) * x +
        (100094069 / 2500000 : ℝ) * t + (1512 / 125 : ℝ) * x ^ 2 + (3024 / 125 : ℝ) * x * t +
        (1512 / 125 : ℝ) * t ^ 2 + (126 / 125 : ℝ) * x ^ 3 + (378 / 125 : ℝ) * x ^ 2 * t +
        (378 / 125 : ℝ) * x * t ^ 2 + (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4102637334058178353 / 62500000000000000 : ℝ) +
      (17065998989259858353 / 250000000000000000 : ℝ) * x +
      (14605998989259858353 / 250000000000000000 : ℝ) * t +
      (34768136328793 / 1562500000000 : ℝ) * x ^ 2 +
      (27080636328793 / 781250000000 : ℝ) * x * t +
      (27080636328793 / 1562500000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * x ^ 3 +
      (26728636328793 / 6250000000000 : ℝ) * x ^ 2 * t +
      (26728636328793 / 6250000000000 : ℝ) * x * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-1429646662999 / 50000000 : ℝ) + (-44434776 / 3125 : ℝ) * x + (-356044 / 25 : ℝ) * t +
      (-11055651 / 6250 : ℝ) * x ^ 2 + (-89011 / 25 : ℝ) * x * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((14385319267 / 625000 : ℝ) + (37804839267 / 2500000 : ℝ) * x +
        (37855399267 / 2500000 : ℝ) * t + (438168 / 125 : ℝ) * x ^ 2 +
        (879496 / 125 : ℝ) * x * t + (440064 / 125 : ℝ) * t ^ 2 + (36356 / 125 : ℝ) * x ^ 3 +
        (4388 / 5 : ℝ) * x ^ 2 * t + (110016 / 125 : ℝ) * x * t ^ 2 + (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((247333031892636718279 / 62500000000000000 : ℝ) +
      (1791629561460932958279 / 250000000000000000 : ℝ) * x +
      (1793121905232275678279 / 250000000000000000 : ℝ) * t +
      (4981876352456727 / 1562500000000 : ℝ) * x ^ 2 +
      (9984252140627069 / 1562500000000 : ℝ) * x * t +
      (156178506683903 / 48828125000 : ℝ) * t ^ 2 +
      (1285378706838093 / 3125000000000 : ℝ) * x ^ 3 +
      (155139227791989 / 125000000000 : ℝ) * x ^ 2 * t +
      (243103311371403 / 195312500000 : ℝ) * x * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1 + 2) =
      ((-44548158087391 / 25000000 : ℝ) + (-270570034601 / 312500 : ℝ) * x +
      (-428221659 / 3125 : ℝ) * x ^ 2 + (-872544 / 125 : ℝ) * x ^ 3) +
      √2 * (((15750174266477 / 12500000 : ℝ) + (767459318203 / 1250000 : ℝ) * x +
        (307389506 / 3125 : ℝ) * x ^ 2 + (654408 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-62958837801 / 125000 : ℝ) + (-172785237801 / 625000 : ℝ) * x +
      (-6574416 / 125 : ℝ) * x ^ 2 + (-436272 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3101364723983967049 / 1250000000000000000 : ℝ) +
      (307123796591601682111 / 125000000000000000 : ℝ) * x +
      (324637465770724461 / 156250000000000 : ℝ) * x ^ 2 +
      (661608361542837 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2) =
      ((-45066456777 / 125000000 : ℝ) + (-235076207 / 312500 : ℝ) * x +
      (-617778 / 3125 : ℝ) * x ^ 2 + (-3024 / 125 : ℝ) * x ^ 3) +
      √2 * (((16315622609 / 62500000 : ℝ) + (680853021 / 1250000 : ℝ) * x +
        (468552 / 3125 : ℝ) * x ^ 2 + (2268 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-58362207 / 156250 : ℝ) + (-300282207 / 625000 : ℝ) * x + (-18144 / 125
        : ℝ) * x ^ 2 +
      (-1512 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((54054638365840362333 / 6250000000000000000 : ℝ) +
      (2256674827878641977 / 125000000000000000 : ℝ) * x +
      (560682413444853 / 39062500000000 : ℝ) * x ^ 2 +
      (4585908986379 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x +
          2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-55726232178721 / 15625000 : ℝ) + (-133069713858 / 78125 : ℝ) * x +
        (-782696232 / 3125 : ℝ) * x ^ 2 + (-1379232 / 125 : ℝ) * x ^ 3) +
        √2 * (((19718690586183 / 7812500 : ℝ) + (377771070421 / 312500 : ℝ) * x +
          (561118122 / 3125 : ℝ) * x ^ 2 + (1024846 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-52071717 / 250 : ℝ) + (-59300694 / 625 : ℝ) * x + (-3580359 / 250 : ℝ) * x ^ 2 +
        (-440928 / 625 : ℝ) * x ^ 3) +
        √2 * (((29457003 / 200 : ℝ) + (67188137 / 1000 : ℝ) * x + (6390783 / 625 : ℝ) * x ^ 2 +
          (327634 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-67447479105239 / 125000000 : ℝ) + (-163467337809 / 625000 : ℝ) * x +
        (-517363001 / 12500 : ℝ) * x ^ 2 + (-263808 / 125 : ℝ) * x ^ 3) +
        √2 * (((23846283857397 / 62500000 : ℝ) + (463441728863 / 2500000 : ℝ) * x +
          (185219343 / 6250 : ℝ) * x ^ 2 + (196024 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((2332356979714393073371 / 781250000000000000 : ℝ) +
        (197011582841054565777 / 31250000000000000 : ℝ) * x +
        (542231311199213457 / 156250000000000 : ℝ) * x ^ 2 +
        (3505955627032251 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((111954937377711 / 20000000000000 : ℝ) + (13726417577360469 / 100000000000000 : ℝ) *
          x +
        (8703449276363571 / 62500000000000 : ℝ) * x ^ 2 +
        (1120822314676629 / 31250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((14125788452899827664117828007 / 15625000000000000 : ℝ) +
      (16079278175661334117662519 / 19531250000000 : ℝ) * x +
      (38097280733721335269523 / 125000000000 : ℝ) * x ^ 2 +
      (572146423318810242651 / 9765625000 : ℝ) * x ^ 3 +
      (4797177999830522171 / 781250000 : ℝ) * x ^ 4 + (644622348647052 / 1953125 : ℝ) * x ^ 5 +
      (547463405944 / 78125 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((2497110155003289644844147117 / 3906250000000000 : ℝ) +
        (90958083898505408193635359 / 156250000000000 : ℝ) * x +
        (6734690993367376280973 / 31250000000 : ℝ) * x ^ 2 +
        (3236503417214758313821 / 78125000000 : ℝ) * x ^ 3 +
        (847976414881412001 / 195312500 : ℝ) * x ^ 4 + (455691552060049 / 1953125 : ℝ) * x ^ 5 +
        (386639600256 / 78125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((883488565575608228040884391 / 3906250000000000 : ℝ) +
      (16107262271201583208510389 / 78125000000000 : ℝ) * x +
      (478110534634299758951679 / 6250000000000 : ℝ) * x ^ 2 +
      (577024551509529446451 / 39062500000 : ℝ) * x ^ 3 +
      (152435371990902127 / 97656250 : ℝ) * x ^ 4 + (166043402182638 / 1953125 : ℝ) * x ^ 5 +
      (143647351484 / 78125 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((3263124034338772535376231167077 / 195312500000000000000000000 : ℝ) +
          (3477396321063104152505293990279 / 7812500000000000000000000 : ℝ) * x +
          (1442108587782749600392870213 / 1562500000000000000000 : ℝ) * x ^ 2 +
          (3217961807758435424080017301 / 3906250000000000000000 : ℝ) * x ^ 3 +
          (3737672698401578565293881 / 9765625000000000000 : ℝ) * x ^ 4 +
          (8858773086943801632169 / 97656250000000000 : ℝ) * x ^ 5 +
          (262671683118390637 / 30517578125000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x + 2) X
          Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-16828356654 / 15625 : ℝ) * X ^ 2 + (-9514407861 / 31250 : ℝ) * X * Y +
      (-7044759 / 125 : ℝ) * Y ^ 2 + (-45012756654 / 78125 : ℝ) * x * X ^ 2 +
      (-26052177861 / 156250 : ℝ) * x * X * Y + (-17848719 / 625 : ℝ) * x * Y ^ 2 +
      (-12467088 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-19825416 / 625 : ℝ) * x ^ 2 * X * Y +
      (-3263112 / 625 : ℝ) * x ^ 2 * Y ^ 2 + (-689616 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-263808 / 125 : ℝ) * x ^ 3 * X * Y + (-220464 / 625 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-212635107203 / 3125000 : ℝ) + (-16410186 / 625 : ℝ) * x + (-3412188 / 125 :
      ℝ) * t +
        (-1489176 / 625 : ℝ) * x ^ 2 + (-3412188 / 625 : ℝ) * x * t +
        (-1706094 / 625 : ℝ) * t ^ 2) +
        √2 * (((934908703 / 12500 : ℝ) + (2500708703 / 62500 : ℝ) * x +
          (2658658703 / 62500 : ℝ) * t + (173154 / 25 : ℝ) * x ^ 2 + (401064 / 25 : ℝ) * x * t +
          (8274 : ℝ) * t ^ 2 + (9578 / 25 : ℝ) * x ^ 3 + (37158 / 25 : ℝ) * x ^ 2 * t +
          (8274 / 5 : ℝ) * x * t ^ 2 + (2758 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-45999 / 10 : ℝ) + (-224778 / 125 : ℝ) * x + (-44799 / 25 : ℝ) * t +
        (-45321 / 250 : ℝ) * x ^ 2 + (-44799 / 125 : ℝ) * x * t + (-44799 / 250 : ℝ) * t ^ 2) +
        √2 * (((782751 / 200 : ℝ) + (1983191 / 1000 : ℝ) * x + (1972751 / 1000 : ℝ) * t +
          (45321 / 125 : ℝ) * x ^ 2 + (89511 / 125 : ℝ) * x * t + (357 : ℝ) * t ^ 2 +
          (3062 / 125 : ℝ) * x ^ 3 + (9012 / 125 : ℝ) * x ^ 2 * t + (357 / 5 : ℝ) * x * t ^ 2 +
          (119 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-283108159077 / 25000000 : ℝ) + (-112872959 / 25000 : ℝ) * x +
        (-11284067 / 2500 : ℝ) * t + (-1129483 / 2500 : ℝ) * x ^ 2 +
        (-11284067 / 12500 : ℝ) * x * t + (-11284067 / 25000 : ℝ) * t ^ 2) +
        √2 * (((1057156429 / 100000 : ℝ) + (2894686429 / 500000 : ℝ) * x +
          (2897056429 / 500000 : ℝ) * t + (275353 / 250 : ℝ) * x ^ 2 +
          (551733 / 250 : ℝ) * x * t + (55197 / 50 : ℝ) * t ^ 2 + (1832 / 25 : ℝ) * x ^ 3 +
          (27559 / 125 : ℝ) * x ^ 2 * t + (55197 / 250 : ℝ) * x * t ^ 2 +
          (18399 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((47162013854834630611 / 1250000000000000 : ℝ) +
        (189551756331929230611 / 6250000000000000 : ℝ) * x +
        (205381719549563380611 / 6250000000000000 : ℝ) * t +
        (9265484758930749 / 1250000000000 : ℝ) * x ^ 2 +
        (5383782852229521 / 312500000000 : ℝ) * x * t +
        (448572630752469 / 50000000000 : ℝ) * t ^ 2 +
        (677266875018993 / 1250000000000 : ℝ) * x ^ 3 +
        (2627467377527223 / 1250000000000 : ℝ) * x ^ 2 * t +
        (585060150752469 / 250000000000 : ℝ) * x * t ^ 2 +
        (195020050250823 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18699708015867987 / 20000000000000 : ℝ) +
        (100643160897012267 / 100000000000000 : ℝ) * x +
        (99793121937897987 / 100000000000000 : ℝ) * t +
        (4143307286017077 / 12500000000000 : ℝ) * x ^ 2 +
        (8178867018130107 / 12500000000000 : ℝ) * x * t +
        (32567824176609 / 100000000000 : ℝ) * t ^ 2 +
        (216516096398847 / 6250000000000 : ℝ) * x ^ 3 +
        (318622315601961 / 3125000000000 : ℝ) * x ^ 2 * t +
        (50487424176609 / 500000000000 : ℝ) * x * t ^ 2 +
        (16829141392203 / 500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((341672712857620497383071 / 625000000000000 : ℝ) +
      (39524308982722074333 / 78125000000 : ℝ) * x +
      (33020200280500105077 / 62500000000 : ℝ) * t +
      (967172039845912043 / 5000000000 : ℝ) * x ^ 2 +
      (130066328138629275077 / 312500000000 : ℝ) * x * t +
      (134529888905309205077 / 625000000000 : ℝ) * t ^ 2 +
      (123464767006411 / 3125000 : ℝ) * x ^ 3 + (20591459529156717 / 156250000 : ℝ) * x ^ 2 * t +
      (43794867406774737 / 312500000 : ℝ) * x * t ^ 2 +
      (1497078685248091 / 31250000 : ℝ) * t ^ 3 + (143964717438163 / 31250000 : ℝ) * x ^ 4 +
      (83257203599219 / 3906250 : ℝ) * x ^ 3 * t +
      (5472561459282471 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
      (3839873972848091 / 156250000 : ℝ) * x * t ^ 3 +
      (3906987680248091 / 625000000 : ℝ) * t ^ 4 + (183934156 / 625 : ℝ) * x ^ 5 +
      (28014303706 / 15625 : ℝ) * x ^ 4 * t + (2542019301 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (68717872122 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (35813066388 / 15625 : ℝ) * x * t ^ 4 +
      (1445945397 / 3125 : ℝ) * t ^ 5 + (25093432 / 3125 : ℝ) * x ^ 6 +
      (198237112 / 3125 : ℝ) * x ^ 5 * t + (2940058858 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
      (4372393274 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (7006014627 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1445945397 / 15625 : ℝ) * x * t ^ 5 + (481981799 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((463639729418875649967 / 1250000000000 : ℝ) +
        (2060403949572173424967 / 6250000000000 : ℝ) * x +
        (2150660038471346199967 / 6250000000000 : ℝ) * t +
        (145824482871329137 / 1250000000 : ℝ) * x ^ 2 +
        (62791176575137911 / 250000000 : ℝ) * x * t +
        (162080966996548233 / 1250000000 : ℝ) * t ^ 2 +
        (64205772376848613 / 3125000000 : ℝ) * x ^ 3 +
        (26846802560563503 / 390625000 : ℝ) * x ^ 2 * t +
        (456485997921388233 / 6250000000 : ℝ) * x * t ^ 2 +
        (155459903087849411 / 6250000000 : ℝ) * t ^ 3 + (22433357473 / 12500 : ℝ) * x ^ 4 +
        (13065739586793 / 1562500 : ℝ) * x ^ 3 * t +
        (21503244157737 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (7525020962157 / 781250 : ℝ) * x * t ^ 3 + (304298742267 / 125000 : ℝ) * t ^ 4 +
        (4812881497 / 78125 : ℝ) * x ^ 5 + (11898499769 / 31250 : ℝ) * x ^ 4 * t +
        (1356598522299 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
        (1466528648323 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (304298742267 / 625000 : ℝ) * x * t ^ 4 +
        (304298742267 / 3125000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1809623173351779959 / 10000000000 : ℝ) + (4562933158830049959 /
          25000000000 : ℝ) * x +
      (4788177845274679959 / 25000000000 : ℝ) * t +
      (19192681472805659959 / 250000000000 : ℝ) * x ^ 2 +
      (20736156613077019959 / 125000000000 : ℝ) * x * t +
      (21522214522966279959 / 250000000000 : ℝ) * t ^ 2 +
      (1079496949301907 / 62500000 : ℝ) * x ^ 3 + (902886970081651 / 15625000 : ℝ) * x ^ 2 * t +
      (3849634295759277 / 62500000 : ℝ) * x * t ^ 2 + (65934181644229 / 3125000 : ℝ) * t ^ 3 +
      (8552824223463 / 3906250 : ℝ) * x ^ 4 + (316966879884637 / 31250000 : ℝ) * x ^ 3 * t +
      (1042771346871553 / 62500000 : ℝ) * x ^ 2 * t ^ 2 +
      (183073946024229 / 15625000 : ℝ) * x * t ^ 3 + (186429631394229 / 62500000 : ℝ) * t ^ 4 +
      (91967078 / 625 : ℝ) * x ^ 5 + (14007151853 / 15625 : ℝ) * x ^ 4 * t +
      (2542019301 / 1250 : ℝ) * x ^ 3 * t ^ 2 + (34358936061 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (17906533194 / 15625 : ℝ) * x * t ^ 4 + (1445945397 / 6250 : ℝ) * t ^ 5 +
      (12546716 / 3125 : ℝ) * x ^ 6 + (99118556 / 3125 : ℝ) * x ^ 5 * t +
      (1470029429 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (2186196637 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (7006014627 / 62500 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 31250 : ℝ) * x * t ^ 5 +
      (481981799 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1382991615643678730603650027927 / 62500000000000000000000 : ℝ) +
          (12404675457574034519912664802927 / 312500000000000000000000 : ℝ) * x +
          (13026371678757007434519654577927 / 312500000000000000000000 : ℝ) * t +
          (1778302427889717037386946697 / 62500000000000000000 : ℝ) * x ^ 2 +
          (762646450027301360324930591 / 12500000000000000000 : ℝ) * x * t +
          (1992133804021736219978786273 / 62500000000000000000 : ℝ) * t ^ 2 +
          (1633204646399426158565401053 / 156250000000000000000 : ℝ) * x ^ 3 +
          (675576826760238761107909143 / 19531250000000000000 : ℝ) * x ^ 2 * t +
          (11516432941924950590702826273 / 312500000000000000000 : ℝ) * x * t ^ 2 +
          (3978111684825056118835262091 / 312500000000000000000 : ℝ) * t ^ 3 +
          (1293016429361493766713 / 625000000000000 : ℝ) * x ^ 4 +
          (741256765675984113517633 / 78125000000000000 : ℝ) * x ^ 3 * t +
          (1215771753489227229543297 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (427869158118211443057317 / 39062500000000000 : ℝ) * x * t ^ 3 +
          (17552706386022532644227 / 6250000000000000 : ℝ) * t ^ 4 +
          (809266360640742135857 / 3906250000000000 : ℝ) * x ^ 5 +
          (1960079383335245145489 / 1562500000000000 : ℝ) * x ^ 4 * t +
          (221826411178004367124419 / 78125000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (239890125406140197855563 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (50108962359541622644227 / 31250000000000000 : ℝ) * x * t ^ 4 +
          (50780099433541622644227 / 156250000000000000 : ℝ) * t ^ 5 +
          (25093432 / 3125 : ℝ) * x ^ 6 + (198237112 / 3125 : ℝ) * x ^ 5 * t +
          (2940058858 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (4372393274 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (7006014627 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 15625 : ℝ) * x * t ^ 5 +
          (481981799 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 ((3 + x) * x) (3 + x + 2 + t) X Y = X ^ 2 *
      M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x
          + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4402090453827 / 1562500 : ℝ) + (-21839146518 / 15625 : ℝ) * x +
        (-130697568 / 625 : ℝ) * x ^ 2 + (-229872 / 25 : ℝ) * x ^ 3) +
        √2 * (((1556599274909 / 781250 : ℝ) + (30988059927 / 31250 : ℝ) * x +
          (93931512 / 625 : ℝ) * x ^ 2 + (172404 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-21823476 / 125 : ℝ) + (-9918507 / 125 : ℝ) * x + (-1495593 / 125 : ℝ) * x ^ 2 +
        (-73488 / 125 : ℝ) * x ^ 3) +
        √2 * (((15432039 / 125 : ℝ) + (28102359 / 500 : ℝ) * x + (213936 / 25 : ℝ) * x ^ 2 +
          (55116 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-5626907384693 / 12500000 : ℝ) + (-3411914443 / 15625 : ℝ) * x +
        (-43207707 / 1250 : ℝ) * x ^ 2 + (-43968 / 25 : ℝ) * x ^ 3) +
        √2 * (((1989268683131 / 6250000 : ℝ) + (38705722941 / 250000 : ℝ) * x +
          (15503744 / 625 : ℝ) * x ^ 2 + (32976 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((31857883811584757433 / 78125000000000000 : ℝ) +
        (14544158429771214699 / 3125000000000000 : ℝ) * x +
        (26770627554005043 / 7812500000000 : ℝ) * x ^ 2 +
        (348601875170937 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((72284882277243 / 12500000000000 : ℝ) + (6870923239063083 / 50000000000000 : ℝ) * x +
        (21453704244927 / 156250000000 : ℝ) * x ^ 2 +
        (111444867589623 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((90404328726595264202390463 / 156250000000000 : ℝ) +
      (211985372286362895747733 / 390625000000 : ℝ) * x +
      (1284221966236062026911 / 6250000000 : ℝ) * x ^ 2 +
      (1962027219676903413 / 48828125 : ℝ) * x ^ 3 + (33318373043678939 / 7812500 : ℝ) * x ^ 4 +
      (18050879146608 / 78125 : ℝ) * x ^ 5 + (15357180384 / 3125 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((15981378436786434787486217 / 39062500000000 : ℝ) +
        (599585043035260530098831 / 1562500000000 : ℝ) * x +
        (113510036322296792749 / 781250000 : ℝ) * x ^ 2 +
        (22197512884775088589 / 781250000 : ℝ) * x ^ 3 +
        (5889466923547776 / 1953125 : ℝ) * x ^ 4 + (12758985632964 / 78125 : ℝ) * x ^ 5 +
        (10840362624 / 3125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((5651410393421220896436839 / 39062500000000 : ℝ) +
      (106133930646348644853729 / 781250000000 : ℝ) * x +
      (3223585950744009160471 / 62500000000 : ℝ) * x ^ 2 +
      (495210709161848622 / 48828125 : ℝ) * x ^ 3 + (2123354969007451 / 1953125 : ℝ) * x ^ 4 +
      (4675042361952 / 78125 : ℝ) * x ^ 5 + (4065135984 / 3125 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2540907823526358728064014177 / 1953125000000000000000000 : ℝ) +
          (9474239509038422849900821111 / 78125000000000000000000 : ℝ) * x +
          (15647313460613333157840869 / 39062500000000000000 : ℝ) * x ^ 2 +
          (20587103836305473511115909 / 39062500000000000000 : ℝ) * x ^ 3 +
          (245805644552869106927 / 762939453125000 : ℝ) * x ^ 4 +
          (86857778234280021321 / 976562500000000 : ℝ) * x ^ 5 +
          (10387710946076373 / 1220703125000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2)
          X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-2615186109 / 3125 : ℝ) * X ^ 2 + (-3168625287 / 12500 : ℝ) * X * Y +
      (-2360781 / 50 : ℝ) * Y ^ 2 + (-7312586109 / 15625 : ℝ) * x * X ^ 2 +
      (-8681215287 / 62500 : ℝ) * x * X * Y + (-5962101 / 250 : ℝ) * x * Y ^ 2 +
      (-2077848 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-3304236 / 125 : ℝ) * x ^ 2 * X * Y +
      (-543852 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-114936 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-43968 / 25 : ℝ) * x ^ 3 * X * Y + (-36744 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-206127567203 / 3125000 : ℝ) + (-16410186 / 625 : ℝ) * x + (-3412188 / 125 :
      ℝ) * t +
        (-1489176 / 625 : ℝ) * x ^ 2 + (-3412188 / 625 : ℝ) * x * t +
        (-1706094 / 625 : ℝ) * t ^ 2) +
        √2 * (((871728703 / 12500 : ℝ) + (2437528703 / 62500 : ℝ) * x +
          (2595478703 / 62500 : ℝ) * t + (173154 / 25 : ℝ) * x ^ 2 + (401064 / 25 : ℝ) * x * t +
          (8274 : ℝ) * t ^ 2 + (9578 / 25 : ℝ) * x ^ 3 + (37158 / 25 : ℝ) * x ^ 2 * t +
          (8274 / 5 : ℝ) * x * t ^ 2 + (2758 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-1153107 / 250 : ℝ) + (-224778 / 125 : ℝ) * x + (-44799 / 25 : ℝ) * t +
        (-45321 / 250 : ℝ) * x ^ 2 + (-44799 / 125 : ℝ) * x * t + (-44799 / 250 : ℝ) * t ^ 2) +
        √2 * (((786927 / 200 : ℝ) + (1987367 / 1000 : ℝ) * x + (1976927 / 1000 : ℝ) * t +
          (45321 / 125 : ℝ) * x ^ 2 + (89511 / 125 : ℝ) * x * t + (357 : ℝ) * t ^ 2 +
          (3062 / 125 : ℝ) * x ^ 3 + (9012 / 125 : ℝ) * x ^ 2 * t + (357 / 5 : ℝ) * x * t ^ 2 +
          (119 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-283172737077 / 25000000 : ℝ) + (-112872959 / 25000 : ℝ) * x +
        (-11284067 / 2500 : ℝ) * t + (-1129483 / 2500 : ℝ) * x ^ 2 +
        (-11284067 / 12500 : ℝ) * x * t + (-11284067 / 25000 : ℝ) * t ^ 2) +
        √2 * (((1056208429 / 100000 : ℝ) + (2893738429 / 500000 : ℝ) * x +
          (2896108429 / 500000 : ℝ) * t + (275353 / 250 : ℝ) * x ^ 2 +
          (551733 / 250 : ℝ) * x * t + (55197 / 50 : ℝ) * t ^ 2 + (1832 / 25 : ℝ) * x ^ 3 +
          (27559 / 125 : ℝ) * x ^ 2 * t + (55197 / 250 : ℝ) * x * t ^ 2 +
          (18399 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((40830028567780970611 / 1250000000000000 : ℝ) +
        (180616755044875570611 / 6250000000000000 : ℝ) * x +
        (196446718262509720611 / 6250000000000000 : ℝ) * t +
        (9265484758930749 / 1250000000000 : ℝ) * x ^ 2 +
        (5383782852229521 / 312500000000 : ℝ) * x * t +
        (448572630752469 / 50000000000 : ℝ) * t ^ 2 +
        (677266875018993 / 1250000000000 : ℝ) * x ^ 3 +
        (2627467377527223 / 1250000000000 : ℝ) * x ^ 2 * t +
        (585060150752469 / 250000000000 : ℝ) * x * t ^ 2 +
        (195020050250823 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((19039723599513699 / 20000000000000 : ℝ) +
        (101233736480657979 / 100000000000000 : ℝ) * x +
        (100383697521543699 / 100000000000000 : ℝ) * t +
        (4143307286017077 / 12500000000000 : ℝ) * x ^ 2 +
        (8178867018130107 / 12500000000000 : ℝ) * x * t +
        (32567824176609 / 100000000000 : ℝ) * t ^ 2 +
        (216516096398847 / 6250000000000 : ℝ) * x ^ 3 +
        (318622315601961 / 3125000000000 : ℝ) * x ^ 2 * t +
        (50487424176609 / 500000000000 : ℝ) * x * t ^ 2 +
        (16829141392203 / 500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((313509309330629501171071 / 625000000000000 : ℝ) +
      (37267384285414348833 / 78125000000 : ℝ) * x +
      (31229494686708133077 / 62500000000 : ℝ) * t +
      (930551928049864043 / 5000000000 : ℝ) * x ^ 2 +
      (125564667813237303077 / 312500000000 : ℝ) * x * t +
      (130054635015517233077 / 625000000000 : ℝ) * t ^ 2 +
      (120665790822811 / 3125000 : ℝ) * x ^ 3 + (20181735568596717 / 156250000 : ℝ) * x ^ 2 * t +
      (42986862274414737 / 312500000 : ℝ) * x * t ^ 2 +
      (1470233202288091 / 31250000 : ℝ) * t ^ 3 + (142534421838163 / 31250000 : ℝ) * x ^ 4 +
      (82564061162219 / 3906250 : ℝ) * x ^ 3 * t +
      (5431853127582471 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
      (3813028489888091 / 156250000 : ℝ) * x * t ^ 3 +
      (3880142197288091 / 625000000 : ℝ) * t ^ 4 + (183934156 / 625 : ℝ) * x ^ 5 +
      (28014303706 / 15625 : ℝ) * x ^ 4 * t + (2542019301 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (68717872122 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (35813066388 / 15625 : ℝ) * x * t ^ 4 +
      (1445945397 / 3125 : ℝ) * t ^ 5 + (25093432 / 3125 : ℝ) * x ^ 6 +
      (198237112 / 3125 : ℝ) * x ^ 5 * t + (2940058858 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
      (4372393274 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (7006014627 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1445945397 / 15625 : ℝ) * x * t ^ 5 + (481981799 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((427403852201070539967 / 1250000000000 : ℝ) +
        (1957542788449288314967 / 6250000000000 : ℝ) * x +
        (2048466085639141089967 / 6250000000000 : ℝ) * t +
        (141795829450125937 / 1250000000 : ℝ) * x ^ 2 +
        (61202845094066871 / 250000000 : ℝ) * x * t +
        (158123482459684233 / 1250000000 : ℝ) * t ^ 2 +
        (63523951344348613 / 3125000000 : ℝ) * x ^ 3 +
        (26596679742465003 / 390625000 : ℝ) * x ^ 2 * t +
        (452528513384524233 / 6250000000 : ℝ) * x * t ^ 2 +
        (154140741575561411 / 6250000000 : ℝ) * t ^ 3 + (22433357473 / 12500 : ℝ) * x ^ 4 +
        (13065739586793 / 1562500 : ℝ) * x ^ 3 * t +
        (21503244157737 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (7525020962157 / 781250 : ℝ) * x * t ^ 3 + (304298742267 / 125000 : ℝ) * t ^ 4 +
        (4812881497 / 78125 : ℝ) * x ^ 5 + (11898499769 / 31250 : ℝ) * x ^ 4 * t +
        (1356598522299 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
        (1466528648323 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (304298742267 / 625000 : ℝ) * x * t ^ 4 +
        (304298742267 / 3125000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1628371166772075959 / 10000000000 : ℝ) + (4244813093890345959 /
          25000000000 : ℝ) * x +
      (4472698423894975959 / 25000000000 : ℝ) * t +
      (18320927672785955959 / 250000000000 : ℝ) * x ^ 2 +
      (19878486245377315959 / 125000000000 : ℝ) * x * t +
      (20669825442386575959 / 250000000000 : ℝ) * t ^ 2 +
      (1051507187465907 / 62500000 : ℝ) * x ^ 3 + (882400772053651 / 15625000 : ℝ) * x ^ 2 * t +
      (3768833782523277 / 62500000 : ℝ) * x * t ^ 2 + (64591907496229 / 3125000 : ℝ) * t ^ 3 +
      (8463430748463 / 3906250 : ℝ) * x ^ 4 + (314194310136637 / 31250000 : ℝ) * x ^ 3 * t +
      (1034629680531553 / 62500000 : ℝ) * x ^ 2 * t ^ 2 +
      (181731671876229 / 15625000 : ℝ) * x * t ^ 3 + (185087357246229 / 62500000 : ℝ) * t ^ 4 +
      (91967078 / 625 : ℝ) * x ^ 5 + (14007151853 / 15625 : ℝ) * x ^ 4 * t +
      (2542019301 / 1250 : ℝ) * x ^ 3 * t ^ 2 + (34358936061 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (17906533194 / 15625 : ℝ) * x * t ^ 4 + (1445945397 / 6250 : ℝ) * t ^ 5 +
      (12546716 / 3125 : ℝ) * x ^ 6 + (99118556 / 3125 : ℝ) * x ^ 5 * t +
      (1470029429 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (2186196637 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (7006014627 / 62500 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 31250 : ℝ) * x * t ^ 5 +
      (481981799 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1128914713252401498287038117927 / 62500000000000000000000 : ℝ) +
          (10650359123450058137740572892927 / 312500000000000000000000 : ℝ) * x +
          (11299047414223471384716642667927 / 312500000000000000000000 : ℝ) * t +
          (1605419845758824642279727497 / 62500000000000000000 : ℝ) * x ^ 2 +
          (694892033115911331137504351 / 12500000000000000000 : ℝ) * x * t +
          (1824444830289649113657602273 / 62500000000000000000 : ℝ) * t ^ 2 +
          (1541467864783297896432901053 / 156250000000000000000 : ℝ) * x ^ 3 +
          (642047685771018982244630643 / 19531250000000000000 : ℝ) * x ^ 2 * t +
          (10988264224812060684381642273 / 312500000000000000000 : ℝ) * x * t ^ 2 +
          (3802935660307426150061534091 / 312500000000000000000 : ℝ) * t ^ 3 +
          (1264410517361493766713 / 625000000000000 : ℝ) * x ^ 4 +
          (727393916935984113517633 / 78125000000000000 : ℝ) * x ^ 3 * t +
          (1195417587639227229543297 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (421157787378211443057317 / 39062500000000000 : ℝ) * x * t ^ 3 +
          (17284251556422532644227 / 6250000000000000 : ℝ) * t ^ 4 +
          (809266360640742135857 / 3906250000000000 : ℝ) * x ^ 5 +
          (1960079383335245145489 / 1562500000000000 : ℝ) * x ^ 4 * t +
          (221826411178004367124419 / 78125000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (239890125406140197855563 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (50108962359541622644227 / 31250000000000000 : ℝ) * x * t ^ 4 +
          (50780099433541622644227 / 156250000000000000 : ℝ) * t ^ 5 +
          (25093432 / 3125 : ℝ) * x ^ 6 + (198237112 / 3125 : ℝ) * x ^ 5 * t +
          (2940058858 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (4372393274 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (7006014627 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 15625 : ℝ) * x * t ^ 5 +
          (481981799 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y = X ^
      2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3
          + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4402090453827 / 1562500 : ℝ) + (-19771581018 / 15625 : ℝ) * x +
        (-101521044 / 625 : ℝ) * x ^ 2 + (-128784 / 25 : ℝ) * x ^ 3) +
        √2 * (((1556599274909 / 781250 : ℝ) + (28020705927 / 31250 : ℝ) * x +
          (72585096 / 625 : ℝ) * x ^ 2 + (96588 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-21823476 / 125 : ℝ) + (-9994197 / 125 : ℝ) * x + (-1521171 / 125 : ℝ) * x ^ 2 +
        (-75576 / 125 : ℝ) * x ^ 3) +
        √2 * (((15432039 / 125 : ℝ) + (28318119 / 500 : ℝ) * x + (1088298 / 125 : ℝ) * x ^ 2 +
          (56682 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-5626907384693 / 12500000 : ℝ) + (-13638229447 / 62500 : ℝ) * x +
        (-431225937 / 12500 : ℝ) * x ^ 2 + (-218892 / 125 : ℝ) * x ^ 3) +
        √2 * (((1989268683131 / 6250000 : ℝ) + (38677420741 / 250000 : ℝ) * x +
          (154718179 / 6250 : ℝ) * x ^ 2 + (164169 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((31857883811584757433 / 78125000000000000 : ℝ) +
        (8410031314484316699 / 3125000000000000 : ℝ) * x +
        (14122289864105469 / 7812500000000 : ℝ) * x ^ 2 +
        (195301489054839 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((72284882277243 / 12500000000000 : ℝ) + (7107995060758203 / 50000000000000 : ℝ) * x +
        (895739575007313 / 6250000000000 : ℝ) * x ^ 2 +
        (229222657112817 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((90404328726595264202390463 / 156250000000000 : ℝ) +
      (97625029852783327252579 / 195312500000 : ℝ) * x +
      (26670474552399978538369 / 156250000000 : ℝ) * x ^ 2 +
      (5643444622507682587 / 195312500 : ℝ) * x ^ 3 +
      (380312952809596723 / 156250000 : ℝ) * x ^ 4 + (32276587428036 / 390625 : ℝ) * x ^ 5 +
      (1596279294 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((15981378436786434787486217 / 39062500000000 : ℝ) +
        (552250442059374659408031 / 1562500000000 : ℝ) * x +
        (4714714286365581760871 / 39062500000 : ℝ) * x ^ 2 +
        (31924062929264386393 / 1562500000 : ℝ) * x ^ 3 +
        (67229969098247457 / 39062500 : ℝ) * x ^ 4 + (45644554731351 / 781250 : ℝ) * x ^ 5 +
        (1126785384 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((5651410393421220896436839 / 39062500000000 : ℝ) +
      (97703470514619886721929 / 781250000000 : ℝ) * x +
      (13367227408836743521811 / 312500000000 : ℝ) * x ^ 2 +
      (5678893229364427787 / 781250000 : ℝ) * x ^ 3 +
      (48230951106719053 / 78125000 : ℝ) * x ^ 4 + (8310979232109 / 390625 : ℝ) * x ^ 5 +
      (422544519 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2540907823526358728064014177 / 1953125000000000000000000 : ℝ) +
          (8691577429873205064875426311 / 78125000000000000000000 : ℝ) * x +
          (287578752289476485989918351 / 1953125000000000000000 : ℝ) * x ^ 2 +
          (5710961158743114533565233 / 78125000000000000000 : ℝ) * x ^ 3 +
          (35205263466418562706617 / 1953125000000000000 : ℝ) * x ^ 4 +
          (101325309960920991231 / 39062500000000000 : ℝ) * x ^ 5 +
          (17275762847773413 / 97656250000000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x +
          2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-2615186109 / 3125 : ℝ) * X ^ 2 + (-3168625287 / 12500 : ℝ) * X * Y +
      (-2360781 / 50 : ℝ) * Y ^ 2 + (-6522836109 / 15625 : ℝ) * x * X ^ 2 +
      (-8669365287 / 62500 : ℝ) * x * X * Y + (-6014301 / 250 : ℝ) * x * Y ^ 2 +
      (-1572408 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-3294756 / 125 : ℝ) * x ^ 2 * X * Y +
      (-554292 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-64392 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-218892 / 125 : ℝ) * x ^ 3 * X * Y + (-37788 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-206127567203 / 3125000 : ℝ) + (-15325596 / 625 : ℝ) * x + (-3412188 / 125 :
      ℝ) * t +
        (-1272258 / 625 : ℝ) * x ^ 2 + (-3412188 / 625 : ℝ) * x * t +
        (-1706094 / 625 : ℝ) * t ^ 2) +
        √2 * (((871728703 / 12500 : ℝ) + (2174278703 / 62500 : ℝ) * x +
          (2595478703 / 62500 : ℝ) * t + (131034 / 25 : ℝ) * x ^ 2 + (380004 / 25 : ℝ) * x * t +
          (8274 : ℝ) * t ^ 2 + (5366 / 25 : ℝ) * x ^ 3 + (32946 / 25 : ℝ) * x ^ 2 * t +
          (8274 / 5 : ℝ) * x * t ^ 2 + (2758 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-1153107 / 250 : ℝ) + (-226083 / 125 : ℝ) * x + (-44799 / 25 : ℝ) * t +
        (-45843 / 250 : ℝ) * x ^ 2 + (-44799 / 125 : ℝ) * x * t + (-44799 / 250 : ℝ) * t ^ 2) +
        √2 * (((786927 / 200 : ℝ) + (2004767 / 1000 : ℝ) * x + (1976927 / 1000 : ℝ) * t +
          (46191 / 125 : ℝ) * x ^ 2 + (89946 / 125 : ℝ) * x * t + (357 : ℝ) * t ^ 2 +
          (3149 / 125 : ℝ) * x ^ 3 + (9099 / 125 : ℝ) * x ^ 2 * t + (357 / 5 : ℝ) * x * t ^ 2 +
          (119 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-283172737077 / 25000000 : ℝ) + (-56463387 / 12500 : ℝ) * x +
        (-11284067 / 2500 : ℝ) * t + (-11305593 / 25000 : ℝ) * x ^ 2 +
        (-11284067 / 12500 : ℝ) * x * t + (-11284067 / 25000 : ℝ) * t ^ 2) +
        √2 * (((1056208429 / 100000 : ℝ) + (2889788429 / 500000 : ℝ) * x +
          (2896108429 / 500000 : ℝ) * t + (274563 / 250 : ℝ) * x ^ 2 +
          (275669 / 125 : ℝ) * x * t + (55197 / 50 : ℝ) * t ^ 2 + (18241 / 250 : ℝ) * x ^ 3 +
          (55039 / 250 : ℝ) * x ^ 2 * t + (55197 / 250 : ℝ) * x * t ^ 2 +
          (18399 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((40830028567780970611 / 1250000000000000 : ℝ) +
        (154233483015485320611 / 6250000000000000 : ℝ) * x +
        (196446718262509720611 / 6250000000000000 : ℝ) * t +
        (6720986996579529 / 1250000000000 : ℝ) * x ^ 2 +
        (10022982263871237 / 625000000000 : ℝ) * x * t +
        (448572630752469 / 50000000000 : ℝ) * t ^ 2 +
        (379433498783871 / 1250000000000 : ℝ) * x ^ 3 +
        (2329634001292101 / 1250000000000 : ℝ) * x ^ 2 * t +
        (585060150752469 / 250000000000 : ℝ) * x * t ^ 2 +
        (195020050250823 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((19039723599513699 / 20000000000000 : ℝ) +
        (102650468079181779 / 100000000000000 : ℝ) * x +
        (100383697521543699 / 100000000000000 : ℝ) * t +
        (4240243865943267 / 12500000000000 : ℝ) * x ^ 2 +
        (4120192654046601 / 6250000000000 : ℝ) * x * t +
        (32567824176609 / 100000000000 : ℝ) * t ^ 2 +
        (445335850790313 / 12500000000000 : ℝ) * x ^ 3 +
        (1286792920400463 / 12500000000000 : ℝ) * x ^ 2 * t +
        (50487424176609 / 500000000000 : ℝ) * x * t ^ 2 +
        (16829141392203 / 500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((313509309330629501171071 / 625000000000000 : ℝ) +
      (137272976655185278577 / 312500000000 : ℝ) * x +
      (31229494686708133077 / 62500000000 : ℝ) * t +
      (96407176408771763673 / 625000000000 : ℝ) * x ^ 2 +
      (118081389142770753077 / 312500000000 : ℝ) * x * t +
      (130054635015517233077 / 625000000000 : ℝ) * t ^ 2 +
      (4304561355500469 / 156250000 : ℝ) * x ^ 3 +
      (17546346461753407 / 156250000 : ℝ) * x ^ 2 * t +
      (20559986308684041 / 156250000 : ℝ) * x * t ^ 2 +
      (1470233202288091 / 31250000 : ℝ) * t ^ 3 + (1597934792266091 / 625000000 : ℝ) * x ^ 4 +
      (2580046004229429 / 156250000 : ℝ) * x ^ 3 * t +
      (9815156933205611 / 312500000 : ℝ) * x ^ 2 * t ^ 2 +
      (3701172310888091 / 156250000 : ℝ) * x * t ^ 3 +
      (3880142197288091 / 625000000 : ℝ) * t ^ 4 + (1596566037 / 15625 : ℝ) * x ^ 5 +
      (750602777 / 625 : ℝ) * x ^ 4 * t + (53388069842 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
      (64243624962 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (35253785493 / 15625 : ℝ) * x * t ^ 4 +
      (1445945397 / 3125 : ℝ) * t ^ 5 + (5216599 / 31250 : ℝ) * x ^ 6 +
      (521755481 / 15625 : ℝ) * x ^ 5 * t + (903167641 / 6250 : ℝ) * x ^ 4 * t ^ 2 +
      (3924968558 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (6782302269 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1445945397 / 15625 : ℝ) * x * t ^ 5 + (481981799 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((427403852201070539967 / 1250000000000 : ℝ) +
        (1806003959799533689967 / 6250000000000 : ℝ) * x +
        (2048466085639141089967 / 6250000000000 : ℝ) * t +
        (118475841355815567 / 1250000000 : ℝ) * x ^ 2 +
        (28895965972194417 / 125000000 : ℝ) * x * t +
        (158123482459684233 / 1250000000 : ℝ) * t ^ 2 +
        (92818076182397041 / 6250000000 : ℝ) * x ^ 3 +
        (375309403123919863 / 6250000000 : ℝ) * x ^ 2 * t +
        (436038994480924233 / 6250000000 : ℝ) * x * t ^ 2 +
        (154140741575561411 / 6250000000 : ℝ) * t ^ 3 + (3333749236887 / 3125000 : ℝ) * x ^ 4 +
        (5284109059267 / 781250 : ℝ) * x ^ 3 * t +
        (19854292267377 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (7387608304627 / 781250 : ℝ) * x * t ^ 3 + (304298742267 / 125000 : ℝ) * t ^ 4 +
        (77025064767 / 3125000 : ℝ) * x ^ 5 + (854499529739 / 3125000 : ℝ) * x ^ 4 * t +
        (1191703333263 / 1562500 : ℝ) * x ^ 3 * t ^ 2 +
        (1411563585311 / 1562500 : ℝ) * x ^ 2 * t ^ 3 + (304298742267 / 625000 : ℝ) * x * t ^ 4 +
        (304298742267 / 3125000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1628371166772075959 / 10000000000 : ℝ) + (3865004210549295959 /
          25000000000 : ℝ) * x +
      (4472698423894975959 / 25000000000 : ℝ) * t +
      (14883169417239655959 / 250000000000 : ℝ) * x ^ 2 +
      (18559587583695215959 / 125000000000 : ℝ) * x * t +
      (20669825442386575959 / 250000000000 : ℝ) * t ^ 2 +
      (91626758001699 / 7812500 : ℝ) * x ^ 3 + (379759585166023 / 7812500 : ℝ) * x ^ 2 * t +
      (897758167609793 / 15625000 : ℝ) * x * t ^ 2 + (64591907496229 / 3125000 : ℝ) * t ^ 3 +
      (74622736568587 / 62500000 : ℝ) * x ^ 4 + (15232514789676 / 1953125 : ℝ) * x ^ 3 * t +
      (232888079764933 / 15625000 : ℝ) * x ^ 2 * t ^ 2 +
      (176138862926229 / 15625000 : ℝ) * x * t ^ 3 + (185087357246229 / 62500000 : ℝ) * t ^ 4 +
      (1596566037 / 31250 : ℝ) * x ^ 5 + (750602777 / 1250 : ℝ) * x ^ 4 * t +
      (26694034921 / 15625 : ℝ) * x ^ 3 * t ^ 2 + (32121812481 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (35253785493 / 31250 : ℝ) * x * t ^ 4 + (1445945397 / 6250 : ℝ) * t ^ 5 +
      (5216599 / 62500 : ℝ) * x ^ 6 + (521755481 / 31250 : ℝ) * x ^ 5 * t +
      (903167641 / 12500 : ℝ) * x ^ 4 * t ^ 2 + (1962484279 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (6782302269 / 62500 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 31250 : ℝ) * x * t ^ 5 +
      (481981799 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1128914713252401498287038117927 / 62500000000000000000000 : ℝ) +
          (9569211972161036059447123267927 / 312500000000000000000000 : ℝ) * x +
          (11299047414223471384716642667927 / 312500000000000000000000 : ℝ) * t +
          (1263210557888393260433521527 / 62500000000000000000 : ℝ) * x ^ 2 +
          (318374434057998736964138377 / 6250000000000000000 : ℝ) * x * t +
          (1824444830289649113657602273 / 62500000000000000000 : ℝ) * t ^ 2 +
          (2045893602442640499990954121 / 312500000000000000000 : ℝ) * x ^ 3 +
          (8554310524177303497856422303 / 312500000000000000000 : ℝ) * x ^ 2 * t +
          (10287359631295031074710042273 / 312500000000000000000 : ℝ) * x * t ^ 2 +
          (3802935660307426150061534091 / 312500000000000000000 : ℝ) * t ^ 3 +
          (163752028847544211424447 / 156250000000000000 : ℝ) * x ^ 4 +
          (271368566221836518921227 / 39062500000000000 : ℝ) * x ^ 3 * t +
          (1049878763502357018576137 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (402910284824291654643387 / 39062500000000000 : ℝ) * x * t ^ 3 +
          (17284251556422532644227 / 6250000000000000 : ℝ) * t ^ 4 +
          (10519165808165535266727 / 156250000000000000 : ℝ) * x ^ 5 +
          (127228453049788702919059 / 156250000000000000 : ℝ) * x ^ 4 * t +
          (182674198398300621027703 / 78125000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (221405506484572282489991 / 78125000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (48990400569541622644227 / 31250000000000000 : ℝ) * x * t ^ 4 +
          (50780099433541622644227 / 156250000000000000 : ℝ) * t ^ 5 +
          (5216599 / 31250 : ℝ) * x ^ 6 + (521755481 / 15625 : ℝ) * x ^ 5 * t +
          (903167641 / 6250 : ℝ) * x ^ 4 * t ^ 2 + (3924968558 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (6782302269 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1445945397 / 15625 : ℝ) * x * t ^ 5 +
          (481981799 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y =
      X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (53 / 100) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid5Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid5_OS_O1 hx ht,
      fun _ ht => mixedGrid5_OS_O4 hx ht, mixedGrid5_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid5_OElo_O1 hx ht,
      fun _ ht => mixedGrid5_OElo_O4 hx ht, mixedGrid5_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid5_OEhi_O1 hx ht,
      fun _ ht => mixedGrid5_OEhi_O4 hx ht, mixedGrid5_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid5_OOlo_O6 hx ht,
      fun _ ht => mixedGrid5_OOlo_O4 hx ht, mixedGrid5_OOlo_O3 hx, mixedGrid5_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid5_OOhi_O6 hx ht,
      fun _ ht => mixedGrid5_OOhi_O4 hx ht, mixedGrid5_OOhi_O3 hx, mixedGrid5_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid5_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (53 / 100) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid5Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid5_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid5_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid5_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid5_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid5_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid5_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid5_iso_sig :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (2209 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ)
          (-1) ((53 / 100) + 1) +
      (257209 / 255000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 /
          10000 : ℝ) 1 ((53 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (2209 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ)
          (-1) ((53 / 100) + 1) +
      (257209 / 255000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 /
          10000 : ℝ) 1 ((53 / 100) + 2) =
      ((-1277118321053606463103 / 3378750000000000 : ℝ)) +
      √2 * (((12047525677531130117 / 45050000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-25342097893376465889 / 281562500000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2858977635178364388369469187 / 13515000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid5_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) (-1) ((53 / 100) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) (-1) ((53 / 100) + 3 + t) =
      ((880249487 / 50000000 : ℝ) + (124256 / 78125 : ℝ) * t + (704 / 3125 : ℝ) * t ^ 2) +
      √2 * (((3719044561 / 250000000 : ℝ) + (73338473 / 2500000 : ℝ) * t +
        (66717 / 6250 : ℝ) * t ^ 2 + (126 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((966077069222458276957 / 25000000000000000000 : ℝ) +
      (10769245516010606101 / 250000000000000000 : ℝ) * t +
      (9576008624063929 / 625000000000000 : ℝ) * t ^ 2 +
      (8909545442931 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 + t) =
      ((-9162134160263 / 250000000 : ℝ) + (-40321983 / 2500 : ℝ) * t + (-89011 / 50 : ℝ) * t ^ 2) +
      √2 * (((8020485008307 / 250000000 : ℝ) + (47806962711 / 2500000 : ℝ) * t +
        (12459312 / 3125 : ℝ) * t ^ 2 + (36672 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((218054451527002151260759 / 25000000000000000000 : ℝ) +
      (2728727204161306278507 / 250000000000000000 : ℝ) * t +
      (75355878176245559 / 19531250000000 : ℝ) * t ^ 2 +
      (81034437123801 / 195312500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid5_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) (1 + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-214804287203 / 3125000 : ℝ) + (-3412188 / 125 : ℝ) * t + (-1706094 / 625 : ℝ)
      * t ^ 2) +
        √2 * (((955968703 / 12500 : ℝ) + (2679718703 / 62500 : ℝ) * t + (8274 : ℝ) * t ^ 2 +
          (2758 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-1148931 / 250 : ℝ) + (-44799 / 25 : ℝ) * t + (-44799 / 250 : ℝ) * t ^ 2) +
        √2 * (((781359 / 200 : ℝ) + (1971359 / 1000 : ℝ) * t + (357 : ℝ) * t ^ 2 +
          (119 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-283086633077 / 25000000 : ℝ) + (-11284067 / 2500 : ℝ) * t +
        (-11284067 / 25000 : ℝ) * t ^ 2) +
        √2 * (((1057472429 / 100000 : ℝ) + (2897372429 / 500000 : ℝ) * t + (55197 / 50 : ℝ) * t ^
            2 +
          (18399 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((49272675617185850611 / 1250000000000000 : ℝ) +
        (208360053311914600611 / 6250000000000000 : ℝ) * t +
        (448572630752469 / 50000000000 : ℝ) * t ^ 2 +
        (195020050250823 / 250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((18586369487986083 / 20000000000000 : ℝ) +
        (99596263410016083 / 100000000000000 : ℝ) * t +
        (32567824176609 / 100000000000 : ℝ) * t ^ 2 +
        (16829141392203 / 500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((350994584415265458787071 / 625000000000000 : ℝ) +
      (33614754906377429077 / 62500000000 : ℝ) * t +
      (136019292963186529077 / 625000000000 : ℝ) * t ^ 2 +
      (1506027179568091 / 31250000 : ℝ) * t ^ 3 + (3915936174568091 / 625000000 : ℝ) * t ^ 4 +
      (1445945397 / 3125 : ℝ) * t ^ 5 + (481981799 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((475659047754528019967 / 1250000000000 : ℝ) +
        (2184665382011798569967 / 6250000000000 : ℝ) * t +
        (163400128508836233 / 1250000000 : ℝ) * t ^ 2 +
        (155899623591945411 / 6250000000 : ℝ) * t ^ 3 + (304298742267 / 125000 : ℝ) * t ^ 4 +
        (304298742267 / 3125000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1869571061134347959 / 10000000000 : ℝ) + (4892868204657247959 /
          25000000000 : ℝ) * t +
      (21805874768748847959 / 250000000000 : ℝ) * t ^ 2 +
      (66381606360229 / 3125000 : ℝ) * t ^ 3 + (186877056110229 / 62500000 : ℝ) * t ^ 4 +
      (1445945397 / 6250 : ℝ) * t ^ 5 + (481981799 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1465284621366065334054157997927 / 62500000000000000000000 : ℝ) +
          (13594603906728684043798962547927 / 312500000000000000000000 : ℝ) * t +
          (2047795404727098588752514273 / 62500000000000000000 : ℝ) * t ^ 2 +
          (4036503692997599441759838091 / 312500000000000000000 : ℝ) * t ^ 3 +
          (17642191329222532644227 / 6250000000000000 : ℝ) * t ^ 4 +
          (50780099433541622644227 / 156250000000000000 : ℝ) * t ^ 5 +
          (481981799 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) (1 + 4 + t) X Y = X ^ 2 * M11 + 2 * X
      * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 (53 /
          100) +
      (2209 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ)
          (-1) ((53 / 100) + 1) +
      (257209 / 255000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 /
          10000 : ℝ) 1 ((53 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-112644352144226207429987 / 84468750000000000 : ℝ)) +
        √2 * (((1062022332907057173393 / 1126250000000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-7315158 / 125 : ℝ)) +
        √2 * (((10345431 / 250 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1721405753893 / 12500000 : ℝ)) +
        √2 * (((608602762081 / 6250000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((1268612943736384785970329675650347360690399 /
          844687500000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((83207198762770954875844405011 / 62500000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((51981856525100574002991141829 / 439941406250000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((588107571960501539520352627899 / 7039062500000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1663450973696401584723334739 / 56312500000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((30278211002024893904581740019513841490050449 /
            281562500000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid5Alpha (53 / 100) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ) 1 (53 /
          100) +
      (2209 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 / 10000 : ℝ)
          (-1) ((53 / 100) + 1) +
      (257209 / 255000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid5Alpha (53 / 100) 1 (-13091 /
          10000 : ℝ) 1 ((53 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid5Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-2374433745221417510781 / 7039062500000000 : ℝ) * X ^ 2 +
      (-4218339861 / 62500 : ℝ) * X * Y + (-3605031 / 250 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid5_casimir_sigma : casimir3d (53 / 100) 0 = (-13091 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid5_casimir_eps : casimir3d 1 0 = (-2 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid5_b2_eps : casimir3d_b2 1 0 = (1 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid5_b1_sigma : rpB1 (53 / 100) 0 (1 - (53 / 100)) = (2209 / 2650 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid5_b2_sigma : rpB2Scalar (53 / 100) (1 - (53 / 100)) = (257209 / 255000 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid5_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid5Alpha (53 / 100) 1 := by
  unfold mixedSigmaLead
  rw [mixedGrid5_casimir_sigma, mixedGrid5_b1_sigma, mixedGrid5_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid5_iso_sig

theorem mixedGrid5_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((53 / 100) : ℝ) - 1) :=
  mixedGrid_kappa_p8 (by norm_num)

theorem mixedGrid5_isolated_nonneg (S : MixedCorrelator3DSolution (53 / 100) 1) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid5Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid5Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid5Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid5_kappa_le mixedGrid5_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid5_casimir_sigma, mixedGrid5_casimir_eps, mixedGrid5_b2_eps, mixedGrid5_b1_sigma,
        mixedGrid5_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid5_iso_core X Y
  · rw [mixedGrid5_casimir_eps]; exact mixedGrid5_iso_etail ht X Y
  · rw [mixedGrid5_casimir_sigma]; exact mixedGrid5_iso_sm ht
  · rw [mixedGrid5_casimir_sigma]; exact mixedGrid5_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(53/100, 1)``. -/
theorem mixedGrid5_excludes (S : MixedCorrelator3DSolution (53 / 100) 1) : False :=
  S.exclusion mixedGrid5Alpha mixedGrid5Alpha_identity_pos (mixedGrid5_isolated_nonneg S)
    (fun i x y => mixedGrid5_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid5_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid5_excludes_exact (S : MixedCorrelator3DSolutionExact (53 / 100) 1) : False :=
  mixedGrid5_excludes S.toSolution

end MixedGrid5

/-! ### Grid point 6: `(Δ_σ, Δ_ε) = (51/100, 51/50)` -/

section MixedGrid6

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(51/100, 51/50)``. -/
def mixedGrid6Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 153 / 100, -69 / 100]
  | ⟨1, _⟩ => ![22 / 5, 21 / 100, 1 / 50]
  | ⟨2, _⟩ => ![351 / 100, 103 / 100, -1 / 50]
  | ⟨3, _⟩ => ![339 / 100, 103 / 100, -1 / 50]
  | ⟨4, _⟩ => ![-3 / 2, -11 / 100, -3 / 20]

theorem mixedGrid6Alpha_identity :
    mixedPair mixedGrid6Alpha (mixedIdentityVec (51 / 100) (51 / 50)) = (303651 / 12500000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid6Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid6Alpha_identity_pos : 0 < mixedPair mixedGrid6Alpha (mixedIdentityVec (51 / 100)
    (51 / 50)) := by
  rw [mixedGrid6Alpha_identity]; norm_num

theorem mixedGrid6_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) =
      ((50449359 / 12500000 : ℝ) + (87 / 25 : ℝ) * x + (42 / 25 : ℝ) * t +
      (22 / 25 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((307059 / 125000 : ℝ) + (102353 / 125000 : ℝ) * x + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3512329387457979 / 6250000000000000 : ℝ) +
      (14512549962485993 / 6250000000000000 : ℝ) * x +
      (3262549962485993 / 6250000000000000 : ℝ) * t + (22 / 25 : ℝ) * x ^ 2 +
      (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-63411473809 / 12500000 : ℝ) + (-1262207 / 625 : ℝ) * x + (-50594 / 25 : ℝ) * t +
      (-125604 / 625 : ℝ) * x ^ 2 + (-50594 / 125 : ℝ) * x * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((119175211 / 25000 : ℝ) + (326575211 / 125000 : ℝ) * x + (327175211 / 125000 : ℝ) * t +
        (12416 / 25 : ℝ) * x ^ 2 + (24936 / 25 : ℝ) * x * t + (2496 / 5 : ℝ) * t ^ 2 +
        (824 / 25 : ℝ) * x ^ 3 + (2488 / 25 : ℝ) * x ^ 2 * t + (2496 / 25 : ℝ) * x * t ^ 2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4171625207650641007 / 2500000000000000 : ℝ) +
      (20940569253004441007 / 12500000000000000 : ℝ) * x +
      (20972562066746641007 / 12500000000000000 : ℝ) * t +
      (9792746554989 / 19531250000 : ℝ) * x ^ 2 + (314325367390729 / 312500000000 : ℝ) * x * t +
      (3934370393243 / 7812500000 : ℝ) * t ^ 2 + (14566399692411 / 312500000000 : ℝ) * x ^ 3 +
      (43982041789707 / 312500000000 : ℝ) * x ^ 2 * t +
      (5515432893243 / 39062500000 : ℝ) * x * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x +
          0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-1265516930281 / 6250000 : ℝ) + (-1535070283 / 15625 : ℝ) * x +
      (-9710472 / 625 : ℝ) * x ^ 2 + (-19776 / 25 : ℝ) * x ^ 3) +
      √2 * (((447427885627 / 3125000 : ℝ) + (4354105299 / 62500 : ℝ) * x +
        (6970048 / 625 : ℝ) * x ^ 2 + (14832 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-357525633 / 6250 : ℝ) + (-979725633 / 31250 : ℝ) * x + (-148992 / 25 :
        ℝ) * x ^ 2 +
      (-9888 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((11889573659105599 / 312500000000000000 : ℝ) +
      (1735363383288399863 / 6250000000000000 : ℝ) * x +
      (229163143702959 / 976562500000 : ℝ) * x ^ 2 + (7497597231699 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((95449359 / 12500000 : ℝ) + (87 / 25 : ℝ) * x + (42 / 25 : ℝ) * t +
      (22 / 25 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((307059 / 125000 : ℝ) + (102353 / 125000 : ℝ) * x + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((26012329387457979 / 6250000000000000 : ℝ) +
      (14512549962485993 / 6250000000000000 : ℝ) * x +
      (3262549962485993 / 6250000000000000 : ℝ) * t + (22 / 25 : ℝ) * x ^ 2 +
      (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-63305753809 / 12500000 : ℝ) + (-1262207 / 625 : ℝ) * x + (-50594 / 25 : ℝ) * t +
      (-125604 / 625 : ℝ) * x ^ 2 + (-50594 / 125 : ℝ) * x * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((118935211 / 25000 : ℝ) + (326335211 / 125000 : ℝ) * x + (326935211 / 125000 : ℝ) * t +
        (12416 / 25 : ℝ) * x ^ 2 + (24936 / 25 : ℝ) * x * t + (2496 / 5 : ℝ) * t ^ 2 +
        (824 / 25 : ℝ) * x ^ 3 + (2488 / 25 : ℝ) * x ^ 2 * t + (2496 / 25 : ℝ) * x * t ^ 2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4158828082153761007 / 2500000000000000 : ℝ) +
      (20906628127507561007 / 12500000000000000 : ℝ) * x +
      (20938620941249761007 / 12500000000000000 : ℝ) * t +
      (9792746554989 / 19531250000 : ℝ) * x ^ 2 + (314325367390729 / 312500000000 : ℝ) * x * t +
      (3934370393243 / 7812500000 : ℝ) * t ^ 2 + (14566399692411 / 312500000000 : ℝ) * x ^ 3 +
      (43982041789707 / 312500000000 : ℝ) * x ^ 2 * t +
      (5515432893243 / 39062500000 : ℝ) * x * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x +
          0 + 2) =
      ((-1263125450281 / 6250000 : ℝ) + (-1534350283 / 15625 : ℝ) * x +
      (-9710472 / 625 : ℝ) * x ^ 2 + (-19776 / 25 : ℝ) * x ^ 3) +
      √2 * (((446582725627 / 3125000 : ℝ) + (4351945299 / 62500 : ℝ) * x +
        (6970048 / 625 : ℝ) * x ^ 2 + (14832 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-356805633 / 6250 : ℝ) + (-979005633 / 31250 : ℝ) * x + (-148992 / 25 :
        ℝ) * x ^ 2 +
      (-9888 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((62216136396185599 / 312500000000000000 : ℝ) +
      (1717893253816479863 / 6250000000000000 : ℝ) * x +
      (229163143702959 / 976562500000 : ℝ) * x ^ 2 + (7497597231699 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((95449359 / 12500000 : ℝ) + (162 / 25 : ℝ) * x + (42 / 25 : ℝ) * t +
      (37 / 25 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((307059 / 125000 : ℝ) + (102353 / 125000 : ℝ) * x + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((26012329387457979 / 6250000000000000 : ℝ) +
      (33262549962485993 / 6250000000000000 : ℝ) * x +
      (3262549962485993 / 6250000000000000 : ℝ) * t + (37 / 25 : ℝ) * x ^ 2 +
      (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-63305753809 / 12500000 : ℝ) + (-1257802 / 625 : ℝ) * x + (-50594 / 25 : ℝ) * t +
      (-124723 / 625 : ℝ) * x ^ 2 + (-50594 / 125 : ℝ) * x * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((118935211 / 25000 : ℝ) + (325335211 / 125000 : ℝ) * x + (326935211 / 125000 : ℝ) * t +
        (12336 / 25 : ℝ) * x ^ 2 + (24896 / 25 : ℝ) * x * t + (2496 / 5 : ℝ) * t ^ 2 +
        (816 / 25 : ℝ) * x ^ 3 + (496 / 5 : ℝ) * x ^ 2 * t + (2496 / 25 : ℝ) * x * t ^ 2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4158828082153761007 / 2500000000000000 : ℝ) +
      (20853306771270561007 / 12500000000000000 : ℝ) * x +
      (20938620941249761007 / 12500000000000000 : ℝ) * t +
      (77855115658727 / 156250000000 : ℝ) * x ^ 2 + (39202282576193 / 39062500000 : ℝ) * x * t +
      (3934370393243 / 7812500000 : ℝ) * t ^ 2 + (7212489168087 / 156250000000 : ℝ) * x ^ 3 +
      (4384062043347 / 31250000000 : ℝ) * x ^ 2 * t +
      (5515432893243 / 39062500000 : ℝ) * x * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
          x + 0 + 2) =
      ((-1263125450281 / 6250000 : ℝ) + (-1529368033 / 15625 : ℝ) * x +
      (-9646614 / 625 : ℝ) * x ^ 2 + (-19584 / 25 : ℝ) * x ^ 3) +
      √2 * (((446582725627 / 3125000 : ℝ) + (4337859299 / 62500 : ℝ) * x +
        (6923876 / 625 : ℝ) * x ^ 2 + (14688 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-356805633 / 6250 : ℝ) + (-976005633 / 31250 : ℝ) * x + (-148032 / 25 :
        ℝ) * x ^ 2 +
      (-9792 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((62216136396185599 / 312500000000000000 : ℝ) +
      (1718732029862097863 / 6250000000000000 : ℝ) * x +
      (3630633584203653 / 15625000000000 : ℝ) * x ^ 2 +
      (3712402512783 / 78125000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((74949359 / 12500000 : ℝ) + (71 / 25 : ℝ) * x + (56 / 25 : ℝ) * t +
      (22 / 25 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((102353 / 31250 : ℝ) + (102353 / 125000 : ℝ) * x + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2131219837485993 / 1562500000000000 : ℝ) +
      (10512549962485993 / 6250000000000000 : ℝ) * x +
      (6762549962485993 / 6250000000000000 : ℝ) * t + (22 / 25 : ℝ) * x ^ 2 +
      (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-40644173809 / 12500000 : ℝ) + (-1010999 / 625 : ℝ) * x + (-202376 / 125 : ℝ) * t +
      (-125604 / 625 : ℝ) * x ^ 2 + (-50594 / 125 : ℝ) * x * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((81735211 / 31250 : ℝ) + (214695211 / 125000 : ℝ) * x + (214855211 / 125000 : ℝ) * t +
        (9944 / 25 : ℝ) * x ^ 2 + (3992 / 5 : ℝ) * x * t + (9984 / 25 : ℝ) * t ^ 2 +
        (824 / 25 : ℝ) * x ^ 3 + (2488 / 25 : ℝ) * x ^ 2 * t + (2496 / 25 : ℝ) * x * t ^ 2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1398060939687361007 / 3125000000000000 : ℝ) +
      (10142507917208881007 / 12500000000000000 : ℝ) * x +
      (10147515334206801007 / 12500000000000000 : ℝ) * t +
      (112984745802591 / 312500000000 : ℝ) * x ^ 2 + (45272256762263 / 62500000000 : ℝ) * x * t +
      (3539104768243 / 9765625000 : ℝ) * t ^ 2 + (14566399692411 / 312500000000 : ℝ) * x ^ 3 +
      (43982041789707 / 312500000000 : ℝ) * x ^ 2 * t +
      (5515432893243 / 39062500000 : ℝ) * x * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-1265516930281 / 6250000 : ℝ) + (-1537063183 / 15625 : ℝ) * x +
      (-9720072 / 625 : ℝ) * x ^ 2 + (-19776 / 25 : ℝ) * x ^ 3) +
      √2 * (((447427885627 / 3125000 : ℝ) + (4359739699 / 62500 : ℝ) * x +
        (6977248 / 625 : ℝ) * x ^ 2 + (14832 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-357525633 / 6250 : ℝ) + (-980925633 / 31250 : ℝ) * x + (-149184 / 25 :
        ℝ) * x ^ 2 +
      (-9888 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((11889573659105599 / 312500000000000000 : ℝ) +
      (1735027872870152663 / 6250000000000000 : ℝ) * x +
      (460146092559243 / 1953125000000 : ℝ) * x ^ 2 + (7497597231699 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2) =
      ((1144838631 / 6250000 : ℝ) + (1088309 / 15625 : ℝ) * x + (396 / 25 : ℝ) * x ^ 2) +
      √2 * ((0 : ℝ) -
        ((403965827 / 3125000 : ℝ) + (3051177 / 62500 : ℝ) * x + (264 / 25 : ℝ) * x ^ 2)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((614118 / 15625 : ℝ) + (307059 / 31250 : ℝ) * x)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((56268210927360587 / 156250000000000000 : ℝ) +
      (1911005268903937 / 3125000000000000 : ℝ) * x + (141547622073 / 156250000000 : ℝ) * x ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((74949359 / 12500000 : ℝ) + (116 / 25 : ℝ) * x + (56 / 25 : ℝ) * t +
      (37 / 25 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((102353 / 31250 : ℝ) + (102353 / 125000 : ℝ) * x + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((2131219837485993 / 1562500000000000 : ℝ) +
      (21762549962485993 / 6250000000000000 : ℝ) * x +
      (6762549962485993 / 6250000000000000 : ℝ) * t + (37 / 25 : ℝ) * x ^ 2 +
      (14 / 25 : ℝ) * x * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-40644173809 / 12500000 : ℝ) + (-1008356 / 625 : ℝ) * x + (-202376 / 125 : ℝ) * t +
      (-124723 / 625 : ℝ) * x ^ 2 + (-50594 / 125 : ℝ) * x * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((81735211 / 31250 : ℝ) + (214215211 / 125000 : ℝ) * x + (214855211 / 125000 : ℝ) * t +
        (9888 / 25 : ℝ) * x ^ 2 + (19936 / 25 : ℝ) * x * t + (9984 / 25 : ℝ) * t ^ 2 +
        (816 / 25 : ℝ) * x ^ 3 + (496 / 5 : ℝ) * x ^ 2 * t + (2496 / 25 : ℝ) * x * t ^ 2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1398060939687361007 / 3125000000000000 : ℝ) +
      (10127485666215121007 / 12500000000000000 : ℝ) * x +
      (10147515334206801007 / 12500000000000000 : ℝ) * t +
      (28108824077233 / 78125000000 : ℝ) * x ^ 2 + (56484254935651 / 78125000000 : ℝ) * x * t +
      (3539104768243 / 9765625000 : ℝ) * t ^ 2 + (7212489168087 / 156250000000 : ℝ) * x ^ 3 +
      (4384062043347 / 31250000000 : ℝ) * x ^ 2 * t +
      (5515432893243 / 39062500000 : ℝ) * x * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x +
          1 + 2) =
      ((-1265516930281 / 6250000 : ℝ) + (-1534073833 / 15625 : ℝ) * x +
      (-9665814 / 625 : ℝ) * x ^ 2 + (-19584 / 25 : ℝ) * x ^ 3) +
      √2 * (((447427885627 / 3125000 : ℝ) + (4351288099 / 62500 : ℝ) * x +
        (6938276 / 625 : ℝ) * x ^ 2 + (14688 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-357525633 / 6250 : ℝ) + (-979125633 / 31250 : ℝ) * x + (-148416 / 25 :
        ℝ) * x ^ 2 +
      (-9792 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((11889573659105599 / 312500000000000000 : ℝ) +
      (1735531138497523463 / 6250000000000000 : ℝ) * x +
      (3659750466656853 / 15625000000000 : ℝ) * x ^ 2 +
      (3712402512783 / 78125000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 +
          x + 2) =
      ((1144838631 / 6250000 : ℝ) + (1594559 / 15625 : ℝ) * x + (666 / 25 : ℝ) * x ^ 2) +
      √2 * ((0 : ℝ) -
        ((403965827 / 3125000 : ℝ) + (4401177 / 62500 : ℝ) * x + (444 / 25 : ℝ) * x ^ 2)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((614118 / 15625 : ℝ) + (307059 / 31250 : ℝ) * x)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((56268210927360587 / 156250000000000000 : ℝ) +
      (7701589808253937 / 3125000000000000 : ℝ) * x + (476114728791 / 312500000000 : ℝ) * x ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1457247432021 / 7812500 : ℝ) + (-7234996023 / 78125 : ℝ) * x +
        (-45282801 / 3125 : ℝ) * x ^ 2 + (-88128 / 125 : ℝ) * x ^ 3) +
        √2 * (((257775996729 / 1953125 : ℝ) + (5136334619 / 78125 : ℝ) * x +
          (32505246 / 3125 : ℝ) * x ^ 2 + (65484 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-55645306344 / 1953125 : ℝ) + (-1010700744 / 78125 : ℝ) * x +
        (-6109964 / 3125 : ℝ) * x ^ 2 + (-12096 / 125 : ℝ) * x ^ 3) +
        √2 * (((39347868249 / 1953125 : ℝ) + (715658707 / 78125 : ℝ) * x +
          (4361544 / 3125 : ℝ) * x ^ 2 + (8988 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-7602977950167 / 125000000 : ℝ) + (-2304329229 / 78125 : ℝ) * x +
        (-29156889 / 6250 : ℝ) * x ^ 2 + (-29664 / 125 : ℝ) * x ^ 3) +
        √2 * (((1344056098833 / 31250000 : ℝ) + (26132058617 / 1250000 : ℝ) * x +
          (10438272 / 3125 : ℝ) * x ^ 2 + (22042 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((23845262234655748773 / 195312500000000000 : ℝ) +
        (2887805606034668703 / 7812500000000000 : ℝ) * x +
        (34327937068659651 / 156250000000000 : ℝ) * x ^ 2 +
        (112009022955927 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((98258408370419013 / 195312500000000000 : ℝ) +
        (139350546757805559 / 7812500000000000 : ℝ) * x +
        (727383470918741 / 39062500000000 : ℝ) * x ^ 2 +
        (15373787464539 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((50513195439867851776117071 / 15625000000000000 : ℝ) +
      (28651646272139158132257 / 9765625000000 : ℝ) * x +
      (844846643628103097809 / 781250000000 : ℝ) * x ^ 2 +
      (101131661923970823 / 488281250 : ℝ) * x ^ 3 + (846836202884533 / 39062500 : ℝ) * x ^ 4 +
      (456505143984 / 390625 : ℝ) * x ^ 5 + (391484248 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((4464777796569732287475513 / 1953125000000000 : ℝ) +
        (162078065721568825668897 / 78125000000000 : ℝ) * x +
        (74674323618918404877 / 97656250000 : ℝ) * x ^ 2 +
        (143019549065344777 / 976562500 : ℝ) * x ^ 3 + (149691096593748 / 9765625 : ℝ) * x ^ 4 +
        (322706354658 / 390625 : ℝ) * x ^ 5 + (276481152 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((790104808193937757163487 / 976562500000000 : ℝ) +
      (14359729402155152342391 / 19531250000000 : ℝ) * x +
      (424436648611726451407 / 1562500000000 : ℝ) * x ^ 2 +
      (51034622755012299 / 976562500 : ℝ) * x ^ 3 + (215379016536443 / 39062500 : ℝ) * x ^ 4 +
      (117607715496 / 390625 : ℝ) * x ^ 5 + (102720428 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((5853073671483049118912599953 / 97656250000000000000000000 : ℝ) +
          (8573467682545324599363235257 / 3906250000000000000000000 : ℝ) * x +
          (19461504265815123783213637 / 4882812500000000000000 : ℝ) * x ^ 2 +
          (156893712960475795165537 / 48828125000000000000 : ℝ) * x ^ 3 +
          (173396884002591049997 / 122070312500000000 : ℝ) * x ^ 4 +
          (3236014011152835849 / 9765625000000000 : ℝ) * x ^ 5 +
          (187833241856929 / 6103515625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-885453624 / 15625 : ℝ) * X ^ 2 + (-537036579 / 15625 : ℝ) * X * Y +
      (-119988072 / 15625 : ℝ) * Y ^ 2 + (-2479803624 / 78125 : ℝ) * x * X ^ 2 +
      (-1470336579 / 78125 : ℝ) * x * X * Y + (-302688072 / 78125 : ℝ) * x * Y ^ 2 +
      (-730512 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-446976 / 125 : ℝ) * x ^ 2 * X * Y +
      (-88704 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-44064 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-29664 / 125 : ℝ) * x ^ 3 * X * Y + (-6048 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5509871103 / 1562500 : ℝ) + (-867213 / 625 : ℝ) * x + (-177624 / 125 : ℝ) * t +
        (-81843 / 625 : ℝ) * x ^ 2 + (-177624 / 625 : ℝ) * x * t + (-88812 / 625 : ℝ) * t ^ 2) +
        √2 * (((12297967 / 3125 : ℝ) + (34441717 / 15625 : ℝ) * x + (35735467 / 15625 : ℝ) * t +
          (10146 / 25 : ℝ) * x ^ 2 + (22086 / 25 : ℝ) * x * t + (450 : ℝ) * t ^ 2 +
          (612 / 25 : ℝ) * x ^ 3 + (2112 / 25 : ℝ) * x ^ 2 * t + (90 : ℝ) * x * t ^ 2 +
          (30 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-246875592 / 390625 : ℝ) + (-154392 / 625 : ℝ) * x + (-30696 / 125 : ℝ) * t +
        (-15652 / 625 : ℝ) * x ^ 2 + (-30696 / 625 : ℝ) * x * t + (-15348 / 625 : ℝ) * t ^ 2) +
        √2 * (((1666501 / 3125 : ℝ) + (4204001 / 15625 : ℝ) * x + (4166501 / 15625 : ℝ) * t +
          (1232 / 25 : ℝ) * x ^ 2 + (2412 / 25 : ℝ) * x * t + (48 : ℝ) * t ^ 2 +
          (84 / 25 : ℝ) * x ^ 3 + (244 / 25 : ℝ) * x ^ 2 * t + (48 / 5 : ℝ) * x * t ^ 2 +
          (16 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-31853208581 / 25000000 : ℝ) + (-317708 / 625 : ℝ) * x + (-12701 / 25 : ℝ) * t +
        (-63627 / 1250 : ℝ) * x ^ 2 + (-12701 / 125 : ℝ) * x * t + (-12701 / 250 : ℝ) * t ^ 2) +
        √2 * (((59670731 / 50000 : ℝ) + (163370731 / 250000 : ℝ) * x + (163670731 / 250000 : ℝ) *
            t +
          (3104 / 25 : ℝ) * x ^ 2 + (6234 / 25 : ℝ) * x * t + (624 / 5 : ℝ) * t ^ 2 +
          (206 / 25 : ℝ) * x ^ 3 + (622 / 25 : ℝ) * x ^ 2 * t + (624 / 25 : ℝ) * x * t ^ 2 +
          (208 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((637220951497870179 / 312500000000000 : ℝ) +
        (2702761829270938929 / 1562500000000000 : ℝ) * x +
        (2833458208902557679 / 1562500000000000 : ℝ) * t +
        (553744540190301 / 1250000000000 : ℝ) * x ^ 2 +
        (1206468036925191 / 1250000000000 : ℝ) * x * t +
        (988593806133 / 2000000000 : ℝ) * t ^ 2 + (21637467504261 / 625000000000 : ℝ) * x ^ 3 +
        (4666904755821 / 39062500000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 10000000000 : ℝ) * x * t ^ 2 + (424264068711 / 10000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((38178357990316737 / 312500000000000 : ℝ) +
        (208555523041704237 / 1562500000000000 : ℝ) * x +
        (205532222182816737 / 1562500000000000 : ℝ) * t +
        (6976444430249 / 156250000000 : ℝ) * x ^ 2 +
        (54581077810911 / 625000000000 : ℝ) * x * t + (270784068711 / 6250000000 : ℝ) * t ^ 2 +
        (2969848480977 / 625000000000 : ℝ) * x ^ 3 +
        (8626702730457 / 625000000000 : ℝ) * x ^ 2 * t +
        (424264068711 / 31250000000 : ℝ) * x * t ^ 2 + (141421356237 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1221279299868245073863 / 625000000000000 : ℝ) +
      (28153191157177419 / 15625000000 : ℝ) * x + (5881997261601501 / 3125000000 : ℝ) * t +
      (21431435171474777 / 31250000000 : ℝ) * x ^ 2 +
      (23052321071401501 / 15625000000 : ℝ) * x * t +
      (23821305483601501 / 31250000000 : ℝ) * t ^ 2 + (21822028923 / 156250 : ℝ) * x ^ 3 +
      (181583136169 / 390625 : ℝ) * x ^ 2 * t + (385358701269 / 781250 : ℝ) * x * t ^ 2 +
      (13153654111 / 78125 : ℝ) * t ^ 3 + (25474163549 / 1562500 : ℝ) * x ^ 4 +
      (29314003424 / 390625 : ℝ) * x ^ 3 * t + (47940605823 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (33533054111 / 390625 : ℝ) * x * t ^ 3 + (34073654111 / 1562500 : ℝ) * t ^ 4 +
      (26192 / 25 : ℝ) * x ^ 5 + (3958384 / 625 : ℝ) * x ^ 4 * t +
      (1782096 / 125 : ℝ) * x ^ 3 * t ^ 2 + (9580288 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (4977552 / 625 : ℝ) * x * t ^ 4 + (200832 / 125 : ℝ) * t ^ 5 + (17944 / 625 : ℝ) * x ^ 6 +
      (140944 / 625 : ℝ) * x ^ 5 * t + (414472 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (611776 / 625 : ℝ) * x ^ 3 * t ^ 3 + (487664 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((829084845625884041 / 625000000000 : ℝ) +
        (3673186725423384041 / 3125000000000 : ℝ) * x +
        (3840698987254884041 / 3125000000000 : ℝ) * t + (12944902535119 / 31250000 : ℝ) * x ^ 2 +
        (27951301726111 / 31250000 : ℝ) * x * t + (14441762424887 / 31250000 : ℝ) * t ^ 2 +
        (2837203318881 / 39062500 : ℝ) * x ^ 3 + (19062399429391 / 78125000 : ℝ) * x ^ 2 * t +
        (40580564524887 / 156250000 : ℝ) * x * t ^ 2 + (13825454141629 / 156250000 : ℝ) * t ^ 3 +
        (19715132 / 3125 : ℝ) * x ^ 4 + (462638678 / 15625 : ℝ) * x ^ 3 * t +
        (763262112 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (534720014 / 15625 : ℝ) * x * t ^ 3 +
        (1081384 / 125 : ℝ) * t ^ 4 + (3346674 / 15625 : ℝ) * x ^ 5 +
        (4198606 / 3125 : ℝ) * x ^ 4 * t + (48097214 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (52078538 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (1081384 / 625 : ℝ) * x * t ^ 4 +
        (1081384 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1686014883613191 / 2500000000 : ℝ) + (4216070194913191 / 6250000000 :
          ℝ) * x +
      (4415111299613191 / 6250000000 : ℝ) * t + (17502752195813191 / 62500000000 : ℝ) * x ^ 2 +
      (18847114754213191 / 31250000000 : ℝ) * x * t +
      (19515496963613191 / 62500000000 : ℝ) * t ^ 2 + (97120713783 / 1562500 : ℝ) * x ^ 3 +
      (80816289844 / 390625 : ℝ) * x ^ 2 * t + (343277873913 / 1562500 : ℝ) * x * t ^ 2 +
      (5867096416 / 78125 : ℝ) * t ^ 3 + (12199266067 / 1562500 : ℝ) * x ^ 4 +
      (28062212483 / 781250 : ℝ) * x ^ 3 * t + (91790498147 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
      (16056796416 / 390625 : ℝ) * x * t ^ 3 + (4081774104 / 390625 : ℝ) * t ^ 4 +
      (13096 / 25 : ℝ) * x ^ 5 + (1979192 / 625 : ℝ) * x ^ 4 * t +
      (891048 / 125 : ℝ) * x ^ 3 * t ^ 2 + (4790144 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (2488776 / 625 : ℝ) * x * t ^ 4 + (100416 / 125 : ℝ) * t ^ 5 + (8972 / 625 : ℝ) * x ^ 6 +
      (70472 / 625 : ℝ) * x ^ 5 * t + (207236 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (305888 / 625 : ℝ) * x ^ 3 * t ^ 3 + (243832 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (100416 / 625 : ℝ) * x * t ^ 5 + (16736 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2438813341019562175180001121 / 31250000000000000000000 : ℝ) +
          (21798387359377647081127501121 / 156250000000000000000000 : ℝ) * x +
          (22521433240325661166179001121 / 156250000000000000000000 : ℝ) * t +
          (156228922131112147638839 / 1562500000000000000 : ℝ) * x ^ 2 +
          (328776607778066081334791 / 1562500000000000000 : ℝ) * x * t +
          (169878459882821478052447 / 1562500000000000000 : ℝ) * t ^ 2 +
          (72154790897947093735161 / 1953125000000000000 : ℝ) * x ^ 3 +
          (467916171462523730804471 / 3906250000000000000 : ℝ) * x ^ 2 * t +
          (984107776683405178152447 / 7812500000000000000 : ℝ) * x * t ^ 2 +
          (337758173442276342684149 / 7812500000000000000 : ℝ) * t ^ 3 +
          (288336500493600823 / 39062500000000 : ℝ) * x ^ 4 +
          (12957256101271156659 / 390625000000000 : ℝ) * x ^ 3 * t +
          (1309700941373121021 / 24414062500000 : ℝ) * x ^ 2 * t ^ 2 +
          (14627846714129413167 / 390625000000000 : ℝ) * x * t ^ 3 +
          (7478652562120413 / 781250000000 : ℝ) * t ^ 4 +
          (290927206008386897 / 390625000000000 : ℝ) * x ^ 5 +
          (346354861292748943 / 78125000000000 : ℝ) * x ^ 4 * t +
          (3868556691212669767 / 390625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (4146425631286944989 / 390625000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (21551525506620413 / 3906250000000 : ℝ) * x * t ^ 4 +
          (21821825506620413 / 19531250000000 : ℝ) * t ^ 5 + (17944 / 625 : ℝ) * x ^ 6 +
          (140944 / 625 : ℝ) * x ^ 5 * t + (414472 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (611776 / 625 : ℝ) * x ^ 3 * t ^ 3 + (487664 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X Y = X
      ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-117554586927 / 781250 : ℝ) + (-1195545858 / 15625 : ℝ) * x +
        (-7560774 / 625 : ℝ) * x ^ 2 + (-14688 / 25 : ℝ) * x ^ 3) +
        √2 * (((41570535709 / 390625 : ℝ) + (848817306 / 15625 : ℝ) * x +
          (5442216 / 625 : ℝ) * x ^ 2 + (11016 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-9355303656 / 390625 : ℝ) + (-169197624 / 15625 : ℝ) * x +
        (-1020936 / 625 : ℝ) * x ^ 2 + (-2016 / 25 : ℝ) * x ^ 3) +
        √2 * (((6615489304 / 390625 : ℝ) + (119844618 / 15625 : ℝ) * x + (730024 / 625 : ℝ) * x ^
            2 +
          (1512 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-633954223229 / 12500000 : ℝ) + (-769338893 / 31250 : ℝ) * x +
        (-2435043 / 625 : ℝ) * x ^ 2 + (-4944 / 25 : ℝ) * x ^ 3) +
        √2 * (((224119153943 / 6250000 : ℝ) + (2181895779 / 125000 : ℝ) * x +
          (1747462 / 625 : ℝ) * x ^ 2 + (3708 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1232193115418367033 / 39062500000000000 : ℝ) +
        (243154405978318761 / 781250000000000 : ℝ) * x +
        (1696020956837649 / 7812500000000 : ℝ) * x ^ 2 +
        (11137207538349 / 312500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((5137992880898631 / 4882812500000000 : ℝ) +
        (14413007632591233 / 781250000000000 : ℝ) * x +
        (143423020694961 / 7812500000000 : ℝ) * x ^ 2 +
        (1528636328793 / 312500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((322562737785677636438639 / 156250000000000 : ℝ) +
      (188824725812323369057 / 97656250000 : ℝ) * x +
      (5697435809230948081 / 7812500000 : ℝ) * x ^ 2 + (1387549314121446 / 9765625 : ℝ) * x ^ 3 +
      (5882070702997 / 390625 : ℝ) * x ^ 4 + (12783116736 / 15625 : ℝ) * x ^ 5 +
      (10981728 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((57021574328416504284101 / 39062500000000 : ℝ) +
        (1068153159144156587473 / 781250000000 : ℝ) * x +
        (1007170299434068829 / 1953125000 : ℝ) * x ^ 2 +
        (981129682690393 / 9765625 : ℝ) * x ^ 3 + (4158918494292 / 390625 : ℝ) * x ^ 4 +
        (9035438088 / 15625 : ℝ) * x ^ 5 + (7751808 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((20173020028050394025967 / 39062500000000 : ℝ) +
      (189225558002304881307 / 390625000000 : ℝ) * x +
      (2863115332103644263 / 15625000000 : ℝ) * x ^ 2 + (350533964460399 / 9765625 : ℝ) * x ^ 3 +
      (1500327543167 / 390625 : ℝ) * x ^ 4 + (3311396784 / 15625 : ℝ) * x ^ 5 +
      (2906928 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((34145677426082737159713981 / 1953125000000000000000000 : ℝ) +
          (56106893909646263229396713 / 39062500000000000000000 : ℝ) * x +
          (252761087562182589747349 / 97656250000000000000 : ℝ) * x ^ 2 +
          (1120520355314643389233 / 488281250000000000 : ℝ) * x ^ 3 +
          (5897044203062300813 / 4882812500000000 : ℝ) * x ^ 4 +
          (31735311909900441 / 97656250000000 : ℝ) * x ^ 5 +
          (7428122435241 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 +
          x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-141365604 / 3125 : ℝ) * X ^ 2 + (-178652193 / 6250 : ℝ) * X * Y +
      (-20178012 / 3125 : ℝ) * Y ^ 2 + (-407090604 / 15625 : ℝ) * x * X ^ 2 +
      (-489752193 / 31250 : ℝ) * x * X * Y + (-50628012 / 15625 : ℝ) * x * Y ^ 2 +
      (-121752 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-74496 / 25 : ℝ) * x ^ 2 * X * Y +
      (-14784 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-7344 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-4944 / 25 : ℝ) * x ^ 3 * X * Y + (-1008 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5405336103 / 1562500 : ℝ) + (-867213 / 625 : ℝ) * x + (-177624 / 125 : ℝ) * t +
        (-81843 / 625 : ℝ) * x ^ 2 + (-177624 / 625 : ℝ) * x * t + (-88812 / 625 : ℝ) * t ^ 2) +
        √2 * (((11780467 / 3125 : ℝ) + (33924217 / 15625 : ℝ) * x + (35217967 / 15625 : ℝ) * t +
          (10146 / 25 : ℝ) * x ^ 2 + (22086 / 25 : ℝ) * x * t + (450 : ℝ) * t ^ 2 +
          (612 / 25 : ℝ) * x ^ 3 + (2112 / 25 : ℝ) * x ^ 2 * t + (90 : ℝ) * x * t ^ 2 +
          (30 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-248015592 / 390625 : ℝ) + (-154392 / 625 : ℝ) * x + (-30696 / 125 : ℝ) * t +
        (-15652 / 625 : ℝ) * x ^ 2 + (-30696 / 625 : ℝ) * x * t + (-15348 / 625 : ℝ) * t ^ 2) +
        √2 * (((1681501 / 3125 : ℝ) + (4219001 / 15625 : ℝ) * x + (4181501 / 15625 : ℝ) * t +
          (1232 / 25 : ℝ) * x ^ 2 + (2412 / 25 : ℝ) * x * t + (48 : ℝ) * t ^ 2 +
          (84 / 25 : ℝ) * x ^ 3 + (244 / 25 : ℝ) * x ^ 2 * t + (48 / 5 : ℝ) * x * t ^ 2 +
          (16 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-31867848581 / 25000000 : ℝ) + (-317708 / 625 : ℝ) * x + (-12701 / 25 : ℝ) * t +
        (-63627 / 1250 : ℝ) * x ^ 2 + (-12701 / 125 : ℝ) * x * t + (-12701 / 250 : ℝ) * t ^ 2) +
        √2 * (((59550731 / 50000 : ℝ) + (163250731 / 250000 : ℝ) * x + (163550731 / 250000 : ℝ) *
            t +
          (3104 / 25 : ℝ) * x ^ 2 + (6234 / 25 : ℝ) * x * t + (624 / 5 : ℝ) * t ^ 2 +
          (206 / 25 : ℝ) * x ^ 3 + (622 / 25 : ℝ) * x ^ 2 * t + (624 / 25 : ℝ) * x * t ^ 2 +
          (208 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((584942399645222679 / 312500000000000 : ℝ) +
        (2629576277418291429 / 1562500000000000 : ℝ) * x +
        (2760272657049910179 / 1562500000000000 : ℝ) * t +
        (553744540190301 / 1250000000000 : ℝ) * x ^ 2 +
        (1206468036925191 / 1250000000000 : ℝ) * x * t +
        (988593806133 / 2000000000 : ℝ) * t ^ 2 + (21637467504261 / 625000000000 : ℝ) * x ^ 3 +
        (4666904755821 / 39062500000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 10000000000 : ℝ) * x * t ^ 2 + (424264068711 / 10000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((39387678333871737 / 312500000000000 : ℝ) +
        (210676843385259237 / 1562500000000000 : ℝ) * x +
        (207653542526371737 / 1562500000000000 : ℝ) * t +
        (6976444430249 / 156250000000 : ℝ) * x ^ 2 +
        (54581077810911 / 625000000000 : ℝ) * x * t + (270784068711 / 6250000000 : ℝ) * t ^ 2 +
        (2969848480977 / 625000000000 : ℝ) * x ^ 3 +
        (8626702730457 / 625000000000 : ℝ) * x ^ 2 * t +
        (424264068711 / 31250000000 : ℝ) * x * t ^ 2 + (141421356237 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1119612643494638193863 / 625000000000000 : ℝ) +
      (26577138225097419 / 15625000000 : ℝ) * x + (5572401896721501 / 3125000000 : ℝ) * t +
      (20650626401474777 / 31250000000 : ℝ) * x ^ 2 +
      (22300237706521501 / 15625000000 : ℝ) * x * t +
      (23079230118721501 / 31250000000 : ℝ) * t ^ 2 + (21346180923 / 156250 : ℝ) * x ^ 3 +
      (178206096169 / 390625 : ℝ) * x ^ 2 * t + (378821461269 / 781250 : ℝ) * x * t ^ 2 +
      (12937414111 / 78125 : ℝ) * t ^ 3 + (25224563549 / 1562500 : ℝ) * x ^ 4 +
      (29081083424 / 390625 : ℝ) * x ^ 3 * t + (47607905823 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (33316814111 / 390625 : ℝ) * x * t ^ 3 + (33857414111 / 1562500 : ℝ) * t ^ 4 +
      (26192 / 25 : ℝ) * x ^ 5 + (3958384 / 625 : ℝ) * x ^ 4 * t +
      (1782096 / 125 : ℝ) * x ^ 3 * t ^ 2 + (9580288 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (4977552 / 625 : ℝ) * x * t ^ 4 + (200832 / 125 : ℝ) * t ^ 5 + (17944 / 625 : ℝ) * x ^ 6 +
      (140944 / 625 : ℝ) * x ^ 5 * t + (414472 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (611776 / 625 : ℝ) * x ^ 3 * t ^ 3 + (487664 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((761578936093284041 / 625000000000 : ℝ) +
        (3483736071890784041 / 3125000000000 : ℝ) * x +
        (3653753357722284041 / 3125000000000 : ℝ) * t + (12573223247119 / 31250000 : ℝ) * x ^ 2 +
        (27229653358111 / 31250000 : ℝ) * x * t + (14083443264887 / 31250000 : ℝ) * t ^ 2 +
        (2805255868881 / 39062500 : ℝ) * x ^ 3 + (18879064809391 / 78125000 : ℝ) * x ^ 2 * t +
        (40222245364887 / 156250000 : ℝ) * x * t ^ 2 + (13706014421629 / 156250000 : ℝ) * t ^ 3 +
        (19715132 / 3125 : ℝ) * x ^ 4 + (462638678 / 15625 : ℝ) * x ^ 3 * t +
        (763262112 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (534720014 / 15625 : ℝ) * x * t ^ 3 +
        (1081384 / 125 : ℝ) * t ^ 4 + (3346674 / 15625 : ℝ) * x ^ 5 +
        (4198606 / 3125 : ℝ) * x ^ 4 * t + (48097214 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (52078538 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (1081384 / 625 : ℝ) * x * t ^ 4 +
        (1081384 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1524780399853191 / 2500000000 : ℝ) + (3941711711153191 / 6250000000 :
          ℝ) * x +
      (4145756815853191 / 6250000000 : ℝ) * t + (16764221712053191 / 62500000000 : ℝ) * x ^ 2 +
      (18135272270453191 / 31250000000 : ℝ) * x * t +
      (18813662479853191 / 62500000000 : ℝ) * t ^ 2 + (94741473783 / 1562500 : ℝ) * x ^ 3 +
      (79127769844 / 390625 : ℝ) * x ^ 2 * t + (336740633913 / 1562500 : ℝ) * x * t ^ 2 +
      (5758976416 / 78125 : ℝ) * t ^ 3 + (12074466067 / 1562500 : ℝ) * x ^ 4 +
      (27829292483 / 781250 : ℝ) * x ^ 3 * t + (91125098147 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
      (15948676416 / 390625 : ℝ) * x * t ^ 3 + (4054744104 / 390625 : ℝ) * t ^ 4 +
      (13096 / 25 : ℝ) * x ^ 5 + (1979192 / 625 : ℝ) * x ^ 4 * t +
      (891048 / 125 : ℝ) * x ^ 3 * t ^ 2 + (4790144 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (2488776 / 625 : ℝ) * x * t ^ 4 + (100416 / 125 : ℝ) * t ^ 5 + (8972 / 625 : ℝ) * x ^ 6 +
      (70472 / 625 : ℝ) * x ^ 5 * t + (207236 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (305888 / 625 : ℝ) * x ^ 3 * t ^ 3 + (243832 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (100416 / 625 : ℝ) * x * t ^ 5 + (16736 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2128869162429230512359401121 / 31250000000000000000000 : ℝ) +
          (19434042219955515954306901121 / 156250000000000000000000 : ℝ) * x +
          (20260717231959160183358401121 / 156250000000000000000000 : ℝ) * t +
          (143470178128379246910839 / 1562500000000000000 : ℝ) * x ^ 2 +
          (304596516754815741126791 / 1562500000000000000 : ℝ) * x * t +
          (158111682425451938092447 / 1562500000000000000 : ℝ) * t ^ 2 +
          (68465716751619940285161 / 1953125000000000000 : ℝ) * x ^ 3 +
          (447109486765412910584471 / 3906250000000000000 : ℝ) * x ^ 2 * t +
          (944072367470035638192447 / 7812500000000000000 : ℝ) * x * t ^ 2 +
          (324579837037819829364149 / 7812500000000000000 : ℝ) * t ^ 3 +
          (282096500493600823 / 39062500000000 : ℝ) * x ^ 4 +
          (12724336101271156659 / 390625000000000 : ℝ) * x ^ 3 * t +
          (1288907191373121021 / 24414062500000 : ℝ) * x ^ 2 * t ^ 2 +
          (14411606714129413167 / 390625000000000 : ℝ) * x * t ^ 3 +
          (7370532562120413 / 781250000000 : ℝ) * t ^ 4 +
          (290927206008386897 / 390625000000000 : ℝ) * x ^ 5 +
          (346354861292748943 / 78125000000000 : ℝ) * x ^ 4 * t +
          (3868556691212669767 / 390625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (4146425631286944989 / 390625000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (21551525506620413 / 3906250000000 : ℝ) * x * t ^ 4 +
          (21821825506620413 / 19531250000000 : ℝ) * t ^ 5 + (17944 / 625 : ℝ) * x ^ 6 +
          (140944 / 625 : ℝ) * x ^ 5 * t + (414472 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (611776 / 625 : ℝ) * x ^ 3 * t ^ 3 + (487664 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-117554586927 / 781250 : ℝ) + (-1128115608 / 15625 : ℝ) * x +
        (-6607332 / 625 : ℝ) * x ^ 2 + (-11376 / 25 : ℝ) * x ^ 3) +
        √2 * (((41570535709 / 390625 : ℝ) + (800413806 / 15625 : ℝ) * x +
          (4744488 / 625 : ℝ) * x ^ 2 + (8532 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-9355303656 / 390625 : ℝ) + (-171381624 / 15625 : ℝ) * x +
        (-1050408 / 625 : ℝ) * x ^ 2 + (-2112 / 25 : ℝ) * x ^ 3) +
        √2 * (((6615489304 / 390625 : ℝ) + (121400618 / 15625 : ℝ) * x + (751472 / 625 : ℝ) * x ^
            2 +
          (1584 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-633954223229 / 12500000 : ℝ) + (-768113393 / 31250 : ℝ) * x +
        (-2424141 / 625 : ℝ) * x ^ 2 + (-4896 / 25 : ℝ) * x ^ 3) +
        √2 * (((224119153943 / 6250000 : ℝ) + (2178227779 / 125000 : ℝ) * x +
          (1739294 / 625 : ℝ) * x ^ 2 + (3672 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1232193115418367033 / 39062500000000000 : ℝ) +
        (192022597669504011 / 781250000000000 : ℝ) * x +
        (1279840951271457 / 7812500000000 : ℝ) * x ^ 2 +
        (17251752853521 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((5137992880898631 / 4882812500000000 : ℝ) +
        (15238822784977233 / 781250000000000 : ℝ) * x +
        (77086838383179 / 3906250000000 : ℝ) * x ^ 2 + (800714267463 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((322562737785677636438639 / 156250000000000 : ℝ) +
      (173407911449312320807 / 97656250000 : ℝ) * x +
      (4710825077454891309 / 7812500000 : ℝ) * x ^ 2 + (991411573090226 / 9765625 : ℝ) * x ^ 3 +
      (3323946566683 / 390625 : ℝ) * x ^ 4 + (894768768 / 3125 : ℝ) * x ^ 5 +
      (117504 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((57021574328416504284101 / 39062500000000 : ℝ) +
        (980942516919535491473 / 781250000000 : ℝ) * x +
        (832761440288842031 / 1953125000 : ℝ) * x ^ 2 +
        (2804107265977907 / 39062500 : ℝ) * x ^ 3 + (2350312697988 / 390625 : ℝ) * x ^ 4 +
        (632628144 / 3125 : ℝ) * x ^ 5 + (82944 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((20173020028050394025967 / 39062500000000 : ℝ) +
      (173693765749338365307 / 390625000000 : ℝ) * x +
      (472770943299474427 / 3125000000 : ℝ) * x ^ 2 + (499496207797913 / 19531250 : ℝ) * x ^ 3 +
      (844238708258 / 390625 : ℝ) * x ^ 4 + (230690592 / 3125 : ℝ) * x ^ 5 +
      (31104 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((34145677426082737159713981 / 1953125000000000000000000 : ℝ) +
          (54012585942762256227820713 / 39062500000000000000000 : ℝ) * x +
          (187314006994121220780311 / 97656250000000000000 : ℝ) * x ^ 2 +
          (1988322332298357683067 / 1953125000000000000 : ℝ) * x ^ 3 +
          (1280916930518268857 / 4882812500000000 : ℝ) * x ^ 4 +
          (304583787226179 / 9765625000000 : ℝ) * x ^ 5 + (9935072361 / 30517578125 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-141365604 / 3125 : ℝ) * X ^ 2 + (-178652193 / 6250 : ℝ) * X * Y +
      (-20178012 / 3125 : ℝ) * Y ^ 2 + (-381215604 / 15625 : ℝ) * x * X ^ 2 +
      (-488252193 / 31250 : ℝ) * x * X * Y + (-51378012 / 15625 : ℝ) * x * Y ^ 2 +
      (-105192 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-74016 / 25 : ℝ) * x ^ 2 * X * Y +
      (-15264 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-5688 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-4896 / 25 : ℝ) * x ^ 3 * X * Y + (-1056 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5405336103 / 1562500 : ℝ) + (-832368 / 625 : ℝ) * x + (-177624 / 125 : ℝ) * t +
        (-74874 / 625 : ℝ) * x ^ 2 + (-177624 / 625 : ℝ) * x * t + (-88812 / 625 : ℝ) * t ^ 2) +
        √2 * (((11780467 / 3125 : ℝ) + (31767967 / 15625 : ℝ) * x + (35217967 / 15625 : ℝ) * t +
          (8766 / 25 : ℝ) * x ^ 2 + (21396 / 25 : ℝ) * x * t + (450 : ℝ) * t ^ 2 +
          (474 / 25 : ℝ) * x ^ 3 + (1974 / 25 : ℝ) * x ^ 2 * t + (90 : ℝ) * x * t ^ 2 +
          (30 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-248015592 / 390625 : ℝ) + (-155912 / 625 : ℝ) * x + (-30696 / 125 : ℝ) * t +
        (-15956 / 625 : ℝ) * x ^ 2 + (-30696 / 625 : ℝ) * x * t + (-15348 / 625 : ℝ) * t ^ 2) +
        √2 * (((1681501 / 3125 : ℝ) + (4281501 / 15625 : ℝ) * x + (4181501 / 15625 : ℝ) * t +
          (1272 / 25 : ℝ) * x ^ 2 + (2432 / 25 : ℝ) * x * t + (48 : ℝ) * t ^ 2 +
          (88 / 25 : ℝ) * x ^ 3 + (248 / 25 : ℝ) * x ^ 2 * t + (48 / 5 : ℝ) * x * t ^ 2 +
          (16 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-31867848581 / 25000000 : ℝ) + (-318013 / 625 : ℝ) * x + (-12701 / 25 : ℝ) * t +
        (-63749 / 1250 : ℝ) * x ^ 2 + (-12701 / 125 : ℝ) * x * t + (-12701 / 250 : ℝ) * t ^ 2) +
        √2 * (((59550731 / 50000 : ℝ) + (162750731 / 250000 : ℝ) * x + (163550731 / 250000 : ℝ) *
            t +
          (3084 / 25 : ℝ) * x ^ 2 + (6224 / 25 : ℝ) * x * t + (624 / 5 : ℝ) * t ^ 2 +
          (204 / 25 : ℝ) * x ^ 3 + (124 / 5 : ℝ) * x ^ 2 * t + (624 / 25 : ℝ) * x * t ^ 2 +
          (208 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((584942399645222679 / 312500000000000 : ℝ) +
        (2411748978032260179 / 1562500000000000 : ℝ) * x +
        (2760272657049910179 / 1562500000000000 : ℝ) * t +
        (470101804386771 / 1250000000000 : ℝ) * x ^ 2 +
        (578838834511713 / 625000000000 : ℝ) * x * t + (988593806133 / 2000000000 : ℝ) * t ^ 2 +
        (33516861428169 / 1250000000000 : ℝ) * x ^ 3 +
        (139582878605919 / 1250000000000 : ℝ) * x ^ 2 * t +
        (1272792206133 / 10000000000 : ℝ) * x * t ^ 2 + (424264068711 / 10000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((39387678333871737 / 312500000000000 : ℝ) +
        (215715678150071737 / 1562500000000000 : ℝ) * x +
        (207653542526371737 / 1562500000000000 : ℝ) * t +
        (14507995641683 / 312500000000 : ℝ) * x ^ 2 + (1727755768503 / 19531250000 : ℝ) * x * t +
        (270784068711 / 6250000000 : ℝ) * t ^ 2 + (1555634918607 / 312500000000 : ℝ) * x ^ 3 +
        (4384062043347 / 312500000000 : ℝ) * x ^ 2 * t +
        (424264068711 / 31250000000 : ℝ) * x * t ^ 2 + (141421356237 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1119612643494638193863 / 625000000000000 : ℝ) +
      (24435686127580609 / 15625000000 : ℝ) * x + (5572401896721501 / 3125000000 : ℝ) * t +
      (17111616081668053 / 31250000000 : ℝ) * x ^ 2 +
      (21001917019521501 / 15625000000 : ℝ) * x * t +
      (23079230118721501 / 31250000000 : ℝ) * t ^ 2 + (38233867433 / 390625 : ℝ) * x ^ 3 +
      (155830639299 / 390625 : ℝ) * x ^ 2 * t + (181659928917 / 390625 : ℝ) * x * t ^ 2 +
      (12937414111 / 78125 : ℝ) * t ^ 3 + (14310254611 / 1562500 : ℝ) * x ^ 4 +
      (23020612737 / 390625 : ℝ) * x ^ 3 * t + (86633040959 / 781250 : ℝ) * x ^ 2 * t ^ 2 +
      (32415814111 / 390625 : ℝ) * x * t ^ 3 + (33857414111 / 1562500 : ℝ) * t ^ 4 +
      (232128 / 625 : ℝ) * x ^ 5 + (542784 / 125 : ℝ) * x ^ 4 * t +
      (7584128 / 625 : ℝ) * x ^ 3 * t ^ 2 + (9003648 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (4905472 / 625 : ℝ) * x * t ^ 4 + (200832 / 125 : ℝ) * t ^ 5 + (192 / 625 : ℝ) * x ^ 6 +
      (76608 / 625 : ℝ) * x ^ 5 * t + (64928 / 125 : ℝ) * x ^ 4 * t ^ 2 +
      (554112 / 625 : ℝ) * x ^ 3 * t ^ 3 + (473248 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((761578936093284041 / 625000000000 : ℝ) +
        (3200373928838284041 / 3125000000000 : ℝ) * x +
        (3653753357722284041 / 3125000000000 : ℝ) * t + (10406172474909 / 31250000 : ℝ) * x ^ 2 +
        (12833799036003 / 15625000 : ℝ) * x * t + (14083443264887 / 31250000 : ℝ) * t ^ 2 +
        (8037241289419 / 156250000 : ℝ) * x ^ 3 + (33171810132677 / 156250000 : ℝ) * x ^ 2 * t +
        (38729248864887 / 156250000 : ℝ) * x * t ^ 2 + (13706014421629 / 156250000 : ℝ) * t ^ 3 +
        (55909476 / 15625 : ℝ) * x ^ 4 + (371249704 / 15625 : ℝ) * x ^ 3 * t +
        (703542252 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (524766704 / 15625 : ℝ) * x * t ^ 3 +
        (1081384 / 125 : ℝ) * t ^ 4 + (229452 / 3125 : ℝ) * x ^ 5 +
        (14812292 / 15625 : ℝ) * x ^ 4 * t + (42125228 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (50087876 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (1081384 / 625 : ℝ) * x * t ^ 4 +
        (1081384 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1524780399853191 / 2500000000 : ℝ) + (3601636536653191 / 6250000000 :
          ℝ) * x +
      (4145756815853191 / 6250000000 : ℝ) * t + (13746320665053191 / 62500000000 : ℝ) * x ^ 2 +
      (17004621921453191 / 31250000000 : ℝ) * x * t +
      (18813662479853191 / 62500000000 : ℝ) * t ^ 2 + (16775929637 / 390625 : ℝ) * x ^ 3 +
      (68778393099 / 390625 : ℝ) * x ^ 2 * t + (80519345542 / 390625 : ℝ) * x * t ^ 2 +
      (5758976416 / 78125 : ℝ) * t ^ 3 + (3398857859 / 781250 : ℝ) * x ^ 4 +
      (10968246067 / 390625 : ℝ) * x ^ 3 * t + (41354998899 / 781250 : ℝ) * x ^ 2 * t ^ 2 +
      (15498176416 / 390625 : ℝ) * x * t ^ 3 + (4054744104 / 390625 : ℝ) * t ^ 4 +
      (116064 / 625 : ℝ) * x ^ 5 + (271392 / 125 : ℝ) * x ^ 4 * t +
      (3792064 / 625 : ℝ) * x ^ 3 * t ^ 2 + (4501824 / 625 : ℝ) * x ^ 2 * t ^ 3 +
      (2452736 / 625 : ℝ) * x * t ^ 4 + (100416 / 125 : ℝ) * t ^ 5 + (96 / 625 : ℝ) * x ^ 6 +
      (38304 / 625 : ℝ) * x ^ 5 * t + (32464 / 125 : ℝ) * x ^ 4 * t ^ 2 +
      (277056 / 625 : ℝ) * x ^ 3 * t ^ 3 + (236624 / 625 : ℝ) * x ^ 2 * t ^ 4 +
      (100416 / 625 : ℝ) * x * t ^ 5 + (16736 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((2128869162429230512359401121 / 31250000000000000000000 : ℝ) +
          (18056250533282775572554401121 / 156250000000000000000000 : ℝ) * x +
          (20260717231959160183358401121 / 156250000000000000000000 : ℝ) * t +
          (119753291759314747183829 / 1562500000000000000 : ℝ) * x ^ 2 +
          (142609218297334424681643 / 781250000000000000 : ℝ) * x * t +
          (158111682425451938092447 / 1562500000000000000 : ℝ) * t ^ 2 +
          (196358566879156570477139 / 7812500000000000000 : ℝ) * x ^ 3 +
          (771011597063693969205437 / 7812500000000000000 : ℝ) * x ^ 2 * t +
          (894627128064329221692447 / 7812500000000000000 : ℝ) * x * t ^ 2 +
          (324579837037819829364149 / 7812500000000000000 : ℝ) * t ^ 3 +
          (800432586065511089 / 195312500000000 : ℝ) * x ^ 4 +
          (2473738394085246653 / 97656250000000 : ℝ) * x ^ 3 * t +
          (9221272808677904003 / 195312500000000 : ℝ) * x ^ 2 * t ^ 2 +
          (1732813670492965639 / 48828125000000 : ℝ) * x * t ^ 3 +
          (7370532562120413 / 781250000000 : ℝ) * t ^ 4 +
          (10451823371059803 / 39062500000000 : ℝ) * x ^ 5 +
          (586253197045840313 / 195312500000000 : ℝ) * x ^ 4 * t +
          (1625364140550628467 / 195312500000000 : ℝ) * x ^ 3 * t ^ 2 +
          (1928203080624903689 / 195312500000000 : ℝ) * x ^ 2 * t ^ 3 +
          (21101025506620413 / 3906250000000 : ℝ) * x * t ^ 4 +
          (21821825506620413 / 19531250000000 : ℝ) * t ^ 5 + (192 / 625 : ℝ) * x ^ 6 +
          (76608 / 625 : ℝ) * x ^ 5 * t + (64928 / 125 : ℝ) * x ^ 4 * t ^ 2 +
          (554112 / 625 : ℝ) * x ^ 3 * t ^ 3 + (473248 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (200832 / 625 : ℝ) * x * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51 / 100) (51 / 50) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid6Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid6_OS_O1 hx ht,
      fun _ ht => mixedGrid6_OS_O4 hx ht, mixedGrid6_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid6_OElo_O1 hx ht,
      fun _ ht => mixedGrid6_OElo_O4 hx ht, mixedGrid6_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid6_OEhi_O1 hx ht,
      fun _ ht => mixedGrid6_OEhi_O4 hx ht, mixedGrid6_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid6_OOlo_O6 hx ht,
      fun _ ht => mixedGrid6_OOlo_O4 hx ht, mixedGrid6_OOlo_O3 hx, mixedGrid6_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid6_OOhi_O6 hx ht,
      fun _ ht => mixedGrid6_OOhi_O4 hx ht, mixedGrid6_OOhi_O3 hx, mixedGrid6_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid6_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51 / 100) (51 / 50) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid6Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid6_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid6_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid6_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid6_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid6_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid6_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid6_iso_sig :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (51 / 50 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000
          : ℝ) (-1) ((51 / 100) + 1) +
      (5151 / 5000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) 1 (51 / 100) +
      (51 / 50 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000
          : ℝ) (-1) ((51 / 100) + 1) +
      (5151 / 5000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2) =
      ((-2701702556947491 / 62500000000 : ℝ)) +
      √2 * (((382278566759199 / 12500000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-160672409770719 / 15625000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((28302232472648375774163 / 1250000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid6_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) (-1) ((51 / 100) + 3 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) (-1) ((51 / 100) +
      3 + t) =
      ((52545459 / 12500000 : ℝ) + (2457 / 1250 : ℝ) * t + (7 / 25 : ℝ) * t ^ 2) +
      √2 * ((0 : ℝ) -
        ((35925903 / 12500000 : ℝ) + (102353 / 125000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((86927986832583543 / 625000000000000000 : ℝ) +
      (5047549962485993 / 6250000000000000 : ℝ) * t + (7 / 25 : ℝ) * t ^ 2))
    (by ring) (by positivity)

theorem mixedGrid6_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ) 1 ((51 / 100) + 4 +
      t) =
      ((-51645700417 / 12500000 : ℝ) + (-11408947 / 6250 : ℝ) * t + (-25297 / 125 : ℝ) * t ^ 2) +
      √2 * (((45028211173 / 12500000 : ℝ) + (53814091 / 25000 : ℝ) * t + (281424 / 625 : ℝ) * t ^
          2 +
        (832 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1203380651311696636001 / 1250000000000000000 : ℝ) +
      (3046882933881335567 / 2500000000000000 : ℝ) * t +
      (1696928984852593 / 3906250000000 : ℝ) * t ^ 2 + (1838477631081 / 39062500000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid6_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) + 4 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1397388099 / 390625 : ℝ) + (-22291812 / 15625 : ℝ) * t + (-88812 / 625 : ℝ) *
      t ^ 2) +
        √2 * (((630817969 / 156250 : ℝ) + (7238294 / 3125 : ℝ) * t + (2259 / 5 : ℝ) * t ^ 2 +
          (30 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-49682841 / 78125 : ℝ) + (-3852348 / 15625 : ℝ) * t + (-15348 / 625 : ℝ) * t ^
      2) +
        √2 * (((209769736 / 390625 : ℝ) + (4191512 / 15625 : ℝ) * t + (6024 / 125 : ℝ) * t ^ 2 +
          (16 / 5 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-32102808797 / 25000000 : ℝ) + (-3187951 / 6250 : ℝ) * t + (-12701 / 250 : ℝ)
      * t ^ 2) +
        √2 * (((3018423341 / 2500000 : ℝ) + (164961619 / 250000 : ℝ) * t +
          (78312 / 625 : ℝ) * t ^ 2 + (208 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((33315608754649822653 / 15625000000000000 : ℝ) +
        (288906557161069839 / 156250000000000 : ℝ) * t +
        (248421243739383 / 500000000000 : ℝ) * t ^ 2 + (424264068711 / 10000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((603062507824680429 / 4882812500000000 : ℝ) +
        (25941813965457543 / 195312500000000 : ℝ) * t +
        (68120281246461 / 1562500000000 : ℝ) * t ^ 2 + (141421356237 / 31250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1279129675614813629231 / 625000000000000 : ℝ) +
      (1520556087781615311 / 781250000000 : ℝ) * t +
      (24389265154141213 / 31250000000 : ℝ) * t ^ 2 + (668176450321 / 3906250 : ℝ) * t ^ 3 +
      (1375919303 / 62500 : ℝ) * t ^ 4 + (25204416 / 15625 : ℝ) * t ^ 5 +
      (33472 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((216828118605204826051 / 156250000000000 : ℝ) +
        (3961982616686591657 / 3125000000000 : ℝ) * t +
        (3682352560066693 / 7812500000 : ℝ) * t ^ 2 + (13974012228181 / 156250000 : ℝ) * t ^ 3 +
        (135713692 / 15625 : ℝ) * t ^ 4 + (1081384 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((22196780308979314803 / 31250000000000 : ℝ) +
      (229222383458197609 / 312500000000 : ℝ) * t +
      (20035776348730519 / 62500000000 : ℝ) * t ^ 2 + (746149367644 / 9765625 : ℝ) * t ^ 3 +
      (4122315162 / 390625 : ℝ) * t ^ 4 + (12602208 / 15625 : ℝ) * t ^ 5 +
      (16736 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((657057643344176672429853121931 / 7812500000000000000000000 : ℝ) +
          (23956740034724121238682146817 / 156250000000000000000000 : ℝ) * t +
          (44484167831213620604209533 / 390625000000000000000 : ℝ) * t ^ 2 +
          (348241019944123328128461 / 7812500000000000000 : ℝ) * t ^ 3 +
          (1900646024036723663 / 195312500000000 : ℝ) * t ^ 4 +
          (21947345506620413 / 19531250000000 : ℝ) * t ^ 5 + (33472 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) + 4 + t)
      X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 /
          2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ)
          1 (51 / 100) +
      (51 / 50 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000
          : ℝ) (-1) ((51 / 100) + 1) +
      (5151 / 5000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5987360998857132813 / 164125000000000 : ℝ)) +
        √2 * (((529214842228825719 / 20515625000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-16753661762157 / 2051562500 : ℝ)) +
        √2 * (((2961665377497 / 512890625 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2066309821934661 / 131300000000 : ℝ)) +
        √2 * (((730548858938211 / 65650000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((670608000368726785702050557029670873139 / 5128906250000000000000000000000000000000
          : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((29464177821046696819485783535257 / 1269531250000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1082843921306320355162556628326351 / 10774806250000000000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((191421569928284194899839322637089 / 2693701562500000000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((67679940464631186182344880682183 / 2693701562500000000000000 : ℝ))) *
          hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((130030919957843712008859083220244147797459275139 /
            107748062500000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid6Alpha (51 / 100) (51 / 50) (-5049 /
          2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000 : ℝ)
          1 (51 / 100) +
      (51 / 50 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 / 10000
          : ℝ) (-1) ((51 / 100) + 1) +
      (5151 / 5000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid6Alpha (51 / 100) (51 / 50) (-12699 /
          10000 : ℝ) 1 ((51 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid6Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-19135930187574981 / 12625000000000 : ℝ) * X ^ 2 +
      (-12698333682399 / 1641250000 : ℝ) * X * Y + (-1032122089224 / 512890625 : ℝ) * Y ^ 2 +
      (-160672409770719 / 31250000000 : ℝ) * X ^ 2 * √2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid6_casimir_sigma : casimir3d (51 / 100) 0 = (-12699 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid6_casimir_eps : casimir3d (51 / 50) 0 = (-5049 / 2500 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid6_b2_eps : casimir3d_b2 (51 / 50) 0 = (5253 / 5252 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid6_b1_sigma : rpB1 (51 / 100) 0 ((51 / 50) - (51 / 100)) = (51 / 50 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid6_b2_sigma : rpB2Scalar (51 / 100) ((51 / 50) - (51 / 100)) = (5151 / 5000 : ℝ)
    := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid6_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid6Alpha (51 / 100) (51 / 50) := by
  unfold mixedSigmaLead
  rw [mixedGrid6_casimir_sigma, mixedGrid6_b1_sigma, mixedGrid6_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid6_iso_sig

theorem mixedGrid6_kappa_le : ((1 + √2) / 2) ≤ (4 * rhoCoord (1 / 2)) ^ (((51 / 100) : ℝ) - (51 /
    50)) :=
  mixedGrid_kappa_half (by norm_num)

theorem mixedGrid6_isolated_nonneg (S : MixedCorrelator3DSolution (51 / 100) (51 / 50)) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid6Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid6Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid6Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid6_kappa_le mixedGrid6_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid6_casimir_sigma, mixedGrid6_casimir_eps, mixedGrid6_b2_eps, mixedGrid6_b1_sigma,
        mixedGrid6_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid6_iso_core X Y
  · rw [mixedGrid6_casimir_eps]; exact mixedGrid6_iso_etail ht X Y
  · rw [mixedGrid6_casimir_sigma]; exact mixedGrid6_iso_sm ht
  · rw [mixedGrid6_casimir_sigma]; exact mixedGrid6_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(51/100, 51/50)``. -/
theorem mixedGrid6_excludes (S : MixedCorrelator3DSolution (51 / 100) (51 / 50)) : False :=
  S.exclusion mixedGrid6Alpha mixedGrid6Alpha_identity_pos (mixedGrid6_isolated_nonneg S)
    (fun i x y => mixedGrid6_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid6_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid6_excludes_exact (S : MixedCorrelator3DSolutionExact (51 / 100) (51 / 50)) :
    False :=
  mixedGrid6_excludes S.toSolution

end MixedGrid6

/-! ### Grid point 7: `(Δ_σ, Δ_ε) = (51815/100000, 51/50)` -/

section MixedGrid7

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(51815/100000, 51/50)``. -/
def mixedGrid7Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 943 / 1000, -191 / 1000]
  | ⟨1, _⟩ => ![1871 / 500, 91 / 500, 1 / 100]
  | ⟨2, _⟩ => ![2963 / 1000, 791 / 1000, -11 / 1000]
  | ⟨3, _⟩ => ![2973 / 1000, 159 / 200, -11 / 1000]
  | ⟨4, _⟩ => ![-407 / 500, -6 / 125, -2 / 25]

theorem mixedGrid7Alpha_identity :
    mixedPair mixedGrid7Alpha (mixedIdentityVec (51815 / 100000) (51 / 50)) = (8453356030167 /
        1000000000000000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid7Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid7Alpha_identity_pos : 0 < mixedPair mixedGrid7Alpha (mixedIdentityVec (51815 /
    100000) (51 / 50)) := by
  rw [mixedGrid7Alpha_identity]; norm_num

theorem mixedGrid7_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) =
      ((-189933307263981 / 80000000000000 : ℝ) + (-156867 / 156250 : ℝ) * x +
      (-306867 / 156250 : ℝ) * t + (-2289 / 312500 : ℝ) * x ^ 2 +
      (-102289 / 156250 : ℝ) * x * t + (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((193620440637 / 100000000000 : ℝ) + (179740146879 / 100000000000 : ℝ) * x +
        (179740146879 / 100000000000 : ℝ) * t + (72 / 125 : ℝ) * x ^ 2 +
        (144 / 125 : ℝ) * x * t + (72 / 125 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * x ^ 3 +
        (24 / 125 : ℝ) * x ^ 2 * t + (24 / 125 : ℝ) * x * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3640401902092463202969 / 10000000000000000000000 : ℝ) +
      (15379607341865762734323 / 10000000000000000000000 : ℝ) * x +
      (5779607341865762734323 / 10000000000000000000000 : ℝ) * t +
      (1261347206133 / 1562500000000 : ℝ) * x ^ 2 + (761347206133 / 781250000000 : ℝ) * x * t +
      (761347206133 / 1562500000000 : ℝ) * t ^ 2 + (141421356237 / 1562500000000 : ℝ) * x ^ 3 +
      (424264068711 / 1562500000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1562500000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-7833408047052771867 / 2000000000000000 : ℝ) + (-1949112291 / 1250000 : ℝ) * x +
      (-195198747 / 125000 : ℝ) * t + (-97120177 / 625000 : ℝ) * x ^ 2 +
      (-195198747 / 625000 : ℝ) * x * t + (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((14685729733029 / 4000000000 : ℝ) + (40184929733029 / 20000000000 : ℝ) * x +
        (40237729733029 / 20000000000 : ℝ) * t + (47734 / 125 : ℝ) * x ^ 2 +
        (95754 / 125 : ℝ) * x * t + (9582 / 25 : ℝ) * t ^ 2 + (3172 / 125 : ℝ) * x ^ 3 +
        (1912 / 25 : ℝ) * x ^ 2 * t + (9582 / 125 : ℝ) * x * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((510194206764442740651873 / 400000000000000000000 : ℝ) +
      (2564427597533507514051873 / 2000000000000000000000 : ℝ) * x +
      (2567294358742821114051873 / 2000000000000000000000 : ℝ) * t +
      (2404101739308479 / 6250000000000 : ℝ) * x ^ 2 +
      (4818842802558849 / 6250000000000 : ℝ) * x * t +
      (482350970731467 / 1250000000000 : ℝ) * t ^ 2 +
      (112147135495941 / 3125000000000 : ℝ) * x ^ 3 +
      (33799704140643 / 312500000000 : ℝ) * x ^ 2 * t +
      (677549717731467 / 6250000000000 : ℝ) * x * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) 1 (3 + x +
          0 + 2) =
      ((-156116506860048946803 / 1000000000000000 : ℝ) +
      (-189161241699087 / 2500000000 : ℝ) * x + (-3738121593 / 312500 : ℝ) * x ^ 2 +
      (-76128 / 125 : ℝ) * x ^ 3) +
      √2 * (((55195581553822115601 / 500000000000000 : ℝ) + (536524747533261 / 10000000000 : ℝ) *
          x +
        (1341475531 / 156250 : ℝ) * x ^ 2 + (57096 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-44057189199087 / 1000000000 : ℝ) + (-120554789199087 / 5000000000 : ℝ)
        * x +
      (-572808 / 125 : ℝ) * x ^ 2 + (-38064 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8658629016059188016353437 / 50000000000000000000000000 : ℝ) +
      (211560771232990887298857 / 1000000000000000000000 : ℝ) * x +
      (2807209302769736847 / 15625000000000000 : ℝ) * x ^ 2 +
      (57724219463469 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x +
      t) =
      ((-36333307263981 / 80000000000000 : ℝ) + (-156867 / 156250 : ℝ) * x +
      (-306867 / 156250 : ℝ) * t + (-2289 / 312500 : ℝ) * x ^ 2 +
      (-102289 / 156250 : ℝ) * x * t + (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((193620440637 / 100000000000 : ℝ) + (179740146879 / 100000000000 : ℝ) * x +
        (179740146879 / 100000000000 : ℝ) * t + (72 / 125 : ℝ) * x ^ 2 +
        (144 / 125 : ℝ) * x * t + (72 / 125 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * x ^ 3 +
        (24 / 125 : ℝ) * x ^ 2 * t + (24 / 125 : ℝ) * x * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((22840401902092463202969 / 10000000000000000000000 : ℝ) +
      (15379607341865762734323 / 10000000000000000000000 : ℝ) * x +
      (5779607341865762734323 / 10000000000000000000000 : ℝ) * t +
      (1261347206133 / 1562500000000 : ℝ) * x ^ 2 + (761347206133 / 781250000000 : ℝ) * x * t +
      (761347206133 / 1562500000000 : ℝ) * t ^ 2 + (141421356237 / 1562500000000 : ℝ) * x ^ 3 +
      (424264068711 / 1562500000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1562500000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 +
      t) =
      ((-7824207474252771867 / 2000000000000000 : ℝ) + (-1949112291 / 1250000 : ℝ) * x +
      (-195198747 / 125000 : ℝ) * t + (-97120177 / 625000 : ℝ) * x ^ 2 +
      (-195198747 / 625000 : ℝ) * x * t + (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((14664609733029 / 4000000000 : ℝ) + (40163809733029 / 20000000000 : ℝ) * x +
        (40216609733029 / 20000000000 : ℝ) * t + (47734 / 125 : ℝ) * x ^ 2 +
        (95754 / 125 : ℝ) * x * t + (9582 / 25 : ℝ) * t ^ 2 + (3172 / 125 : ℝ) * x ^ 3 +
        (1912 / 25 : ℝ) * x ^ 2 * t + (9582 / 125 : ℝ) * x * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((509047502280717300651873 / 400000000000000000000 : ℝ) +
      (2561440778489782074051873 / 2000000000000000000000 : ℝ) * x +
      (2564307539699095674051873 / 2000000000000000000000 : ℝ) * t +
      (2404101739308479 / 6250000000000 : ℝ) * x ^ 2 +
      (4818842802558849 / 6250000000000 : ℝ) * x * t +
      (482350970731467 / 1250000000000 : ℝ) * t ^ 2 +
      (112147135495941 / 3125000000000 : ℝ) * x ^ 3 +
      (33799704140643 / 312500000000 : ℝ) * x ^ 2 * t +
      (677549717731467 / 6250000000000 : ℝ) * x * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^
          2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) =
      ((-155906981704848946803 / 1000000000000000 : ℝ) +
      (-189097881699087 / 2500000000 : ℝ) * x + (-3738121593 / 312500 : ℝ) * x ^ 2 +
      (-76128 / 125 : ℝ) * x ^ 3) +
      √2 * (((55121515835422115601 / 500000000000000 : ℝ) + (536334667533261 / 10000000000 : ℝ) *
          x +
        (1341475531 / 156250 : ℝ) * x ^ 2 + (57096 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-43993829199087 / 1000000000 : ℝ) + (-120491429199087 / 5000000000 : ℝ)
        * x +
      (-572808 / 125 : ℝ) * x ^ 2 + (-38064 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((10442042220333527216353437 / 50000000000000000000000000 : ℝ) +
      (210023399839461927298857 / 1000000000000000000000 : ℝ) * x +
      (2807209302769736847 / 15625000000000000 : ℝ) * x ^ 2 +
      (57724219463469 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 +
      x + t) =
      ((-36333307263981 / 80000000000000 : ℝ) + (93133 / 156250 : ℝ) * x +
      (-306867 / 156250 : ℝ) * t + (97711 / 312500 : ℝ) * x ^ 2 +
      (-102289 / 156250 : ℝ) * x * t + (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((193620440637 / 100000000000 : ℝ) + (179740146879 / 100000000000 : ℝ) * x +
        (179740146879 / 100000000000 : ℝ) * t + (72 / 125 : ℝ) * x ^ 2 +
        (144 / 125 : ℝ) * x * t + (72 / 125 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * x ^ 3 +
        (24 / 125 : ℝ) * x ^ 2 * t + (24 / 125 : ℝ) * x * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((22840401902092463202969 / 10000000000000000000000 : ℝ) +
      (31379607341865762734323 / 10000000000000000000000 : ℝ) * x +
      (5779607341865762734323 / 10000000000000000000000 : ℝ) * t +
      (1761347206133 / 1562500000000 : ℝ) * x ^ 2 + (761347206133 / 781250000000 : ℝ) * x * t +
      (761347206133 / 1562500000000 : ℝ) * t ^ 2 + (141421356237 / 1562500000000 : ℝ) * x ^ 3 +
      (424264068711 / 1562500000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1562500000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x +
      2 + t) =
      ((-7824207474252771867 / 2000000000000000 : ℝ) + (-972160163 / 625000 : ℝ) * x +
      (-195198747 / 125000 : ℝ) * t + (-193281961 / 1250000 : ℝ) * x ^ 2 +
      (-195198747 / 625000 : ℝ) * x * t + (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((14664609733029 / 4000000000 : ℝ) + (40075809733029 / 20000000000 : ℝ) * x +
        (40216609733029 / 20000000000 : ℝ) * t + (47514 / 125 : ℝ) * x ^ 2 +
        (95644 / 125 : ℝ) * x * t + (9582 / 25 : ℝ) * t ^ 2 + (126 / 5 : ℝ) * x ^ 3 +
        (9538 / 125 : ℝ) * x ^ 2 * t + (9582 / 125 : ℝ) * x * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((509047502280717300651873 / 400000000000000000000 : ℝ) +
      (2556662843140926074051873 / 2000000000000000000000 : ℝ) * x +
      (2564307539699095674051873 / 2000000000000000000000 : ℝ) * t +
      (2393337355122409 / 6250000000000 : ℝ) * x ^ 2 +
      (2405532313982907 / 3125000000000 : ℝ) * x * t +
      (482350970731467 / 1250000000000 : ℝ) * t ^ 2 +
      (8909545442931 / 250000000000 : ℝ) * x ^ 3 +
      (674438447894253 / 6250000000000 : ℝ) * x ^ 2 * t +
      (677549717731467 / 6250000000000 : ℝ) * x * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x
          ^ 2) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x +
      0) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) =
      ((-155906981704848946803 / 1000000000000000 : ℝ) +
      (-188661370959087 / 2500000000 : ℝ) * x + (-7441217649 / 625000 : ℝ) * x ^ 2 +
      (-3024 / 5 : ℝ) * x ^ 3) +
      √2 * (((55121515835422115601 / 500000000000000 : ℝ) + (535100238893261 / 10000000000 : ℝ) *
          x +
        (2670285883 / 312500 : ℝ) * x ^ 2 + (2268 / 5 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-43993829199087 / 1000000000 : ℝ) + (-120227429199087 / 5000000000 : ℝ)
        * x +
      (-570168 / 125 : ℝ) * x ^ 2 + (-1512 / 5 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((10442042220333527216353437 / 50000000000000000000000000 : ℝ) +
      (210053123392866499618857 / 1000000000000000000000 : ℝ) * x +
      (5574568664375102271 / 31250000000000000 : ℝ) * x ^ 2 +
      (4585908986379 / 125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-373235195263981 / 80000000000000 : ℝ) + (-179578 / 78125 : ℝ) * x +
      (-204578 / 78125 : ℝ) * t + (-2289 / 312500 : ℝ) * x ^ 2 + (-102289 / 156250 : ℝ) * x * t +
      (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((109340146879 / 25000000000 : ℝ) + (314140146879 / 100000000000 : ℝ) * x +
        (314140146879 / 100000000000 : ℝ) * t + (96 / 125 : ℝ) * x ^ 2 +
        (192 / 125 : ℝ) * x * t + (96 / 125 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * x ^ 3 +
        (24 / 125 : ℝ) * x ^ 2 * t + (24 / 125 : ℝ) * x * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3799432010781556484323 / 2500000000000000000000 : ℝ) +
      (21440141620118562734323 / 10000000000000000000000 : ℝ) * x +
      (18240141620118562734323 / 10000000000000000000000 : ℝ) * t +
      (421402818711 / 390625000000 : ℝ) * x ^ 2 + (296402818711 / 195312500000 : ℝ) * x * t +
      (296402818711 / 390625000000 : ℝ) * t ^ 2 + (141421356237 / 1562500000000 : ℝ) * x ^ 3 +
      (424264068711 / 1562500000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1562500000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-5022546090252771867 / 2000000000000000 : ℝ) + (-1560631583 / 1250000 : ℝ) * x +
      (-195198747 / 156250 : ℝ) * t + (-97120177 / 625000 : ℝ) * x ^ 2 +
      (-195198747 / 625000 : ℝ) * x * t + (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((10086369733029 / 5000000000 : ℝ) + (26425569733029 / 20000000000 : ℝ) * x +
        (26439649733029 / 20000000000 : ℝ) * t + (38218 / 125 : ℝ) * x ^ 2 +
        (76634 / 125 : ℝ) * x * t + (38328 / 125 : ℝ) * t ^ 2 + (3172 / 125 : ℝ) * x ^ 3 +
        (1912 / 25 : ℝ) * x ^ 2 * t + (9582 / 125 : ℝ) * x * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((170791564589595827301873 / 500000000000000000000 : ℝ) +
      (1240129378180379194051873 / 2000000000000000000000 : ℝ) * x +
      (1240587162076196154051873 / 2000000000000000000000 : ℝ) * t +
      (1731218926332833 / 6250000000000 : ℝ) * x ^ 2 +
      (3466854636933129 / 6250000000000 : ℝ) * x * t +
      (433551283981467 / 1562500000000 : ℝ) * t ^ 2 +
      (112147135495941 / 3125000000000 : ℝ) * x ^ 3 +
      (33799704140643 / 312500000000 : ℝ) * x ^ 2 * t +
      (677549717731467 / 6250000000000 : ℝ) * x * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 +
          x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) 1 (2 + x + 1
          + 2) =
      ((-156116506860048946803 / 1000000000000000 : ℝ) +
      (-189335845995087 / 2500000000 : ℝ) * x + (-3740761593 / 312500 : ℝ) * x ^ 2 +
      (-76128 / 125 : ℝ) * x ^ 3) +
      √2 * (((55195581553822115601 / 500000000000000 : ℝ) + (537018518989261 / 10000000000 : ℝ) *
          x +
        (1342465531 / 156250 : ℝ) * x ^ 2 + (57096 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-44057189199087 / 1000000000 : ℝ) + (-120660389199087 / 5000000000 : ℝ)
        * x +
      (-573336 / 125 : ℝ) * x ^ 2 + (-38064 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8658629016059188016353437 / 50000000000000000000000000 : ℝ) +
      (211548881811629058370857 / 1000000000000000000000 : ℝ) * x +
      (2815216445444366847 / 15625000000000000 : ℝ) * x ^ 2 +
      (57724219463469 / 1562500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (x + x ^ 2) (-1) (2 + x
          + 2) =
      ((-7400662493529429 / 40000000000000 : ℝ) + (-1443238840637 / 12500000000 : ℝ) * x +
      (-2900601 / 156250 : ℝ) * x ^ 2 + (-192 / 125 : ℝ) * x ^ 3) +
      √2 * (((2619747642097943 / 20000000000000 : ℝ) + (4091220361911 / 50000000000 : ℝ) * x +
        (1056867 / 78125 : ℝ) * x ^ 2 + (144 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-328020440637 / 6250000000 : ℝ) + (-942420440637 / 25000000000 : ℝ) * x +
      (-1152 / 125 : ℝ) * x ^ 2 + (-96 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((455139867702525047920491 / 2000000000000000000000000 : ℝ) +
      (1290395991083597088907 / 5000000000000000000000 : ℝ) * x +
      (4433514502129479 / 7812500000000000 : ℝ) * x ^ 2 +
      (72792206133 / 781250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x +
      2 + t) =
      ((-373235195263981 / 80000000000000 : ℝ) + (-104578 / 78125 : ℝ) * x +
      (-204578 / 78125 : ℝ) * t + (97711 / 312500 : ℝ) * x ^ 2 + (-102289 / 156250 : ℝ) * x * t +
      (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((109340146879 / 25000000000 : ℝ) + (314140146879 / 100000000000 : ℝ) * x +
        (314140146879 / 100000000000 : ℝ) * t + (96 / 125 : ℝ) * x ^ 2 +
        (192 / 125 : ℝ) * x * t + (96 / 125 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * x ^ 3 +
        (24 / 125 : ℝ) * x ^ 2 * t + (24 / 125 : ℝ) * x * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3799432010781556484323 / 2500000000000000000000 : ℝ) +
      (31040141620118562734323 / 10000000000000000000000 : ℝ) * x +
      (18240141620118562734323 / 10000000000000000000000 : ℝ) * t +
      (546402818711 / 390625000000 : ℝ) * x ^ 2 + (296402818711 / 195312500000 : ℝ) * x * t +
      (296402818711 / 390625000000 : ℝ) * t ^ 2 + (141421356237 / 1562500000000 : ℝ) * x ^ 3 +
      (424264068711 / 1562500000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 1562500000000 : ℝ) * x * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 +
      t) =
      ((-5022546090252771867 / 2000000000000000 : ℝ) + (-389439101 / 312500 : ℝ) * x +
      (-195198747 / 156250 : ℝ) * t + (-193281961 / 1250000 : ℝ) * x ^ 2 +
      (-195198747 / 625000 : ℝ) * x * t + (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((10086369733029 / 5000000000 : ℝ) + (26383329733029 / 20000000000 : ℝ) * x +
        (26439649733029 / 20000000000 : ℝ) * t + (38064 / 125 : ℝ) * x ^ 2 +
        (76568 / 125 : ℝ) * x * t + (38328 / 125 : ℝ) * t ^ 2 + (126 / 5 : ℝ) * x ^ 3 +
        (9538 / 125 : ℝ) * x ^ 2 * t + (9582 / 125 : ℝ) * x * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((170791564589595827301873 / 500000000000000000000 : ℝ) +
      (1238756026492928314051873 / 2000000000000000000000 : ℝ) * x +
      (1240587162076196154051873 / 2000000000000000000000 : ℝ) * t +
      (215640180862823 / 781250000000 : ℝ) * x ^ 2 +
      (865546933044327 / 1562500000000 : ℝ) * x * t +
      (433551283981467 / 1562500000000 : ℝ) * t ^ 2 +
      (8909545442931 / 250000000000 : ℝ) * x ^ 3 +
      (674438447894253 / 6250000000000 : ℝ) * x ^ 2 * t +
      (677549717731467 / 6250000000000 : ℝ) * x * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^
          2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) =
      ((-156116506860048946803 / 1000000000000000 : ℝ) +
      (-189073939551087 / 2500000000 : ℝ) * x + (-7451777649 / 625000 : ℝ) * x ^ 2 +
      (-3024 / 5 : ℝ) * x ^ 3) +
      √2 * (((55195581553822115601 / 500000000000000 : ℝ) + (536277861805261 / 10000000000 : ℝ) *
          x +
        (2674245883 / 312500 : ℝ) * x ^ 2 + (2268 / 5 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-44057189199087 / 1000000000 : ℝ) + (-120501989199087 / 5000000000 : ℝ)
        * x +
      (-571224 / 125 : ℝ) * x ^ 2 + (-1512 / 5 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8658629016059188016353437 / 50000000000000000000000000 : ℝ) +
      (211566715943671801762857 / 1000000000000000000000 : ℝ) * x +
      (5606597235073622271 / 31250000000000000 : ℝ) * x ^ 2 +
      (4585908986379 / 125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^
          2) (-1) (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) =
      ((-7400662493529429 / 40000000000000 : ℝ) + (-1227238840637 / 12500000000 : ℝ) * x +
      (-2000601 / 156250 : ℝ) * x ^ 2 + (-192 / 125 : ℝ) * x ^ 3) +
      √2 * (((2619747642097943 / 20000000000000 : ℝ) + (3515220361911 / 50000000000 : ℝ) * x +
        (756867 / 78125 : ℝ) * x ^ 2 + (144 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-328020440637 / 6250000000 : ℝ) + (-942420440637 / 25000000000 : ℝ) * x +
      (-1152 / 125 : ℝ) * x ^ 2 + (-96 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((455139867702525047920491 / 2000000000000000000000000 : ℝ) +
      (6231694798571597088907 / 5000000000000000000000 : ℝ) * x +
      (7007107631029479 / 7812500000000000 : ℝ) * x ^ 2 +
      (72792206133 / 781250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x)
          * x) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-63314811352549194447 / 625000000000000 : ℝ) +
        (-100991762659317 / 1953125000 : ℝ) * x + (-26339513689 / 3125000 : ℝ) * x ^ 2 +
        (-271584 / 625 : ℝ) * x ^ 3) +
        √2 * (((5598338912242447839 / 78125000000000 : ℝ) +
          (2294258566679107 / 62500000000 : ℝ) * x + (2364795468 / 390625 : ℝ) * x ^ 2 +
          (201802 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-490698958173 / 19531250 : ℝ) + (-4448484474 / 390625 : ℝ) * x +
        (-26729969 / 15625 : ℝ) * x ^ 2 + (-52416 / 625 : ℝ) * x ^ 3) +
        √2 * (((693964652241 / 39062500 : ℝ) + (12599370263 / 1562500 : ℝ) * x +
          (19079874 / 15625 : ℝ) * x ^ 2 + (38948 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-93855761366323363311 / 2000000000000000 : ℝ) +
        (-142110470071767 / 6250000000 : ℝ) * x + (-8989989757 / 2500000 : ℝ) * x ^ 2 +
        (-22896 / 125 : ℝ) * x ^ 3) +
        √2 * (((8296018938543141657 / 250000000000000 : ℝ) +
          (1611615053894591 / 100000000000 : ℝ) * x + (804619809 / 312500 : ℝ) * x ^ 2 +
          (17013 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((289539736833365764609821843 / 7812500000000000000000000 : ℝ) +
        (1283517548300609112040359 / 6250000000000000000000 : ℝ) * x +
        (1297165298792783479 / 9765625000000000 : ℝ) * x ^ 2 +
        (690356265669537 / 31250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1630665860281377117 / 3906250000000000000 : ℝ) +
        (2426240725587380331 / 156250000000000000 : ℝ) * x +
        (12652378955537069 / 781250000000000 : ℝ) * x ^ 2 +
        (66619745679669 / 15625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((2746586670509762220854827973507713434207 / 4000000000000000000000000000000 : ℝ) +
      (124887647811219581573812896725493 / 195312500000000000000000 : ℝ) * x +
      (1201437335565671714108678110873 / 5000000000000000000000 : ℝ) * x ^ 2 +
      (285479706057998647367511 / 6103515625000000 : ℝ) * x ^ 3 +
      (777739372080553146329 / 156250000000000 : ℝ) * x ^ 4 +
      (66946431815856 / 244140625 : ℝ) * x ^ 5 + (2377136686 / 390625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((121383126396779871510648368004099413673 / 250000000000000000000000000000 : ℝ) +
        (45214122778199175353170645283806767 / 100000000000000000000000000 : ℝ) * x +
        (53096355168248158218120292947 / 312500000000000000000 : ℝ) * x ^ 2 +
        (51676644725675312603095817 / 1562500000000000000 : ℝ) * x ^ 3 +
        (34369393419117608031 / 9765625000000 : ℝ) * x ^ 4 +
        (757190125382127 / 3906250000 : ℝ) * x ^ 5 + (1678824864 / 390625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((10741879770418858347525639891866814351 /
          62500000000000000000000000000 : ℝ) +
      (2004578643798197555213966604039513 / 12500000000000000000000000 : ℝ) * x +
      (604391523763700089480553688703 / 10000000000000000000000 : ℝ) * x ^ 2 +
      (1154133062047749577785669 / 97656250000000000 : ℝ) * x ^ 3 +
      (197990586285670730269 / 156250000000000 : ℝ) * x ^ 4 +
      (34501024159803 / 488281250 : ℝ) * x ^ 5 + (623730071 / 390625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((165622413167683702386281072369188744478913 /
            12500000000000000000000000000000000000000 : ℝ) +
          (2501765033369420322511429835095668968727 / 5000000000000000000000000000000000000 : ℝ)
              * x +
          (12394048626501713530468680822073307 / 15625000000000000000000000000000 : ℝ) * x ^ 2 +
          (49646075236601921928481197671777 / 78125000000000000000000000000 : ℝ) * x ^ 3 +
          (152422547226539792874626311 / 488281250000000000000000 : ℝ) * x ^ 4 +
          (15718221903965827420887 / 195312500000000000000 : ℝ) * x ^ 5 +
          (4562178860064037 / 610351562500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-47894137533009 / 1562500000 : ℝ) * X ^ 2 + (-33142806572517 /
        1250000000 : ℝ) * X * Y +
      (-529288362 / 78125 : ℝ) * Y ^ 2 + (-138780637533009 / 7812500000 : ℝ) * x * X ^ 2 +
      (-90660006572517 / 6250000000 : ℝ) * x * X * Y + (-1332538362 / 390625 : ℝ) * x * Y ^ 2 +
      (-2133144 / 625 : ℝ) * x ^ 2 * X ^ 2 + (-1722744 / 625 : ℝ) * x ^ 2 * X * Y +
      (-77616 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-135792 / 625 : ℝ) * x ^ 3 * X ^ 2 +
      (-22896 / 125 : ℝ) * x ^ 3 * X * Y + (-26208 / 625 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-240929783384504621 / 125000000000000 : ℝ) + (-963313871 / 1250000 : ℝ) * x +
        (-97498187 / 125000 : ℝ) * t + (-46804427 / 625000 : ℝ) * x ^ 2 +
        (-97498187 / 625000 : ℝ) * x * t + (-97498187 / 1250000 : ℝ) * t ^ 2) +
        √2 * (((5321570837001 / 2500000000 : ℝ) + (15420070837001 / 12500000000 : ℝ) * x +
          (15706570837001 / 12500000000 : ℝ) * t + (29627 / 125 : ℝ) * x ^ 2 +
          (61737 / 125 : ℝ) * x * t + (6231 / 25 : ℝ) * t ^ 2 + (1886 / 125 : ℝ) * x ^ 3 +
          (1208 / 25 : ℝ) * x ^ 2 * t + (6231 / 125 : ℝ) * x * t ^ 2 + (2077 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2175939039 / 3906250 : ℝ) + (-27174 / 125 : ℝ) * x + (-135414 / 625 : ℝ) * t +
        (-68467 / 3125 : ℝ) * x ^ 2 + (-135414 / 3125 : ℝ) * x * t + (-67707 / 3125 : ℝ) * t ^ 2) +
        √2 * (((29404909 / 62500 : ℝ) + (74029909 / 312500 : ℝ) * x + (73654909 / 312500 : ℝ) * t +
          (1078 / 25 : ℝ) * x ^ 2 + (426 / 5 : ℝ) * x * t + (1062 / 25 : ℝ) * t ^ 2 +
          (364 / 125 : ℝ) * x ^ 3 + (1072 / 125 : ℝ) * x ^ 2 * t + (1062 / 125 : ℝ) * x * t ^ 2 +
          (354 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-393282331116786573 / 400000000000000 : ℝ) + (-1960003851 / 5000000 : ℝ) * x +
        (-195927903 / 500000 : ℝ) * t + (-19616951 / 500000 : ℝ) * x ^ 2 +
        (-195927903 / 2500000 : ℝ) * x * t + (-195927903 / 5000000 : ℝ) * t ^ 2) +
        √2 * (((3682534063613 / 4000000000 : ℝ) + (10073334063613 / 20000000000 : ℝ) * x +
          (10086534063613 / 20000000000 : ℝ) * t + (23927 / 250 : ℝ) * x ^ 2 +
          (47997 / 250 : ℝ) * x * t + (4803 / 50 : ℝ) * t ^ 2 + (159 / 25 : ℝ) * x ^ 3 +
          (2396 / 125 : ℝ) * x ^ 2 * t + (4803 / 250 : ℝ) * x * t ^ 2 + (1601 / 250 : ℝ) * t ^
              3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((270724198310939439725237 / 250000000000000000000 : ℝ) +
        (1217413460039293181725237 / 1250000000000000000000 : ℝ) * x +
        (1246262679601193681725237 / 1250000000000000000000 : ℝ) * t +
        (3253801981233599 / 12500000000000 : ℝ) * x ^ 2 +
        (6780966530003669 / 12500000000000 : ℝ) * x * t +
        (686200096712747 / 2500000000000 : ℝ) * t ^ 2 +
        (133360338931491 / 6250000000000 : ℝ) * x ^ 3 +
        (21354624791787 / 312500000000 : ℝ) * x ^ 2 * t +
        (881196470712747 / 12500000000000 : ℝ) * x * t ^ 2 +
        (293732156904249 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((676979648405567433 / 6250000000000000 : ℝ) +
        (3675910132881692433 / 31250000000000000 : ℝ) * x +
        (3645677124292817433 / 31250000000000000 : ℝ) * t +
        (48839311011743 / 1250000000000 : ℝ) * x ^ 2 +
        (19289628878481 / 250000000000 : ℝ) * x * t +
        (48011940161847 / 1250000000000 : ℝ) * t ^ 2 +
        (12869343417567 / 3125000000000 : ℝ) * x ^ 3 +
        (9475230867879 / 781250000000 : ℝ) * x ^ 2 * t +
        (75094740161847 / 6250000000000 : ℝ) * x * t ^ 2 +
        (25031580053949 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((66365288001136320028245198448835671 / 160000000000000000000000000000 : ℝ) +
      (391984608063970597936954927 / 1000000000000000000000 : ℝ) * x +
      (320383282637703684483227 / 781250000000000000 : ℝ) * t +
      (30384261026512582434665569 / 200000000000000000000 : ℝ) * x ^ 2 +
      (1276829524825514300108227 / 3906250000000000000 : ℝ) * x * t +
      (1319132901508305528233227 / 7812500000000000000 : ℝ) * t ^ 2 +
      (19650556571807937 / 625000000000 : ℝ) * x ^ 3 +
      (651601357621907037 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1380401273577284577 / 12500000000000 : ℝ) * x * t ^ 2 +
      (47073227803859259 / 1250000000000 : ℝ) * t ^ 3 +
      (23384098038802337 / 6250000000000 : ℝ) * x ^ 4 +
      (13305286503045191 / 781250000000 : ℝ) * x ^ 3 * t +
      (173168367816040023 / 6250000000000 : ℝ) * x ^ 2 * t ^ 2 +
      (120813579803859259 / 6250000000000 : ℝ) * x * t ^ 3 +
      (122639427803859259 / 25000000000000 : ℝ) * t ^ 4 + (3855606 / 15625 : ℝ) * x ^ 5 +
      (4554882 / 3125 : ℝ) * x ^ 4 * t + (50717361 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
      (54240186 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (28109094 / 15625 : ℝ) * x * t ^ 4 +
      (1133493 / 3125 : ℝ) * t ^ 5 + (108958 / 15625 : ℝ) * x ^ 6 +
      (821424 / 15625 : ℝ) * x ^ 5 * t + (474678 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
      (3474002 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5515311 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 15625 : ℝ) * x * t ^ 5 + (377831 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((225764671690536692048360285351 / 800000000000000000000000 : ℝ) +
        (1027589791315903931976360285351 / 4000000000000000000000000 : ℝ) * x +
        (1076638244639300878915560285351 / 4000000000000000000000000 : ℝ) * t +
        (288848429869776211739 / 3125000000000000 : ℝ) * x ^ 2 +
        (2498334112365809758539 / 12500000000000000 : ℝ) * x * t +
        (322875399882366606297 / 3125000000000000 : ℝ) * t ^ 2 +
        (1029875222381250322001 / 62500000000000000 : ℝ) * x ^ 3 +
        (3457036514914227938793 / 62500000000000000 : ℝ) * x ^ 2 * t +
        (919879754732616606297 / 15625000000000000 : ℝ) * x * t ^ 2 +
        (313378310331622202099 / 15625000000000000 : ℝ) * t ^ 3 +
        (226549838489 / 156250000 : ℝ) * x ^ 4 + (1058396443821 / 156250000 : ℝ) * x ^ 3 * t +
        (3487501973211 / 312500000 : ℝ) * x ^ 2 * t ^ 2 +
        (2442031222767 / 312500000 : ℝ) * x * t ^ 3 + (49380762489 / 25000000 : ℝ) * t ^ 4 +
        (7747747431 / 156250000 : ℝ) * x ^ 5 + (48126209359 / 156250000 : ℝ) * x ^ 4 * t +
        (109948455381 / 156250000 : ℝ) * x ^ 3 * t ^ 2 +
        (59475377971 / 78125000 : ℝ) * x ^ 2 * t ^ 3 +
        (49380762489 / 125000000 : ℝ) * x * t ^ 4 + (49380762489 / 625000000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((2462526225114512831267831 / 16000000000000000000 : ℝ) +
      (6290520824825237231267831 / 40000000000000000000 : ℝ) * x +
      (6571071944254326431267831 / 40000000000000000000 : ℝ) * t +
      (26251660905000260031267831 / 400000000000000000000 : ℝ) * x ^ 2 +
      (28124278981955402431267831 / 200000000000000000000 : ℝ) * x * t +
      (29050550820813580831267831 / 400000000000000000000 : ℝ) * t ^ 2 +
      (7258985840376787 / 500000000000 : ℝ) * x ^ 3 +
      (29945746148677337 / 625000000000 : ℝ) * x ^ 2 * t +
      (126654077988524481 / 2500000000000 : ℝ) * x * t ^ 2 +
      (10803147148924767 / 625000000000 : ℝ) * t ^ 3 +
      (11375064675651781 / 6250000000000 : ℝ) * x ^ 4 +
      (51617273500228329 / 6250000000000 : ℝ) * x ^ 3 * t +
      (167703856095927397 / 12500000000000 : ℝ) * x ^ 2 * t ^ 2 +
      (29238235148924767 / 3125000000000 : ℝ) * x * t ^ 3 +
      (29694697148924767 / 12500000000000 : ℝ) * t ^ 4 + (1927803 / 15625 : ℝ) * x ^ 5 +
      (2277441 / 3125 : ℝ) * x ^ 4 * t + (50717361 / 31250 : ℝ) * x ^ 3 * t ^ 2 +
      (27120093 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (14054547 / 15625 : ℝ) * x * t ^ 4 +
      (1133493 / 6250 : ℝ) * t ^ 5 + (54479 / 15625 : ℝ) * x ^ 6 +
      (410712 / 15625 : ℝ) * x ^ 5 * t + (237339 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
      (1737001 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5515311 / 62500 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 31250 : ℝ) * x * t ^ 5 + (377831 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((627348969732828397270668693011365815231 / 40000000000000000000000000000000000 : ℝ) +
          (5735350640684855207884101745370448065231 / 200000000000000000000000000000000000 : ℝ) *
              x +
          (5888299987957361521514134882005648065231 / 200000000000000000000000000000000000 : ℝ) *
              t +
          (3313035577262664232242857542309 / 156250000000000000000000000 : ℝ) * x ^ 2 +
          (27633824718865936600475979291859 / 625000000000000000000000000 : ℝ) * x * t +
          (3551919556540675002842974484657 / 156250000000000000000000000 : ℝ) * t ^ 2 +
          (25429607506505548780222185003881 / 3125000000000000000000000000 : ℝ) * x ^ 3 +
          (81351282559224003826611343629633 / 3125000000000000000000000000 : ℝ) * x ^ 2 * t +
          (21229758353497566303998684484657 / 781250000000000000000000000 : ℝ) * x * t ^ 2 +
          (7261574546076607195263644828219 / 781250000000000000000000000 : ℝ) * t ^ 3 +
          (13210629841195804927809 / 7812500000000000000 : ℝ) * x ^ 4 +
          (58212934769130912547301 / 7812500000000000000 : ℝ) * x ^ 3 * t +
          (186317290072999675629891 / 15625000000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (129356265760022825964727 / 15625000000000000000 : ℝ) * x * t ^ 3 +
          (2640224188562494671809 / 1250000000000000000 : ℝ) * t ^ 4 +
          (1379954525259249837711 / 7812500000000000000 : ℝ) * x ^ 5 +
          (7984168100928145684279 / 7812500000000000000 : ℝ) * x ^ 4 * t +
          (17584150661872875491661 / 7812500000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (9354502192286755683451 / 3906250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (7751890398369531721809 / 6250000000000000000 : ℝ) * x * t ^ 4 +
          (7843182798369531721809 / 31250000000000000000 : ℝ) * t ^ 5 +
          (108958 / 15625 : ℝ) * x ^ 6 + (821424 / 15625 : ℝ) * x ^ 5 * t +
          (474678 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (3474002 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (5515311 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1133493 / 15625 : ℝ) * x * t ^ 5 +
          (377831 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x +
          x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5193549604861141589 / 62500000000000 : ℝ) + (-67103483673503 / 1562500000 :
      ℝ) * x +
        (-2198859843 / 312500 : ℝ) * x ^ 2 + (-45264 / 125 : ℝ) * x ^ 3) +
        √2 * (((1836398134893733863 / 31250000000000 : ℝ) + (190620569793009 / 6250000000 : ℝ) * x +
          (791920781 / 156250 : ℝ) * x ^ 2 + (33948 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-41123863101 / 1953125 : ℝ) + (-744016254 / 78125 : ℝ) * x +
        (-4466406 / 3125 : ℝ) * x ^ 2 + (-8736 / 125 : ℝ) * x ^ 3) +
        √2 * (((29079534184 / 1953125 : ℝ) + (1053914181 / 156250 : ℝ) * x +
          (3193504 / 3125 : ℝ) * x ^ 2 + (6552 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-7827895740706679157 / 200000000000000 : ℝ) + (-47452341043839 / 2500000000 :
      ℝ) * x +
        (-750800559 / 250000 : ℝ) * x ^ 2 + (-3816 / 25 : ℝ) * x ^ 3) +
        √2 * (((2767447495420079719 / 100000000000000 : ℝ) +
          (134581298996517 / 10000000000 : ℝ) * x + (269401853 / 125000 : ℝ) * x ^ 2 +
          (2862 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((28434584712037328393153531 / 3125000000000000000000000 : ℝ) +
        (116426037395847141147133 / 625000000000000000000 : ℝ) * x +
        (2051518731284261097 / 15625000000000000 : ℝ) * x ^ 2 +
        (68643050383419 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((10106617685388201 / 24414062500000000 : ℝ) +
        (242722034427096897 / 15625000000000000 : ℝ) * x +
        (155908338383889 / 9765625000000 : ℝ) * x ^ 2 +
        (6624090758103 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((17433980078306852229102779174466577663 / 40000000000000000000000000000 : ℝ) +
      (52619259105764344708846038115977 / 125000000000000000000000 : ℝ) * x +
      (8109766493031139689358116857 / 50000000000000000000 : ℝ) * x ^ 2 +
      (62751654953749371016527 / 1953125000000000 : ℝ) * x ^ 3 +
      (5406388971989397561 / 1562500000000 : ℝ) * x ^ 4 + (1874665616274 / 9765625 : ℝ) * x ^ 5 +
      (66682296 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((3081921381962322642796761344332123117 / 10000000000000000000000000000 : ℝ) +
        (297659188855382690026762801434703 / 1000000000000000000000000 : ℝ) * x +
        (1433612562856581389233732763 / 12500000000000000000 : ℝ) * x ^ 2 +
        (354971801245616527186153 / 15625000000000000 : ℝ) * x ^ 3 +
        (955649507093523099 / 390625000000 : ℝ) * x ^ 4 +
        (5300174396943 / 39062500 : ℝ) * x ^ 5 + (47069856 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1090552887327368694944711257926161039 / 10000000000000000000000000000
          : ℝ) +
      (52786625380762451184264853608477 / 500000000000000000000000 : ℝ) * x +
      (4082247087249172885476064247 / 100000000000000000000 : ℝ) * x ^ 2 +
      (63522261392861513176527 / 7812500000000000 : ℝ) * x ^ 3 +
      (1380579406092070161 / 1562500000000 : ℝ) * x ^ 4 + (971467355637 / 19531250 : ℝ) * x ^ 5 +
      (17651196 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((150834203883357534326101738029434023077 / 500000000000000000000000000000000000000
            : ℝ) +
          (20549990140448491639298578804770636343 / 50000000000000000000000000000000000 : ℝ) * x +
          (364683382864342144131251142487203 / 625000000000000000000000000000 : ℝ) * x ^ 2 +
          (365202299314893044122423113793 / 781250000000000000000000000 : ℝ) * x ^ 3 +
          (5237459196350429419629219 / 19531250000000000000000 : ℝ) * x ^ 4 +
          (154197497998589409783 / 1953125000000000000 : ℝ) * x ^ 5 +
          (180417602384973 / 24414062500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-15620912511003 / 625000000 : ℝ) * X ^ 2 + (-11031762190839 / 500000000
        : ℝ) * X * Y +
      (-88664727 / 15625 : ℝ) * Y ^ 2 + (-45916412511003 / 3125000000 : ℝ) * x * X ^ 2 +
      (-30204162190839 / 2500000000 : ℝ) * x * X * Y + (-222539727 / 78125 : ℝ) * x * Y ^ 2 +
      (-355524 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-287124 / 125 : ℝ) * x ^ 2 * X * Y +
      (-12936 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-22632 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-3816 / 25 : ℝ) * x ^ 3 * X * Y + (-4368 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
        Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-238596183584504621 / 125000000000000 : ℝ) + (-963313871 / 1250000 : ℝ) * x +
        (-97498187 / 125000 : ℝ) * t + (-46804427 / 625000 : ℝ) * x ^ 2 +
        (-97498187 / 625000 : ℝ) * x * t + (-97498187 / 1250000 : ℝ) * t ^ 2) +
        √2 * (((5206970837001 / 2500000000 : ℝ) + (15305470837001 / 12500000000 : ℝ) * x +
          (15591970837001 / 12500000000 : ℝ) * t + (29627 / 125 : ℝ) * x ^ 2 +
          (61737 / 125 : ℝ) * x * t + (6231 / 25 : ℝ) * t ^ 2 + (1886 / 125 : ℝ) * x ^ 3 +
          (1208 / 25 : ℝ) * x ^ 2 * t + (6231 / 125 : ℝ) * x * t ^ 2 + (2077 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2181639039 / 3906250 : ℝ) + (-27174 / 125 : ℝ) * x + (-135414 / 625 : ℝ) * t +
        (-68467 / 3125 : ℝ) * x ^ 2 + (-135414 / 3125 : ℝ) * x * t + (-67707 / 3125 : ℝ) * t ^ 2) +
        √2 * (((29554909 / 62500 : ℝ) + (74179909 / 312500 : ℝ) * x + (73804909 / 312500 : ℝ) * t +
          (1078 / 25 : ℝ) * x ^ 2 + (426 / 5 : ℝ) * x * t + (1062 / 25 : ℝ) * t ^ 2 +
          (364 / 125 : ℝ) * x ^ 3 + (1072 / 125 : ℝ) * x ^ 2 * t + (1062 / 125 : ℝ) * x * t ^ 2 +
          (354 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-393398302476786573 / 400000000000000 : ℝ) + (-1960003851 / 5000000 : ℝ) * x +
        (-195927903 / 500000 : ℝ) * t + (-19616951 / 500000 : ℝ) * x ^ 2 +
        (-195927903 / 2500000 : ℝ) * x * t + (-195927903 / 5000000 : ℝ) * t ^ 2) +
        √2 * (((3677254063613 / 4000000000 : ℝ) + (10068054063613 / 20000000000 : ℝ) * x +
          (10081254063613 / 20000000000 : ℝ) * t + (23927 / 250 : ℝ) * x ^ 2 +
          (47997 / 250 : ℝ) * x * t + (4803 / 50 : ℝ) * t ^ 2 + (159 / 25 : ℝ) * x ^ 3 +
          (2396 / 125 : ℝ) * x ^ 2 * t + (4803 / 250 : ℝ) * x * t ^ 2 + (1601 / 250 : ℝ) * t ^
              3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((259184510486179239725237 / 250000000000000000000 : ℝ) +
        (1201206572614532981725237 / 1250000000000000000000 : ℝ) * x +
        (1230055792176433481725237 / 1250000000000000000000 : ℝ) * t +
        (3253801981233599 / 12500000000000 : ℝ) * x ^ 2 +
        (6780966530003669 / 12500000000000 : ℝ) * x * t +
        (686200096712747 / 2500000000000 : ℝ) * t ^ 2 +
        (133360338931491 / 6250000000000 : ℝ) * x ^ 3 +
        (21354624791787 / 312500000000 : ℝ) * x ^ 2 * t +
        (881196470712747 / 12500000000000 : ℝ) * x * t ^ 2 +
        (293732156904249 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((689072851841117433 / 6250000000000000 : ℝ) +
        (3697123336317242433 / 31250000000000000 : ℝ) * x +
        (3666890327728367433 / 31250000000000000 : ℝ) * t +
        (48839311011743 / 1250000000000 : ℝ) * x ^ 2 +
        (19289628878481 / 250000000000 : ℝ) * x * t +
        (48011940161847 / 1250000000000 : ℝ) * t ^ 2 +
        (12869343417567 / 3125000000000 : ℝ) * x ^ 3 +
        (9475230867879 / 781250000000 : ℝ) * x ^ 2 * t +
        (75094740161847 / 6250000000000 : ℝ) * x * t ^ 2 +
        (25031580053949 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((60531235234147097154140995888835671 / 160000000000000000000000000000 : ℝ) +
      (369985030113279082576954927 / 1000000000000000000000 : ℝ) * x +
      (303392082964587193233227 / 781250000000000000 : ℝ) * t +
      (29330410786273973154665569 / 200000000000000000000 : ℝ) * x ^ 2 +
      (1236665980152397808858227 / 3906250000000000000 : ℝ) * x * t +
      (1279318601835189036983227 / 7812500000000000000 : ℝ) * t ^ 2 +
      (19261172651807937 / 625000000000 : ℝ) * x ^ 3 +
      (640348247221907037 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1358379339177284577 / 12500000000000 : ℝ) * x * t ^ 2 +
      (46342888603859259 / 1250000000000 : ℝ) * t ^ 3 +
      (23182886838802337 / 6250000000000 : ℝ) * x ^ 4 +
      (13209337503045191 / 781250000000 : ℝ) * x ^ 3 * t +
      (172054232616040023 / 6250000000000 : ℝ) * x ^ 2 * t ^ 2 +
      (120083240603859259 / 6250000000000 : ℝ) * x * t ^ 3 +
      (121909088603859259 / 25000000000000 : ℝ) * t ^ 4 + (3855606 / 15625 : ℝ) * x ^ 5 +
      (4554882 / 3125 : ℝ) * x ^ 4 * t + (50717361 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
      (54240186 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (28109094 / 15625 : ℝ) * x * t ^ 4 +
      (1133493 / 3125 : ℝ) * t ^ 5 + (108958 / 15625 : ℝ) * x ^ 6 +
      (821424 / 15625 : ℝ) * x ^ 5 * t + (474678 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
      (3474002 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5515311 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 15625 : ℝ) * x * t ^ 5 + (377831 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((206056546814630713272680285351 / 800000000000000000000000 : ℝ) +
        (972869114553021953200680285351 / 4000000000000000000000000 : ℝ) * x +
        (1022361285609154900139880285351 / 4000000000000000000000000 : ℝ) * t +
        (280561476976236211739 / 3125000000000000 : ℝ) * x ^ 2 +
        (2433240224743649758539 / 12500000000000000 : ℝ) * x * t +
        (314773329377466606297 / 3125000000000000 : ℝ) * t ^ 2 +
        (1018610255736450322001 / 62500000000000000 : ℝ) * x ^ 3 +
        (3424166026923027938793 / 62500000000000000 : ℝ) * x ^ 2 * t +
        (911777684227716606297 / 15625000000000000 : ℝ) * x * t ^ 2 +
        (310677620163322202099 / 15625000000000000 : ℝ) * t ^ 3 +
        (226549838489 / 156250000 : ℝ) * x ^ 4 + (1058396443821 / 156250000 : ℝ) * x ^ 3 * t +
        (3487501973211 / 312500000 : ℝ) * x ^ 2 * t ^ 2 +
        (2442031222767 / 312500000 : ℝ) * x * t ^ 3 + (49380762489 / 25000000 : ℝ) * t ^ 4 +
        (7747747431 / 156250000 : ℝ) * x ^ 5 + (48126209359 / 156250000 : ℝ) * x ^ 4 * t +
        (109948455381 / 156250000 : ℝ) * x ^ 3 * t ^ 2 +
        (59475377971 / 78125000 : ℝ) * x ^ 2 * t ^ 3 +
        (49380762489 / 125000000 : ℝ) * x * t ^ 4 + (49380762489 / 625000000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((2236297195171241471267831 / 16000000000000000000 : ℝ) +
      (5913753618881965871267831 / 40000000000000000000 : ℝ) * x +
      (6198775074311055071267831 / 40000000000000000000 : ℝ) * t +
      (25262310211056988671267831 / 400000000000000000000 : ℝ) * x ^ 2 +
      (27158770080012131071267831 / 200000000000000000000 : ℝ) * x * t +
      (28093982590870309471267831 / 400000000000000000000 : ℝ) * t ^ 2 +
      (7103232272376787 / 500000000000 : ℝ) * x ^ 3 +
      (29383090628677337 / 625000000000 : ℝ) * x ^ 2 * t +
      (124451884548524481 / 2500000000000 : ℝ) * x * t ^ 2 +
      (10620562348924767 / 625000000000 : ℝ) * t ^ 3 +
      (11274459075651781 / 6250000000000 : ℝ) * x ^ 4 +
      (51233477500228329 / 6250000000000 : ℝ) * x ^ 3 * t +
      (166589720895927397 / 12500000000000 : ℝ) * x ^ 2 * t ^ 2 +
      (29055650348924767 / 3125000000000 : ℝ) * x * t ^ 3 +
      (29512112348924767 / 12500000000000 : ℝ) * t ^ 4 + (1927803 / 15625 : ℝ) * x ^ 5 +
      (2277441 / 3125 : ℝ) * x ^ 4 * t + (50717361 / 31250 : ℝ) * x ^ 3 * t ^ 2 +
      (27120093 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (14054547 / 15625 : ℝ) * x * t ^ 4 +
      (1133493 / 6250 : ℝ) * t ^ 5 + (54479 / 15625 : ℝ) * x ^ 6 +
      (410712 / 15625 : ℝ) * x ^ 5 * t + (237339 / 3125 : ℝ) * x ^ 4 * t ^ 2 +
      (1737001 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5515311 / 62500 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 31250 : ℝ) * x * t ^ 5 + (377831 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((562410652414767162459372238357285815231 / 40000000000000000000000000000000000 : ℝ) +
          (5204771211580542623876999930716368065231 / 200000000000000000000000000000000000 : ℝ) *
              x +
          (5376513450898342484303449067351568065231 / 200000000000000000000000000000000000 : ℝ) *
              t +
          (3075691135718673346694117542309 / 156250000000000000000000000 : ℝ) * x ^ 2 +
          (25810490506332212051993019291859 / 625000000000000000000000000 : ℝ) * x * t +
          (3328536462647772890126074484657 / 156250000000000000000000000 : ℝ) * t ^ 2 +
          (24279241336947272985353385003881 / 3125000000000000000000000000 : ℝ) * x ^ 3 +
          (78049021855184201931164143629633 / 3125000000000000000000000000 : ℝ) * x ^ 2 * t +
          (20426290353066994016281784484657 / 781250000000000000000000000 : ℝ) * x * t ^ 2 +
          (6996080179266416432691344828219 / 781250000000000000000000000 : ℝ) * t ^ 3 +
          (12959115841195804927809 / 7812500000000000000 : ℝ) * x ^ 4 +
          (57253444769130912547301 / 7812500000000000000 : ℝ) * x ^ 3 * t +
          (183531952072999675629891 / 15625000000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (127530417760022825964727 / 15625000000000000000 : ℝ) * x * t ^ 3 +
          (2603707228562494671809 / 1250000000000000000 : ℝ) * t ^ 4 +
          (1379954525259249837711 / 7812500000000000000 : ℝ) * x ^ 5 +
          (7984168100928145684279 / 7812500000000000000 : ℝ) * x ^ 4 * t +
          (17584150661872875491661 / 7812500000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (9354502192286755683451 / 3906250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (7751890398369531721809 / 6250000000000000000 : ℝ) * x * t ^ 4 +
          (7843182798369531721809 / 31250000000000000000 : ℝ) * t ^ 5 +
          (108958 / 15625 : ℝ) * x ^ 6 + (821424 / 15625 : ℝ) * x ^ 5 * t +
          (474678 / 3125 : ℝ) * x ^ 4 * t ^ 2 + (3474002 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (5515311 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1133493 / 15625 : ℝ) * x * t ^ 5 +
          (377831 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x +
          2 * x ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5193549604861141589 / 62500000000000 : ℝ) + (-65233433711003 / 1562500000 :
      ℝ) * x +
        (-4133515689 / 625000 : ℝ) * x ^ 2 + (-8136 / 25 : ℝ) * x ^ 3) +
        √2 * (((1836398134893733863 / 31250000000000 : ℝ) + (185251769893009 / 6250000000 : ℝ) * x +
          (1487178563 / 312500 : ℝ) * x ^ 2 + (6102 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-41123863101 / 1953125 : ℝ) + (-749476254 / 78125 : ℝ) * x +
        (-4540086 / 3125 : ℝ) * x ^ 2 + (-8976 / 125 : ℝ) * x ^ 3) +
        √2 * (((29079534184 / 1953125 : ℝ) + (1061694181 / 156250 : ℝ) * x +
          (3247124 / 3125 : ℝ) * x ^ 2 + (6732 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-7827895740706679157 / 200000000000000 : ℝ) + (-47397213358839 / 2500000000 :
      ℝ) * x +
        (-7483780053 / 2500000 : ℝ) * x ^ 2 + (-18948 / 125 : ℝ) * x ^ 3) +
        √2 * (((2767447495420079719 / 100000000000000 : ℝ) +
          (134416691836517 / 10000000000 : ℝ) * x + (2684953351 / 1250000 : ℝ) * x ^ 2 +
          (14211 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((28434584712037328393153531 / 3125000000000000000000000 : ℝ) +
        (105183059172777164847133 / 625000000000000000000 : ℝ) * x +
        (3643024896052747431 / 31250000000000000 : ℝ) * x ^ 2 +
        (24676557879087 / 1250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((10106617685388201 / 24414062500000000 : ℝ) +
        (250980185950956897 / 15625000000000000 : ℝ) * x +
        (1301019987428097 / 78125000000000 : ℝ) * x ^ 2 +
        (13612142546871 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((17433980078306852229102779174466577663 / 40000000000000000000000000000 : ℝ) +
      (48172876566446433183350744908477 / 125000000000000000000000 : ℝ) * x +
      (16778333733013504774743433501 / 125000000000000000000 : ℝ) * x ^ 2 +
      (22794289025943168270681 / 976562500000000 : ℝ) * x ^ 3 +
      (12993564220763572467 / 6250000000000 : ℝ) * x ^ 4 +
      (1625536449171 / 19531250 : ℝ) * x ^ 5 + (12998574 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((3081921381962322642796761344332123117 / 10000000000000000000000000000 : ℝ) +
        (272506655989556937582549945674703 / 1000000000000000000000000 : ℝ) * x +
        (2966006974580036665423651559 / 31250000000000000000 : ℝ) * x ^ 2 +
        (128942336024888524773859 / 7812500000000000 : ℝ) * x ^ 3 +
        (2296835504967164553 / 1562500000000 : ℝ) * x ^ 4 +
        (9192735111969 / 156250000 : ℝ) * x ^ 5 + (9175464 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1090552887327368694944711257926161039 / 10000000000000000000000000000
          : ℝ) +
      (48310408707380151443550977648477 / 500000000000000000000000 : ℝ) * x +
      (16875680836765223299184746043 / 500000000000000000000 : ℝ) * x ^ 2 +
      (23035282670504414700681 / 3906250000000000 : ℝ) * x ^ 3 +
      (331053838912314183 / 625000000000 : ℝ) * x ^ 4 + (1681450749171 / 78125000 : ℝ) * x ^ 5 +
      (3440799 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((150834203883357534326101738029434023077 / 500000000000000000000000000000000000000
            : ℝ) +
          (20189615949234517234763545939886076343 / 50000000000000000000000000000000000 : ℝ) * x +
          (807184430821832302996604438462479 / 1562500000000000000000000000000 : ℝ) * x ^ 2 +
          (115591809436860131298985508779 / 390625000000000000000000000 : ℝ) * x ^ 3 +
          (8756675520657466210484193 / 78125000000000000000000 : ℝ) * x ^ 4 +
          (190046132730616693689 / 7812500000000000000 : ℝ) * x ^ 5 +
          (140677312940973 / 97656250000000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x)
      X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-15620912511003 / 625000000 : ℝ) * X ^ 2 + (-11031762190839 / 500000000
        : ℝ) * X * Y +
      (-88664727 / 15625 : ℝ) * Y ^ 2 + (-44483912511003 / 3125000000 : ℝ) * x * X ^ 2 +
      (-30138162190839 / 2500000000 : ℝ) * x * X * Y + (-224414727 / 78125 : ℝ) * x * Y ^ 2 +
      (-332604 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-285804 / 125 : ℝ) * x ^ 2 * X * Y +
      (-13176 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-4068 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-18948 / 125 : ℝ) * x ^ 3 * X * Y + (-4488 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
        t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-238596183584504621 / 125000000000000 : ℝ) + (-471933603 / 625000 : ℝ) * x +
        (-97498187 / 125000 : ℝ) * t + (-89719521 / 1250000 : ℝ) * x ^ 2 +
        (-97498187 / 625000 : ℝ) * x * t + (-97498187 / 1250000 : ℝ) * t ^ 2) +
        √2 * (((5206970837001 / 2500000000 : ℝ) + (14827970837001 / 12500000000 : ℝ) * x +
          (15591970837001 / 12500000000 : ℝ) * t + (27717 / 125 : ℝ) * x ^ 2 +
          (60782 / 125 : ℝ) * x * t + (6231 / 25 : ℝ) * t ^ 2 + (339 / 25 : ℝ) * x ^ 3 +
          (5849 / 125 : ℝ) * x ^ 2 * t + (6231 / 125 : ℝ) * x * t ^ 2 + (2077 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2181639039 / 3906250 : ℝ) + (-27326 / 125 : ℝ) * x + (-135414 / 625 : ℝ) * t +
        (-69227 / 3125 : ℝ) * x ^ 2 + (-135414 / 3125 : ℝ) * x * t + (-67707 / 3125 : ℝ) * t ^ 2) +
        √2 * (((29554909 / 62500 : ℝ) + (74804909 / 312500 : ℝ) * x + (73804909 / 312500 : ℝ) * t +
          (1098 / 25 : ℝ) * x ^ 2 + (428 / 5 : ℝ) * x * t + (1062 / 25 : ℝ) * t ^ 2 +
          (374 / 125 : ℝ) * x ^ 3 + (1082 / 125 : ℝ) * x ^ 2 * t + (1062 / 125 : ℝ) * x * t ^ 2 +
          (354 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-393398302476786573 / 400000000000000 : ℝ) + (-980605943 / 2500000 : ℝ) * x +
        (-195927903 / 500000 : ℝ) * t + (-196411117 / 5000000 : ℝ) * x ^ 2 +
        (-195927903 / 2500000 : ℝ) * x * t + (-195927903 / 5000000 : ℝ) * t ^ 2) +
        √2 * (((3677254063613 / 4000000000 : ℝ) + (10046054063613 / 20000000000 : ℝ) * x +
          (10081254063613 / 20000000000 : ℝ) * t + (23817 / 250 : ℝ) * x ^ 2 +
          (23971 / 125 : ℝ) * x * t + (4803 / 50 : ℝ) * t ^ 2 + (1579 / 250 : ℝ) * x ^ 3 +
          (4781 / 250 : ℝ) * x ^ 2 * t + (4803 / 250 : ℝ) * x * t ^ 2 + (1601 / 250 : ℝ) * t ^
              3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((259184510486179239725237 / 250000000000000000000 : ℝ) +
        (1153124540011365481725237 / 1250000000000000000000 : ℝ) * x +
        (1230055792176433481725237 / 1250000000000000000000 : ℝ) * t +
        (3022580520820929 / 12500000000000 : ℝ) * x ^ 2 +
        (3322954567398667 / 6250000000000 : ℝ) * x * t +
        (686200096712747 / 2500000000000 : ℝ) * t ^ 2 +
        (47941839764343 / 2500000000000 : ℝ) * x ^ 3 +
        (827173512630213 / 12500000000000 : ℝ) * x ^ 2 * t +
        (881196470712747 / 12500000000000 : ℝ) * x * t ^ 2 +
        (293732156904249 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((689072851841117433 / 6250000000000000 : ℝ) +
        (3747511683965367433 / 31250000000000000 : ℝ) * x +
        (3666890327728367433 / 31250000000000000 : ℝ) * t +
        (49949524574113 / 1250000000000 : ℝ) * x ^ 2 +
        (9715525117359 / 125000000000 : ℝ) * x * t +
        (48011940161847 / 1250000000000 : ℝ) * t ^ 2 +
        (26445793616319 / 6250000000000 : ℝ) * x ^ 3 +
        (76508953724217 / 6250000000000 : ℝ) * x ^ 2 * t +
        (75094740161847 / 6250000000000 : ℝ) * x * t ^ 2 +
        (25031580053949 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((60531235234147097154140995888835671 / 160000000000000000000000000000 : ℝ) +
      (42423787913869775996791109 / 125000000000000000000 : ℝ) * x +
      (303392082964587193233227 / 781250000000000000 : ℝ) * t +
      (60975712627837489526401317 / 500000000000000000000 : ℝ) * x ^ 2 +
      (1165578277347745761983227 / 3906250000000000000 : ℝ) * x * t +
      (1279318601835189036983227 / 7812500000000000000 : ℝ) * t ^ 2 +
      (141288244589092469 / 6250000000000 : ℝ) * x ^ 3 +
      (563567607426929727 / 6250000000000 : ℝ) * x ^ 2 * t +
      (652600237139897961 / 6250000000000 : ℝ) * x * t ^ 2 +
      (46342888603859259 / 1250000000000 : ℝ) * t ^ 3 +
      (56809321127250539 / 25000000000000 : ℝ) * x ^ 4 +
      (85335373044863797 / 6250000000000 : ℝ) * x ^ 3 * t +
      (63008694050516463 / 2500000000000 : ℝ) * x ^ 2 * t ^ 2 +
      (117040160603859259 / 6250000000000 : ℝ) * x * t ^ 3 +
      (121909088603859259 / 25000000000000 : ℝ) * t ^ 4 + (1736373 / 15625 : ℝ) * x ^ 5 +
      (16370049 / 15625 : ℝ) * x ^ 4 * t + (43769538 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
      (51197106 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (27728709 / 15625 : ℝ) * x * t ^ 4 +
      (1133493 / 3125 : ℝ) * t ^ 5 + (42479 / 31250 : ℝ) * x ^ 6 +
      (493833 / 15625 : ℝ) * x ^ 5 * t + (3810573 / 31250 : ℝ) * x ^ 4 * t ^ 2 +
      (3169694 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5363157 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 15625 : ℝ) * x * t ^ 5 + (377831 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((206056546814630713272680285351 / 800000000000000000000000 : ℝ) +
        (890382162792800374968680285351 / 4000000000000000000000000 : ℝ) * x +
        (1022361285609154900139880285351 / 4000000000000000000000000 : ℝ) * t +
        (463497884279083937083 / 6250000000000000 : ℝ) * x ^ 2 +
        (143228929642719454509 / 781250000000000 : ℝ) * x * t +
        (314773329377466606297 / 3125000000000000 : ℝ) * t ^ 2 +
        (367436360732905917803 / 31250000000000000 : ℝ) * x ^ 3 +
        (1505200607798194726199 / 31250000000000000 : ℝ) * x ^ 2 * t +
        (878019057123966606297 / 15625000000000000 : ℝ) * x * t ^ 2 +
        (310677620163322202099 / 15625000000000000 : ℝ) * t ^ 3 +
        (530315294153 / 625000000 : ℝ) * x ^ 4 + (853341065519 / 156250000 : ℝ) * x ^ 3 * t +
        (3217432956381 / 312500000 : ℝ) * x ^ 2 * t ^ 2 +
        (1198509859981 / 156250000 : ℝ) * x * t ^ 3 + (49380762489 / 25000000 : ℝ) * t ^ 4 +
        (11830873673 / 625000000 : ℝ) * x ^ 5 + (137335519141 / 625000000 : ℝ) * x ^ 4 * t +
        (192890009079 / 312500000 : ℝ) * x ^ 3 * t ^ 2 +
        (228899211323 / 312500000 : ℝ) * x ^ 2 * t ^ 3 +
        (49380762489 / 125000000 : ℝ) * x * t ^ 4 + (49380762489 / 625000000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((2236297195171241471267831 / 16000000000000000000 : ℝ) +
      (5438717859833483871267831 / 40000000000000000000 : ℝ) * x +
      (6198775074311055071267831 / 40000000000000000000 : ℝ) * t +
      (21126566856766096671267831 / 400000000000000000000 : ℝ) * x ^ 2 +
      (25600082561915167071267831 / 200000000000000000000 : ℝ) * x * t +
      (28093982590870309471267831 / 400000000000000000000 : ℝ) * t ^ 2 +
      (164096719806377 / 15625000000 : ℝ) * x ^ 3 +
      (6467626432764033 / 156250000000 : ℝ) * x ^ 2 * t +
      (29865111287725819 / 625000000000 : ℝ) * x * t ^ 2 +
      (10620562348924767 / 625000000000 : ℝ) * t ^ 3 +
      (13909040753682357 / 12500000000000 : ℝ) * x ^ 4 +
      (10347565275651781 / 1562500000000 : ℝ) * x ^ 3 * t +
      (9523979406144137 / 781250000000 : ℝ) * x ^ 2 * t ^ 2 +
      (28294880348924767 / 3125000000000 : ℝ) * x * t ^ 3 +
      (29512112348924767 / 12500000000000 : ℝ) * t ^ 4 + (1736373 / 31250 : ℝ) * x ^ 5 +
      (16370049 / 31250 : ℝ) * x ^ 4 * t + (21884769 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
      (25598553 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (27728709 / 31250 : ℝ) * x * t ^ 4 +
      (1133493 / 6250 : ℝ) * t ^ 5 + (42479 / 62500 : ℝ) * x ^ 6 +
      (493833 / 31250 : ℝ) * x ^ 5 * t + (3810573 / 62500 : ℝ) * x ^ 4 * t ^ 2 +
      (1584847 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (5363157 / 62500 : ℝ) * x ^ 2 * t ^ 4 +
      (1133493 / 31250 : ℝ) * x * t ^ 5 + (377831 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((562410652414767162459372238357285815231 / 40000000000000000000000000000000000 : ℝ) +
          (4918534146050876189832918036324368065231 / 200000000000000000000000000000000000 : ℝ) *
              x +
          (5376513450898342484303449067351568065231 / 200000000000000000000000000000000000 : ℝ) *
              t +
          (5335570688302616314741562338123 / 312500000000000000000000000 : ℝ) * x ^ 2 +
          (1527968032182224600227107811429 / 39062500000000000000000000 : ℝ) * x * t +
          (3328536462647772890126074484657 / 156250000000000000000000000 : ℝ) * t ^ 2 +
          (9340386914271835964721795347443 / 1562500000000000000000000000 : ℝ) * x ^ 3 +
          (34458146174191123156459174660319 / 1562500000000000000000000000 : ℝ) * x ^ 2 * t +
          (19489706711846568546628034484657 / 781250000000000000000000000 : ℝ) * x * t ^ 2 +
          (6996080179266416432691344828219 / 781250000000000000000000000 : ℝ) * t ^ 3 +
          (33512697342627588011793 / 31250000000000000000 : ℝ) * x ^ 4 +
          (46328890896441247571239 / 7812500000000000000 : ℝ) * x ^ 3 * t +
          (166297471667608435622661 / 15625000000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (61552755823259823294261 / 7812500000000000000 : ℝ) * x * t ^ 3 +
          (2603707228562494671809 / 1250000000000000000 : ℝ) * t ^ 4 +
          (2636176899841945738913 / 31250000000000000000 : ℝ) * x ^ 5 +
          (23029010311714985624221 / 31250000000000000000 : ℝ) * x ^ 4 * t +
          (30130154655643843357599 / 15625000000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (35011487546446386858563 / 15625000000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (7599736398369531721809 / 6250000000000000000 : ℝ) * x * t ^ 4 +
          (7843182798369531721809 / 31250000000000000000 : ℝ) * t ^ 5 +
          (42479 / 31250 : ℝ) * x ^ 6 + (493833 / 15625 : ℝ) * x ^ 5 * t +
          (3810573 / 31250 : ℝ) * x ^ 4 * t ^ 2 + (3169694 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
          (5363157 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (1133493 / 15625 : ℝ) * x * t ^ 5 +
          (377831 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x +
      2 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (51815 / 100000) (51 / 50) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid7Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid7_OS_O1 hx ht,
      fun _ ht => mixedGrid7_OS_O4 hx ht, mixedGrid7_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid7_OElo_O1 hx ht,
      fun _ ht => mixedGrid7_OElo_O4 hx ht, mixedGrid7_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid7_OEhi_O1 hx ht,
      fun _ ht => mixedGrid7_OEhi_O4 hx ht, mixedGrid7_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid7_OOlo_O6 hx ht,
      fun _ ht => mixedGrid7_OOlo_O4 hx ht, mixedGrid7_OOlo_O3 hx, mixedGrid7_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid7_OOhi_O6 hx ht,
      fun _ ht => mixedGrid7_OOhi_O4 hx ht, mixedGrid7_OOhi_O3 hx, mixedGrid7_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid7_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (51815 / 100000) (51 / 50)
    Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid7Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid7_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid7_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid7_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid7_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid7_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid7_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid7_iso_sig :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 (51815 /
        100000) +
      (100741369 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 /
          50) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (247051407437129 / 244928200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 /
          100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1
      (51815 / 100000) +
      (100741369 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 /
          50) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (247051407437129 / 244928200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 /
          100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2) =
      ((-167445192152940793714137964167199249633 / 5076381873200000000000000000000000 : ℝ)) +
      √2 * (((118462457117582696169497034028940992381 / 5076381873200000000000000000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-9970639799793132192995353373123534643 /
        1269095468300000000000000000000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((782012131083572716325360527440953460518530027 /
        46148926120000000000000000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid7_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) (-1)
        ((51815 / 100000) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) (-1)
      ((51815 / 100000) + 3 + t) =
      ((-7782353939187381 / 2000000000000000 : ℝ) + (-7197360907 / 3125000000 : ℝ) * t +
      (-102289 / 312500 : ℝ) * t ^ 2) +
      √2 * (((6062150664001429 / 2000000000000000 : ℝ) + (244585831791 / 100000000000 : ℝ) * t +
        (211089 / 312500 : ℝ) * t ^ 2 + (8 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((79082174697374082486062673 / 200000000000000000000000000 : ℝ) +
      (11558105145837970730467 / 10000000000000000000000 : ℝ) * t +
      (19623592666712093 / 31250000000000000 : ℝ) * t ^ 2 +
      (141421356237 / 1562500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 ((51815
        / 100000) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1
      ((51815 / 100000) + 4 + t) =
      ((-6402989543262956771 / 2000000000000000 : ℝ) + (-17638744375161 / 12500000000 : ℝ) * t +
      (-195198747 / 1250000 : ℝ) * t ^ 2) +
      √2 * (((5578317217184278203 / 2000000000000000 : ℝ) + (6642175309137 / 4000000000 : ℝ) * t +
        (432929133 / 1250000 : ℝ) * t ^ 2 + (3194 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((148594232048112628722177202111 / 200000000000000000000000000 : ℝ) +
      (374905620576917278037469 / 400000000000000000000 : ℝ) * t +
      (41705550443368552521 / 125000000000000000 : ℝ) * t ^ 2 +
      (225849905910489 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid7_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) + 4 +
        t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-243669136744664621 / 125000000000000 : ℝ) + (-24472044937 / 31250000 : ℝ) * t +
        (-97498187 / 1250000 : ℝ) * t ^ 2) +
        √2 * (((1355843837527251 / 625000000000 : ℝ) + (15870014437001 / 12500000000 : ℝ) * t +
          (1563981 / 6250 : ℝ) * t ^ 2 + (2077 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-876392409 / 1562500 : ℝ) + (-16994457 / 78125 : ℝ) * t + (-67707 / 3125 : ℝ)
      * t ^ 2) +
        √2 * (((7412475023 / 15625000 : ℝ) + (74136481 / 312500 : ℝ) * t +
          (133281 / 3125 : ℝ) * t ^ 2 + (354 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-396384411297906573 / 400000000000000 : ℝ) + (-49177903653 / 125000000 : ℝ) * t +
        (-195927903 / 5000000 : ℝ) * t ^ 2) +
        √2 * (((931204614446863 / 1000000000000 : ℝ) + (10165313007613 / 20000000000 : ℝ) * t +
          (1205553 / 12500 : ℝ) * t ^ 2 + (1601 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((69910705976350202366314487 / 62500000000000000000000 : ℝ) +
        (1265477167701451414925237 / 1250000000000000000000 : ℝ) * t +
        (172431220648899497 / 625000000000000 : ℝ) * t ^ 2 +
        (293732156904249 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((171889861825547768451 / 1562500000000000000 : ℝ) +
        (3686698889658581997 / 31250000000000000 : ℝ) * t +
        (12078079780623597 / 312500000000000 : ℝ) * t ^ 2 +
        (25031580053949 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((69657525194945539908478013770115671 / 160000000000000000000000000000 : ℝ) +
      (82859179924851941934559477 / 195312500000000000000 : ℝ) * t +
      (1350340008106159855757227 / 7812500000000000000 : ℝ) * t ^ 2 +
      (11953104256352994009 / 312500000000000 : ℝ) * t ^ 3 +
      (123793867967379259 / 25000000000000 : ℝ) * t ^ 4 + (284506743 / 781250 : ℝ) * t ^ 5 +
      (377831 / 31250 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((59192860825410181460412671648701 / 200000000000000000000000000 : ℝ) +
        (1111635596435333720599209386151 / 4000000000000000000000000 : ℝ) * t +
        (82347209786768726420547 / 781250000000000000 : ℝ) * t ^ 2 +
        (316761338842970882099 / 15625000000000000 : ℝ) * t ^ 3 +
        (12394571384739 / 6250000000 : ℝ) * t ^ 4 + (49380762489 / 625000000 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((161994204702613164370171014431 / 1000000000000000000000000 : ℝ) +
      (1703476738284798060908436781 / 10000000000000000000000 : ℝ) * t +
      (29791219127535164365949431 / 400000000000000000000 : ℝ) * t ^ 2 +
      (2746020953776196517 / 156250000000000 : ℝ) * t ^ 3 +
      (29983307189804767 / 12500000000000 : ℝ) * t ^ 4 + (284506743 / 1562500 : ℝ) * t ^ 5 +
      (377831 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((168027995915752246887254094772095982026581 /
            10000000000000000000000000000000000000 : ℝ) +
          (6243293397886922025351529737993062670031 / 200000000000000000000000000000000000 : ℝ) *
              t +
          (928872995300829239767265055088907 / 39062500000000000000000000000 : ℝ) * t ^ 2 +
          (7484351569413679092708111908219 / 781250000000000000000000000 : ℝ) * t ^ 3 +
          (670994801982993199674059 / 312500000000000000000 : ℝ) * t ^ 4 +
          (7888522518369531721809 / 31250000000000000000 : ℝ) * t ^ 5 +
          (377831 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) +
      4 + t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50)
          (-5049 / 2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 /
          400000000 : ℝ) 1 (51815 / 100000) +
      (100741369 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 /
          50) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (247051407437129 / 244928200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 /
          100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-226611153538456835255994839345579968775623 /
      13330578799023200000000000000000000000 : ℝ)) +
        √2 * (((40059820682066855411313942651695927057031 / 3332644699755800000000000000000000000
            : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-295429547932113 / 41031250000 : ℝ)) +
        √2 * (((417805512205659 / 82062500000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-25550664943973063611269 / 2100800000000000000 : ℝ)) +
        √2 * (((4516729663046805957807 / 525200000000000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((8030231794296630390654238451189190971515659471906382642218601 /
          75741924994450000000000000000000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((1781482813664728335724609238297322279 / 20515625000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-357389638952196023273444085330982034242721768743237938903 /
            7001219985246984640000000000000000000000000000000 : ℝ)) +
      √2 * (((157945398272932905983941422058237228217898536556125135301 /
          4375762490779365400000000000000000000000000000000 : ℝ)) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-27918678093546218661071169299000871360962897007412909443 /
          2187881245389682700000000000000000000000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((59303661114658831193265239527796005784988748553666258140348306480914189 /
            37722090437753150000000000000000000000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid7Alpha (51815 / 100000) (51 / 50)
          (-5049 / 2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * (((1 + √2) / 2) * (oddPsi mixedGrid7Alpha (51815 / 100000) (51 / 50) (-514388231 /
          400000000 : ℝ) 1 (51815 / 100000) +
      (100741369 / 103630000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid7Alpha (51815 / 100000) (51 /
          50) (-514388231 / 400000000 : ℝ) (-1) ((51815 / 100000) + 1) +
      (247051407437129 / 244928200000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid7Alpha (51815 /
          100000) (51 / 50) (-514388231 / 400000000 : ℝ) 1 ((51815 / 100000) + 2))) = X ^ 2 * M11
          + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid7Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((23469872050413970746212149992194719051217 /
        13330578799023200000000000000000000000 : ℝ) * X ^ 2 +
      (-302110059616214409 / 50500000000000 : ℝ) * X * Y +
      (-36410333059557 / 20515625000 : ℝ) * Y ^ 2 +
      (-9970639799793132192995353373123534643 / 2538190936600000000000000000000000 : ℝ) * X ^ 2 *
          √2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid7_casimir_sigma : casimir3d (51815 / 100000) 0 = (-514388231 / 400000000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid7_casimir_eps : casimir3d (51 / 50) 0 = (-5049 / 2500 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid7_b2_eps : casimir3d_b2 (51 / 50) 0 = (5253 / 5252 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid7_b1_sigma : rpB1 (51815 / 100000) 0 ((51 / 50) - (51815 / 100000)) = (100741369
    / 103630000 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid7_b2_sigma : rpB2Scalar (51815 / 100000) ((51 / 50) - (51815 / 100000)) =
    (247051407437129 / 244928200000000 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid7_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid7Alpha (51815 / 100000) (51 /
    50) := by
  unfold mixedSigmaLead
  rw [mixedGrid7_casimir_sigma, mixedGrid7_b1_sigma, mixedGrid7_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid7_iso_sig

theorem mixedGrid7_kappa_le : ((1 + √2) / 2) ≤ (4 * rhoCoord (1 / 2)) ^ (((51815 / 100000) : ℝ) -
    (51 / 50)) :=
  mixedGrid_kappa_half (by norm_num)

theorem mixedGrid7_isolated_nonneg (S : MixedCorrelator3DSolution (51815 / 100000) (51 / 50)) (x
    y : ℝ) :
    0 ≤ mixedPair mixedGrid7Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid7Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid7Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid7_kappa_le mixedGrid7_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid7_casimir_sigma, mixedGrid7_casimir_eps, mixedGrid7_b2_eps, mixedGrid7_b1_sigma,
        mixedGrid7_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid7_iso_core X Y
  · rw [mixedGrid7_casimir_eps]; exact mixedGrid7_iso_etail ht X Y
  · rw [mixedGrid7_casimir_sigma]; exact mixedGrid7_iso_sm ht
  · rw [mixedGrid7_casimir_sigma]; exact mixedGrid7_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(51815/100000, 51/50)``. -/
theorem mixedGrid7_excludes (S : MixedCorrelator3DSolution (51815 / 100000) (51 / 50)) : False :=
  S.exclusion mixedGrid7Alpha mixedGrid7Alpha_identity_pos (mixedGrid7_isolated_nonneg S)
    (fun i x y => mixedGrid7_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid7_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid7_excludes_exact (S : MixedCorrelator3DSolutionExact (51815 / 100000) (51 / 50))
    : False :=
  mixedGrid7_excludes S.toSolution

end MixedGrid7

/-! ### Grid point 8: `(Δ_σ, Δ_ε) = (53/100, 51/50)` -/

section MixedGrid8

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(53/100, 51/50)``. -/
def mixedGrid8Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 179 / 200, -29 / 1000]
  | ⟨1, _⟩ => ![81 / 25, 157 / 1000, 3 / 250]
  | ⟨2, _⟩ => ![279 / 100, 37 / 50, 17 / 1000]
  | ⟨3, _⟩ => ![358 / 125, 743 / 1000, 17 / 1000]
  | ⟨4, _⟩ => ![-59 / 125, -24 / 125, 29 / 250]

theorem mixedGrid8Alpha_identity :
    mixedPair mixedGrid8Alpha (mixedIdentityVec (53 / 100) (51 / 50)) = (293707 / 125000000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid8Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid8Alpha_identity_pos : 0 < mixedPair mixedGrid8Alpha (mixedIdentityVec (53 / 100)
    (51 / 50)) := by
  rw [mixedGrid8Alpha_identity]; norm_num

theorem mixedGrid8_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (-1) (3 + x + t) =
      ((840712729 / 50000000 : ℝ) + (5523 / 625 : ℝ) * x + (6393 / 625 : ℝ) * t +
      (1551 / 1250 : ℝ) * x ^ 2 + (2131 / 625 : ℝ) * x * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((54 / 125 : ℝ) * x ^ 2 + (108 / 125 : ℝ) * x * t + (54 / 125 : ℝ) * t ^ 2 +
        (6 / 125 : ℝ) * x ^ 3 + (18 / 125 : ℝ) * x ^ 2 * t + (18 / 125 : ℝ) * x * t ^ 2 +
        (6 / 125 : ℝ) * t ^ 3) -
        ((20914797 / 2500000 : ℝ) + (4811599 / 2500000 : ℝ) * x + (4811599 / 2500000 : ℝ) * t))
            := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((622882343908773157 / 125000000000000000 : ℝ) +
      (764368571873297719 / 125000000000000000 : ℝ) * x +
      (938368571873297719 / 125000000000000000 : ℝ) * t +
      (11573376618399 / 6250000000000 : ℝ) * x ^ 2 +
      (14473376618399 / 3125000000000 : ℝ) * x * t +
      (14473376618399 / 6250000000000 : ℝ) * t ^ 2 + (424264068711 / 6250000000000 : ℝ) * x ^ 3 +
      (1272792206133 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 6250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-178423196617 / 50000000 : ℝ) + (-1782861 / 1250 : ℝ) * x + (-177852 / 125 : ℝ) * t +
      (-179299 / 1250 : ℝ) * x ^ 2 + (-177852 / 625 : ℝ) * x * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((1679105267 / 500000 : ℝ) + (4621305267 / 2500000 : ℝ) * x +
        (4611105267 / 2500000 : ℝ) * t + (44252 / 125 : ℝ) * x ^ 2 + (88062 / 125 : ℝ) * x * t +
        (8796 / 25 : ℝ) * t ^ 2 + (2966 / 125 : ℝ) * x ^ 3 + (1766 / 25 : ℝ) * x ^ 2 * t +
        (8796 / 125 : ℝ) * x * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((59038147506830000279 / 50000000000000000 : ℝ) +
      (296979058444331400279 / 250000000000000000 : ℝ) * x +
      (296404760610714000279 / 250000000000000000 : ℝ) * t +
      (1116296964049931 / 3125000000000 : ℝ) * x ^ 2 +
      (4448403736471347 / 6250000000000 : ℝ) * x * t +
      (222059562365163 / 625000000000 : ℝ) * t ^ 2 +
      (209727871299471 / 6250000000000 : ℝ) * x ^ 3 +
      (124875057557271 / 1250000000000 : ℝ) * x ^ 2 * t +
      (310985562365163 / 3125000000000 : ℝ) * x * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x +
          0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-3563822449953 / 25000000 : ℝ) + (-21708938301 / 312500 : ℝ) * x +
      (-6923931 / 625 : ℝ) * x ^ 2 + (-71184 / 125 : ℝ) * x ^ 3) +
      √2 * (((1260002307331 / 12500000 : ℝ) + (61576679403 / 1250000 : ℝ) * x +
        (4970174 / 625 : ℝ) * x ^ 2 + (53388 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-5037315801 / 125000 : ℝ) + (-13863915801 / 625000 : ℝ) * x +
      (-531024 / 125 : ℝ) * x ^ 2 + (-35592 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((112666849307673447 / 1250000000000000000 : ℝ) +
      (24682193343203486511 / 125000000000000000 : ℝ) * x +
      (5247823906937619 / 31250000000000 : ℝ) * x ^ 2 +
      (107950841695239 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((701512729 / 50000000 : ℝ) + (5523 / 625 : ℝ) * x + (6393 / 625 : ℝ) * t +
      (1551 / 1250 : ℝ) * x ^ 2 + (2131 / 625 : ℝ) * x * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((54 / 125 : ℝ) * x ^ 2 + (108 / 125 : ℝ) * x * t + (54 / 125 : ℝ) * t ^ 2 +
        (6 / 125 : ℝ) * x ^ 3 + (18 / 125 : ℝ) * x ^ 2 * t + (18 / 125 : ℝ) * x * t ^ 2 +
        (6 / 125 : ℝ) * t ^ 3) -
        ((20914797 / 2500000 : ℝ) + (4811599 / 2500000 : ℝ) * x + (4811599 / 2500000 : ℝ) * t))
            := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((274882343908773157 / 125000000000000000 : ℝ) +
      (764368571873297719 / 125000000000000000 : ℝ) * x +
      (938368571873297719 / 125000000000000000 : ℝ) * t +
      (11573376618399 / 6250000000000 : ℝ) * x ^ 2 +
      (14473376618399 / 3125000000000 : ℝ) * x * t +
      (14473376618399 / 6250000000000 : ℝ) * t ^ 2 + (424264068711 / 6250000000000 : ℝ) * x ^ 3 +
      (1272792206133 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 6250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-178770476617 / 50000000 : ℝ) + (-1782861 / 1250 : ℝ) * x + (-177852 / 125 : ℝ) * t +
      (-179299 / 1250 : ℝ) * x ^ 2 + (-177852 / 625 : ℝ) * x * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((1683185267 / 500000 : ℝ) + (4625385267 / 2500000 : ℝ) * x +
        (4615185267 / 2500000 : ℝ) * t + (44252 / 125 : ℝ) * x ^ 2 + (88062 / 125 : ℝ) * x * t +
        (8796 / 25 : ℝ) * t ^ 2 + (2966 / 125 : ℝ) * x ^ 3 + (1766 / 25 : ℝ) * x ^ 2 * t +
        (8796 / 125 : ℝ) * x * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((59267866640276960279 / 50000000000000000 : ℝ) +
      (297556057577778360279 / 250000000000000000 : ℝ) * x +
      (296981759744160960279 / 250000000000000000 : ℝ) * t +
      (1116296964049931 / 3125000000000 : ℝ) * x ^ 2 +
      (4448403736471347 / 6250000000000 : ℝ) * x * t +
      (222059562365163 / 625000000000 : ℝ) * t ^ 2 +
      (209727871299471 / 6250000000000 : ℝ) * x ^ 3 +
      (124875057557271 / 1250000000000 : ℝ) * x ^ 2 * t +
      (310985562365163 / 3125000000000 : ℝ) * x * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) 1 (3 + x +
          0 + 2) =
      ((-3571843969953 / 25000000 : ℝ) + (-21721178301 / 312500 : ℝ) * x +
      (-6923931 / 625 : ℝ) * x ^ 2 + (-71184 / 125 : ℝ) * x ^ 3) +
      √2 * (((1262839347331 / 12500000 : ℝ) + (61613399403 / 1250000 : ℝ) * x +
        (4970174 / 625 : ℝ) * x ^ 2 + (53388 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-5049555801 / 125000 : ℝ) + (-13876155801 / 625000 : ℝ) * x +
      (-531024 / 125 : ℝ) * x ^ 2 + (-35592 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((254711347926153447 / 1250000000000000000 : ℝ) +
      (24979185544226126511 / 125000000000000000 : ℝ) * x +
      (5247823906937619 / 31250000000000 : ℝ) * x ^ 2 +
      (107950841695239 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((701512729 / 50000000 : ℝ) + (4073 / 625 : ℝ) * x + (6393 / 625 : ℝ) * t +
      (971 / 1250 : ℝ) * x ^ 2 + (2131 / 625 : ℝ) * x * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((54 / 125 : ℝ) * x ^ 2 + (108 / 125 : ℝ) * x * t + (54 / 125 : ℝ) * t ^ 2 +
        (6 / 125 : ℝ) * x ^ 3 + (18 / 125 : ℝ) * x ^ 2 * t + (18 / 125 : ℝ) * x * t ^ 2 +
        (6 / 125 : ℝ) * t ^ 3) -
        ((20914797 / 2500000 : ℝ) + (4811599 / 2500000 : ℝ) * x + (4811599 / 2500000 : ℝ) * t))
            := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((274882343908773157 / 125000000000000000 : ℝ) +
      (474368571873297719 / 125000000000000000 : ℝ) * x +
      (938368571873297719 / 125000000000000000 : ℝ) * t +
      (8673376618399 / 6250000000000 : ℝ) * x ^ 2 +
      (14473376618399 / 3125000000000 : ℝ) * x * t +
      (14473376618399 / 6250000000000 : ℝ) * t ^ 2 + (424264068711 / 6250000000000 : ℝ) * x ^ 3 +
      (1272792206133 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 6250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-178770476617 / 50000000 : ℝ) + (-895048 / 625 : ℝ) * x + (-177852 / 125 : ℝ) * t +
      (-90373 / 625 : ℝ) * x ^ 2 + (-177852 / 625 : ℝ) * x * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((1683185267 / 500000 : ℝ) + (4642385267 / 2500000 : ℝ) * x +
        (4615185267 / 2500000 : ℝ) * t + (44592 / 125 : ℝ) * x ^ 2 + (88232 / 125 : ℝ) * x * t +
        (8796 / 25 : ℝ) * t ^ 2 + (24 : ℝ) * x ^ 3 + (8864 / 125 : ℝ) * x ^ 2 * t +
        (8796 / 125 : ℝ) * x * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((59267866640276960279 / 50000000000000000 : ℝ) +
      (298513220633807360279 / 250000000000000000 : ℝ) * x +
      (296981759744160960279 / 250000000000000000 : ℝ) * t +
      (281175069832519 / 781250000000 : ℝ) * x ^ 2 +
      (1115106137937873 / 1562500000000 : ℝ) * x * t +
      (222059562365163 / 625000000000 : ℝ) * t ^ 2 + (424264068711 / 12500000000 : ℝ) * x ^ 3 +
      (39173715677649 / 390625000000 : ℝ) * x ^ 2 * t +
      (310985562365163 / 3125000000000 : ℝ) * x * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2)
          1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
          x + 0 + 2) =
      ((-3571843969953 / 25000000 : ℝ) + (-21804735801 / 312500 : ℝ) * x +
      (-6977754 / 625 : ℝ) * x ^ 2 + (-576 : ℝ) * x ^ 3) +
      √2 * (((1262839347331 / 12500000 : ℝ) + (61849819403 / 1250000 : ℝ) * x +
        (5009116 / 625 : ℝ) * x ^ 2 + (432 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-5049555801 / 125000 : ℝ) + (-13927155801 / 625000 : ℝ) * x +
      (-535104 / 125 : ℝ) * x ^ 2 + (-288 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((254711347926153447 / 1250000000000000000 : ℝ) +
      (24991022585777666511 / 125000000000000000 : ℝ) * x +
      (2655144567114123 / 15625000000000 : ℝ) * x ^ 2 + (218376618399 / 6250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((1437392729 / 50000000 : ℝ) + (8234 / 625 : ℝ) * x + (8524 / 625 : ℝ) * t +
      (1551 / 1250 : ℝ) * x ^ 2 + (2131 / 625 : ℝ) * x * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((72 / 125 : ℝ) * x ^ 2 + (144 / 125 : ℝ) * x * t + (72 / 125 : ℝ) * t ^ 2 +
        (6 / 125 : ℝ) * x ^ 3 + (18 / 125 : ℝ) * x ^ 2 * t + (18 / 125 : ℝ) * x * t ^ 2 +
        (6 / 125 : ℝ) * t ^ 3) -
        ((6131599 / 625000 : ℝ) + (2291599 / 2500000 : ℝ) * x + (2291599 / 2500000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((464800932381217719 / 31250000000000000 : ℝ) +
      (1484759480733177719 / 125000000000000000 : ℝ) * x +
      (1542759480733177719 / 125000000000000000 : ℝ) * t +
      (3211542206133 / 1562500000000 : ℝ) * x ^ 2 + (3936542206133 / 781250000000 : ℝ) * x * t +
      (3936542206133 / 1562500000000 : ℝ) * t ^ 2 + (424264068711 / 6250000000000 : ℝ) * x ^ 3 +
      (1272792206133 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 6250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-114396476617 / 50000000 : ℝ) + (-1424263 / 1250 : ℝ) * x + (-711408 / 625 : ℝ) * t +
      (-179299 / 1250 : ℝ) * x ^ 2 + (-177852 / 625 : ℝ) * x * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((1151345267 / 625000 : ℝ) + (3030545267 / 2500000 : ℝ) * x +
        (3027825267 / 2500000 : ℝ) * t + (35354 / 125 : ℝ) * x ^ 2 + (70402 / 125 : ℝ) * x * t +
        (35184 / 125 : ℝ) * t ^ 2 + (2966 / 125 : ℝ) * x ^ 3 + (1766 / 25 : ℝ) * x ^ 2 * t +
        (8796 / 125 : ℝ) * x * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((19829213384940880279 / 62500000000000000 : ℝ) +
      (143731221796761280279 / 250000000000000000 : ℝ) * x +
      (143635955707796640279 / 250000000000000000 : ℝ) * t +
      (1603410314201449 / 6250000000000 : ℝ) * x ^ 2 +
      (3199653160898637 / 6250000000000 : ℝ) * x * t +
      (199828062365163 / 781250000000 : ℝ) * t ^ 2 +
      (209727871299471 / 6250000000000 : ℝ) * x ^ 3 +
      (124875057557271 / 1250000000000 : ℝ) * x ^ 2 * t +
      (310985562365163 / 3125000000000 : ℝ) * x * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-3563822449953 / 25000000 : ℝ) + (-21675515301 / 312500 : ℝ) * x +
      (-6915771 / 625 : ℝ) * x ^ 2 + (-71184 / 125 : ℝ) * x ^ 3) +
      √2 * (((1260002307331 / 12500000 : ℝ) + (61482111403 / 1250000 : ℝ) * x +
        (4964054 / 625 : ℝ) * x ^ 2 + (53388 / 125 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-5037315801 / 125000 : ℝ) + (-13843515801 / 625000 : ℝ) * x +
      (-530208 / 125 : ℝ) * x ^ 2 + (-35592 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((112666849307673447 / 1250000000000000000 : ℝ) +
      (24677458526582870511 / 125000000000000000 : ℝ) * x +
      (5223074556852399 / 31250000000000 : ℝ) * x ^ 2 +
      (107950841695239 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (x + x ^ 2) (-1) (2 + x + 2) =
      ((18311429601 / 25000000 : ℝ) + (78849797 / 312500 : ℝ) * x + (5319 / 625 : ℝ) * x ^ 2 +
      (-144 / 125 : ℝ) * x ^ 3) +
      √2 * (((108 / 125 : ℝ) * x ^ 3) -
        ((6472637837 / 12500000 : ℝ) + (220400391 / 1250000 : ℝ) * x + (3006 / 625 : ℝ) * x ^ 2))
            := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((18394797 / 156250 : ℝ) + (6874797 / 625000 : ℝ) * x + (-864 / 125 : ℝ)
        * x ^ 2 +
      (-72 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((101129352032611397 / 625000000000000000 : ℝ) +
      (185298294697255471 / 62500000000000000 : ℝ) * x +
      (26696850787143 / 15625000000000 : ℝ) * x ^ 2 + (218376618399 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((1437392729 / 50000000 : ℝ) + (7364 / 625 : ℝ) * x + (8524 / 625 : ℝ) * t +
      (971 / 1250 : ℝ) * x ^ 2 + (2131 / 625 : ℝ) * x * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((72 / 125 : ℝ) * x ^ 2 + (144 / 125 : ℝ) * x * t + (72 / 125 : ℝ) * t ^ 2 +
        (6 / 125 : ℝ) * x ^ 3 + (18 / 125 : ℝ) * x ^ 2 * t + (18 / 125 : ℝ) * x * t ^ 2 +
        (6 / 125 : ℝ) * t ^ 3) -
        ((6131599 / 625000 : ℝ) + (2291599 / 2500000 : ℝ) * x + (2291599 / 2500000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((464800932381217719 / 31250000000000000 : ℝ) +
      (1310759480733177719 / 125000000000000000 : ℝ) * x +
      (1542759480733177719 / 125000000000000000 : ℝ) * t +
      (2486542206133 / 1562500000000 : ℝ) * x ^ 2 + (3936542206133 / 781250000000 : ℝ) * x * t +
      (3936542206133 / 1562500000000 : ℝ) * t ^ 2 + (424264068711 / 6250000000000 : ℝ) * x ^ 3 +
      (1272792206133 / 6250000000000 : ℝ) * x ^ 2 * t +
      (1272792206133 / 6250000000000 : ℝ) * x * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-114396476617 / 50000000 : ℝ) + (-714302 / 625 : ℝ) * x + (-711408 / 625 : ℝ) * t +
      (-90373 / 625 : ℝ) * x ^ 2 + (-177852 / 625 : ℝ) * x * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((1151345267 / 625000 : ℝ) + (3038705267 / 2500000 : ℝ) * x +
        (3027825267 / 2500000 : ℝ) * t + (35592 / 125 : ℝ) * x ^ 2 + (70504 / 125 : ℝ) * x * t +
        (35184 / 125 : ℝ) * t ^ 2 + (24 : ℝ) * x ^ 3 + (8864 / 125 : ℝ) * x ^ 2 * t +
        (8796 / 125 : ℝ) * x * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((19829213384940880279 / 62500000000000000 : ℝ) +
      (144017020063655200279 / 250000000000000000 : ℝ) * x +
      (143635955707796640279 / 250000000000000000 : ℝ) * t +
      (403251113898413 / 1562500000000 : ℝ) * x ^ 2 +
      (801716412516681 / 1562500000000 : ℝ) * x * t +
      (199828062365163 / 781250000000 : ℝ) * t ^ 2 + (424264068711 / 12500000000 : ℝ) * x ^ 3 +
      (39173715677649 / 390625000000 : ℝ) * x ^ 2 * t +
      (310985562365163 / 3125000000000 : ℝ) * x * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) 1 (2 + x +
          1 + 2) =
      ((-3563822449953 / 25000000 : ℝ) + (-21725649801 / 312500 : ℝ) * x +
      (-6961434 / 625 : ℝ) * x ^ 2 + (-576 : ℝ) * x ^ 3) +
      √2 * (((1260002307331 / 12500000 : ℝ) + (61623963403 / 1250000 : ℝ) * x +
        (4996876 / 625 : ℝ) * x ^ 2 + (432 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-5037315801 / 125000 : ℝ) + (-13874115801 / 625000 : ℝ) * x +
      (-533472 / 125 : ℝ) * x ^ 2 + (-288 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((112666849307673447 / 1250000000000000000 : ℝ) +
      (24684560751513794511 / 125000000000000000 : ℝ) * x +
      (2630395217028903 / 15625000000000 : ℝ) * x ^ 2 + (218376618399 / 6250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (4 * x + 2 * x ^ 2) (-1) (2 +
          x + 2) =
      ((18311429601 / 25000000 : ℝ) + (71019797 / 312500 : ℝ) * x + (99 / 625 : ℝ) * x ^ 2 +
      (-144 / 125 : ℝ) * x ^ 3) +
      √2 * (((474 / 625 : ℝ) * x ^ 2 + (108 / 125 : ℝ) * x ^ 3) -
        ((6472637837 / 12500000 : ℝ) + (199520391 / 1250000 : ℝ) * x)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((18394797 / 156250 : ℝ) + (6874797 / 625000 : ℝ) * x + (-864 / 125 : ℝ)
        * x ^ 2 +
      (-72 / 125 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((101129352032611397 / 625000000000000000 : ℝ) +
      (95737253821975471 / 62500000000000000 : ℝ) * x +
      (38466861428169 / 31250000000000 : ℝ) * x ^ 2 + (218376618399 / 3125000000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1378640186901 / 15625000 : ℝ) + (-7159122501 / 156250 : ℝ) * x +
        (-48028529 / 6250 : ℝ) * x ^ 2 + (-51552 / 125 : ℝ) * x ^ 3) +
        √2 * (((487538658573 / 7812500 : ℝ) + (10165036571 / 312500 : ℝ) * x +
          (17254287 / 3125 : ℝ) * x ^ 2 + (38306 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-209630088249 / 9765625 : ℝ) + (-3805318674 / 390625 : ℝ) * x +
        (-22941669 / 15625 : ℝ) * x ^ 2 + (-45216 / 625 : ℝ) * x ^ 3) +
        √2 * (((592930874391 / 39062500 : ℝ) + (10777763513 / 1562500 : ℝ) * x +
          (16376274 / 15625 : ℝ) * x ^ 2 + (33598 / 625 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-439882871291 / 10000000 : ℝ) + (-2651394009 / 125000 : ℝ) * x +
        (-20923319 / 6250 : ℝ) * x ^ 2 + (-106992 / 625 : ℝ) * x ^ 3) +
        √2 * (((38878446717 / 1250000 : ℝ) + (939474641 / 62500 : ℝ) * x +
          (14977989 / 6250 : ℝ) * x ^ 2 + (79501 / 625 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((16368968311347069801 / 781250000000000000 : ℝ) +
        (5728757869523943327 / 31250000000000000 : ℝ) * x +
        (38698218442438019 / 312500000000000 : ℝ) * x ^ 2 +
        (131043236007261 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1053111565511426667 / 3906250000000000000 : ℝ) +
        (2078463610113580581 / 156250000000000000 : ℝ) * x +
        (10893989594360469 / 781250000000000 : ℝ) * x ^ 2 +
        (114937363425363 / 31250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-25381115247433920053435309 / 312500000000000000 : ℝ) +
      (-3492623089647497708631 / 78125000000000 : ℝ) * x +
      (-25220634747517035507 / 3906250000000 : ℝ) * x ^ 2 +
      (57909434365293 / 78125000 : ℝ) * x ^ 3 + (60552274806927 / 195312500 : ℝ) * x ^ 4 +
      (62398123434 / 1953125 : ℝ) * x ^ 5 + (436819974 / 390625 : ℝ) * x ^ 6) +
      √2 * (((1121697421109330517352251 / 19531250000000000 : ℝ) +
        (246968770986302832991 / 7812500000000 : ℝ) * x +
        (17835820935719147883 / 3906250000000 : ℝ) * x ^ 2) -
        ((1636915095681233 / 3125000000 : ℝ) * x ^ 3 + (42795866779413 / 195312500 : ℝ) * x ^ 4 +
        (44084566718 / 1953125 : ℝ) * x ^ 5 + (308498976 / 390625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-98314989736984671163437 / 4882812500000000 : ℝ) +
      (-52968191389573889541 / 4882812500000 : ℝ) * x +
      (-701668734915795451 / 488281250000 : ℝ) * x ^ 2 +
      (439687812311019 / 1953125000 : ℝ) * x ^ 3 + (16029127425973 / 195312500 : ℝ) * x ^ 4 +
      (16253982981 / 1953125 : ℝ) * x ^ 5 + (114615939 / 390625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((284364834485077517434839487 / 1953125000000000000000000000 : ℝ) +
          (427644593025705672527214867 / 781250000000000000000000 : ℝ) * x +
          (302511577976739843827396271 / 390625000000000000000000 : ℝ) * x ^ 2 +
          (71492291738246307959273 / 156250000000000000000 : ℝ) * x ^ 3 +
          (1488979683672181235853 / 9765625000000000000 : ℝ) * x ^ 4 +
          (1328282243960878279 / 48828125000000000 : ℝ) * x ^ 5 +
          (838340875715433 / 610351562500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-416009034 / 15625 : ℝ) * X ^ 2 + (-76934628 / 3125 : ℝ) * X * Y +
      (-452053062 / 78125 : ℝ) * Y ^ 2 + (-1230644034 / 78125 : ℝ) * x * X ^ 2 +
      (-209603628 / 15625 : ℝ) * x * X * Y + (-1139653062 / 390625 : ℝ) * x * Y ^ 2 +
      (-1947816 / 625 : ℝ) * x ^ 2 * X ^ 2 + (-1596312 / 625 : ℝ) * x ^ 2 * X * Y +
      (-333072 / 625 : ℝ) * x ^ 2 * Y ^ 2 + (-25776 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-106992 / 625 : ℝ) * x ^ 3 * X * Y + (-22608 / 625 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5268214943 / 3125000 : ℝ) + (-4260259 / 6250 : ℝ) * x + (-426922 / 625 : ℝ) *
      t +
        (-84787 / 1250 : ℝ) * x ^ 2 + (-426922 / 3125 : ℝ) * x * t +
        (-213461 / 3125 : ℝ) * t ^ 2) +
        √2 * (((23111613 / 12500 : ℝ) + (68369113 / 62500 : ℝ) * x + (68586613 / 62500 : ℝ) * t +
          (27053 / 125 : ℝ) * x ^ 2 + (54483 / 125 : ℝ) * x * t + (5457 / 25 : ℝ) * t ^ 2 +
          (358 / 25 : ℝ) * x ^ 3 + (5428 / 125 : ℝ) * x ^ 2 * t + (5457 / 125 : ℝ) * x * t ^ 2 +
          (1819 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-929996007 / 1953125 : ℝ) + (-581286 / 3125 : ℝ) * x + (-23142 / 125 : ℝ) * t +
        (-58767 / 3125 : ℝ) * x ^ 2 + (-23142 / 625 : ℝ) * x * t + (-11571 / 625 : ℝ) * t ^ 2) +
        √2 * (((25114059 / 62500 : ℝ) + (63314059 / 312500 : ℝ) * x + (62864059 / 312500 : ℝ) * t +
          (4626 / 125 : ℝ) * x ^ 2 + (9096 / 125 : ℝ) * x * t + (906 / 25 : ℝ) * t ^ 2 +
          (314 / 125 : ℝ) * x ^ 3 + (918 / 125 : ℝ) * x ^ 2 * t + (906 / 125 : ℝ) * x * t ^ 2 +
          (302 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1865748913 / 2000000 : ℝ) + (-1856331 / 5000 : ℝ) * x + (-185721 / 500 : ℝ) *
      t +
        (-46357 / 1250 : ℝ) * x ^ 2 + (-185721 / 2500 : ℝ) * x * t +
        (-185721 / 5000 : ℝ) * t ^ 2) +
        √2 * (((2137073 / 2500 : ℝ) + (5822323 / 12500 : ℝ) * x + (5809573 / 12500 : ℝ) * t +
          (22171 / 250 : ℝ) * x ^ 2 + (44121 / 250 : ℝ) * x * t + (4407 / 50 : ℝ) * t ^ 2 +
          (743 / 125 : ℝ) * x ^ 3 + (2212 / 125 : ℝ) * x ^ 2 * t + (4407 / 250 : ℝ) * x * t ^ 2 +
          (1469 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1161189678084680281 / 1250000000000000 : ℝ) +
        (5408593685180707781 / 6250000000000000 : ℝ) * x +
        (5430391830162255281 / 6250000000000000 : ℝ) * t +
        (2978001950279561 / 12500000000000 : ℝ) * x ^ 2 +
        (5997371751860471 / 12500000000000 : ℝ) * x * t +
        (600967540985309 / 2500000000000 : ℝ) * t ^ 2 +
        (25314422766423 / 1250000000000 : ℝ) * x ^ 3 +
        (191908780413609 / 3125000000000 : ℝ) * x ^ 2 * t +
        (771736340985309 / 12500000000000 : ℝ) * x * t ^ 2 +
        (257245446995103 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((575677061996035983 / 6250000000000000 : ℝ) +
        (3141100092649435983 / 31250000000000000 : ℝ) * x +
        (3104820482342785983 / 31250000000000000 : ℝ) * t +
        (209573596976181 / 6250000000000 : ℝ) * x ^ 2 +
        (102941082041469 / 1562500000000 : ℝ) * x * t +
        (40921874375361 / 1250000000000 : ℝ) * t ^ 2 +
        (22203152929209 / 6250000000000 : ℝ) * x ^ 3 +
        (64912402512783 / 6250000000000 : ℝ) * x ^ 2 * t +
        (64063874375361 / 6250000000000 : ℝ) * x * t ^ 2 +
        (21354624791787 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-538853397899949536277 / 12500000000000000 : ℝ) +
      (-59014104271730987 / 3125000000000 : ℝ) * x + (-5951969843571161 / 312500000000 : ℝ) * t +
      (101862723416869 / 156250000000 : ℝ) * x ^ 2 +
      (1698963723878839 / 1562500000000 : ℝ) * x * t +
      (1487362519928839 / 3125000000000 : ℝ) * t ^ 2 + (28186753089 / 15625000 : ℝ) * x ^ 3 +
      (831575918449 / 156250000 : ℝ) * x ^ 2 * t + (1639323965889 / 312500000 : ℝ) * x * t ^ 2 +
      (54269664727 / 31250000 : ℝ) * t ^ 3 + (3228315191 / 7812500 : ℝ) * x ^ 4 +
      (12820717471 / 7812500 : ℝ) * x ^ 3 * t + (380734289437 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
      (251924864727 / 156250000 : ℝ) * x * t ^ 3 + (251224664727 / 625000000 : ℝ) * t ^ 4 +
      (604258 / 15625 : ℝ) * x ^ 5 + (3019858 / 15625 : ℝ) * x ^ 4 * t +
      (5994633 / 15625 : ℝ) * x ^ 3 * t ^ 2 + (5945994 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (2957826 / 15625 : ℝ) * x * t ^ 4 + (118173 / 3125 : ℝ) * t ^ 5 +
      (20022 / 15625 : ℝ) * x ^ 6 + (24232 / 3125 : ℝ) * x ^ 5 * t +
      (301594 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (398578 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (593199 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (118173 / 15625 : ℝ) * x * t ^ 5 +
      (39391 / 31250 : ℝ) * t ^ 6) +
      √2 * (((11595725990647381 / 312500000000 : ℝ) + (36759207800477631 / 1562500000000 : ℝ) * x +
        (37088444733529881 / 1562500000000 : ℝ) * t +
        (177409785588071 / 31250000000 : ℝ) * x ^ 2 +
        (364877531182381 / 31250000000 : ℝ) * x * t + (37084271491459 / 6250000000 : ℝ) * t ^ 2 +
        (79715846279 / 125000000 : ℝ) * x ^ 3 + (8100210658007 / 3906250000 : ℝ) * x ^ 2 * t +
        (68154845691459 / 31250000000 : ℝ) * x * t ^ 2 +
        (23183105497153 / 31250000000 : ℝ) * t ^ 3 + (55088499 / 1562500 : ℝ) * x ^ 4 +
        (265213547 / 1562500 : ℝ) * x ^ 3 * t + (449789787 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (160001107 / 781250 : ℝ) * x * t ^ 3 + (6493009 / 125000 : ℝ) * t ^ 4 +
        (93106 / 78125 : ℝ) * x ^ 5 + (5874657 / 781250 : ℝ) * x ^ 4 * t +
        (27816809 / 1562500 : ℝ) * x ^ 3 * t ^ 2 + (30915633 / 1562500 : ℝ) * x ^ 2 * t ^ 3 +
        (6493009 / 625000 : ℝ) * x * t ^ 4 + (6493009 / 3125000 : ℝ) * t ^ 5) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4770643275521 / 390625000 : ℝ) + (17408411645521 / 976562500 : ℝ) * x +
      (17876912188021 / 976562500 : ℝ) * t + (82467844536771 / 9765625000 : ℝ) * x ^ 2 +
      (84888853940521 / 4882812500 : ℝ) * x * t + (85689097213021 / 9765625000 : ℝ) * t ^ 2 +
      (38140210671 / 19531250 : ℝ) * x ^ 3 + (116986845757 / 19531250 : ℝ) * x ^ 2 * t +
      (118202399721 / 19531250 : ℝ) * x * t ^ 2 + (3943456151 / 1953125 : ℝ) * t ^ 3 +
      (2003908589 / 7812500 : ℝ) * x ^ 4 + (20219389721 / 19531250 : ℝ) * x ^ 3 * t +
      (2431015823 / 1562500 : ℝ) * x ^ 2 * t ^ 2 + (10120181151 / 9765625 : ℝ) * x * t ^ 3 +
      (10098299901 / 39062500 : ℝ) * t ^ 4 + (302129 / 15625 : ℝ) * x ^ 5 +
      (1509929 / 15625 : ℝ) * x ^ 4 * t + (5994633 / 31250 : ℝ) * x ^ 3 * t ^ 2 +
      (2972997 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (1478913 / 15625 : ℝ) * x * t ^ 4 +
      (118173 / 6250 : ℝ) * t ^ 5 + (10011 / 15625 : ℝ) * x ^ 6 +
      (12116 / 3125 : ℝ) * x ^ 5 * t + (150797 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
      (199289 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (593199 / 62500 : ℝ) * x ^ 2 * t ^ 4 +
      (118173 / 31250 : ℝ) * x * t ^ 5 + (39391 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((292749801400109157959565297 / 31250000000000000000000 : ℝ) +
          (2247831807754706922400834547 / 156250000000000000000000 : ℝ) * x +
          (2269113233151235339385217797 / 156250000000000000000000 : ℝ) * t +
          (27126786955917757428648827 / 3125000000000000000000 : ℝ) * x ^ 2 +
          (54999402767978257218860297 / 3125000000000000000000 : ℝ) * x * t +
          (5541980473369014341879783 / 625000000000000000000 : ℝ) * t ^ 2 +
          (33822925565556389892123 / 12500000000000000000 : ℝ) * x ^ 3 +
          (3224482573183252123439659 / 390625000000000000000 : ℝ) * x ^ 2 * t +
          (26031790370699587827279783 / 3125000000000000000000 : ℝ) * x * t ^ 2 +
          (8705552693892827402293261 / 3125000000000000000000 : ℝ) * t ^ 3 +
          (72356994061640618263 / 156250000000000000 : ℝ) * x ^ 4 +
          (293921208929165342639 / 156250000000000000 : ℝ) * x ^ 3 * t +
          (444344171136091351519 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (148590005914861354359 / 78125000000000000 : ℝ) * x * t ^ 3 +
          (5942743433379047133 / 12500000000000000 : ℝ) * t ^ 4 +
          (157648088396901061 / 3906250000000000 : ℝ) * x ^ 5 +
          (15930091960367185709 / 78125000000000000 : ℝ) * x ^ 4 * t +
          (63880220854965587733 / 156250000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (63832070747785353021 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (12749554138839047133 / 62500000000000000 : ℝ) * x * t ^ 4 +
          (12735550138839047133 / 312500000000000000 : ℝ) * t ^ 5 + (20022 / 15625 : ℝ) * x ^ 6 +
          (24232 / 3125 : ℝ) * x ^ 5 * t + (301594 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
          (398578 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (593199 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
          (118173 / 15625 : ℝ) * x * t ^ 5 + (39391 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) ((3 + x) * x) (3 + x + 2 + t) X Y = X
      ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^
          2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-114699436487 / 1562500 : ℝ) + (-597135113 / 15625 : ℝ) * x +
        (-4009443 / 625 : ℝ) * x ^ 2 + (-8592 / 25 : ℝ) * x ^ 3) +
        √2 * (((40559136129 / 781250 : ℝ) + (848370057 / 31250 : ℝ) * x +
          (2889212 / 625 : ℝ) * x ^ 2 + (6444 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-35193482376 / 1953125 : ℝ) + (-636757554 / 78125 : ℝ) * x +
        (-3833406 / 3125 : ℝ) * x ^ 2 + (-7536 / 125 : ℝ) * x ^ 3) +
        √2 * (((24886224534 / 1953125 : ℝ) + (902008131 / 156250 : ℝ) * x +
          (2741004 / 3125 : ℝ) * x ^ 2 + (5652 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-36755965017 / 1000000 : ℝ) + (-221535837 / 12500 : ℝ) * x +
        (-1747473 / 625 : ℝ) * x ^ 2 + (-17832 / 125 : ℝ) * x ^ 3) +
        √2 * (((12994562099 / 500000 : ℝ) + (39263211 / 3125 : ℝ) * x + (1253717 / 625 : ℝ) * x ^
            2 +
          (13374 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((956214814286186573 / 78125000000000000 : ℝ) +
        (550621451800995509 / 3125000000000000 : ℝ) * x +
        (1912994874053811 / 15625000000000 : ℝ) * x ^ 2 +
        (13029804897807 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((47693808391659279 / 97656250000000000 : ℝ) +
        (211702422821563047 / 15625000000000000 : ℝ) * x +
        (1073975782760487 / 78125000000000 : ℝ) * x ^ 2 +
        (11428376362881 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-175437382061795466514381 / 3125000000000000 : ℝ) +
      (-4814567834026299741 / 156250000000 : ℝ) * x +
      (-173536395167534363 / 39062500000 : ℝ) * x ^ 2 + (1011628702323 / 1953125 : ℝ) * x ^ 3 +
      (422501343143 / 1953125 : ℝ) * x ^ 4 + (1746777096 / 78125 : ℝ) * x ^ 5 +
      (12253464 / 15625 : ℝ) * x ^ 6) +
      √2 * (((31013242158398827735479 / 781250000000000 : ℝ) +
        (340445947490304537 / 15625000000 : ℝ) * x +
        (122727530669531943 / 39062500000 : ℝ) * x ^ 2) -
        ((11435640955713 / 31250000 : ℝ) * x ^ 3 + (298547992023 / 1953125 : ℝ) * x ^ 4 +
        (1233677208 / 78125 : ℝ) * x ^ 5 + (8649504 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-10889013423378586618493 / 781250000000000 : ℝ) +
      (-145585674234177741 / 19531250000 : ℝ) * x +
      (-18883352539002551 / 19531250000 : ℝ) * x ^ 2 + (2538455174643 / 15625000 : ℝ) * x ^ 3 +
      (113012208427 / 1953125 : ℝ) * x ^ 4 + (458433684 / 78125 : ℝ) * x ^ 5 +
      (3243564 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((215802380735842846662832523 / 78125000000000000000000000 : ℝ) +
          (649279206356620694347269 / 1562500000000000000000 : ℝ) * x +
          (2654318149783733053778491 / 3906250000000000000000 : ℝ) * x ^ 2 +
          (681035154524522856153 / 1562500000000000000 : ℝ) * x ^ 3 +
          (14536190137867355263 / 97656250000000000 : ℝ) * x ^ 4 +
          (13087855295673531 / 488281250000000 : ℝ) * x ^ 5 +
          (33153336468657 / 24414062500000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 +
          x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-69073839 / 3125 : ℝ) * X ^ 2 + (-12853038 / 625 : ℝ) * X * Y +
      (-75882177 / 15625 : ℝ) * Y ^ 2 + (-204846339 / 15625 : ℝ) * x * X ^ 2 +
      (-34964538 / 3125 : ℝ) * x * X * Y + (-190482177 / 78125 : ℝ) * x * Y ^ 2 +
      (-324636 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-266052 / 125 : ℝ) * x ^ 2 * X * Y +
      (-55512 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-4296 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-17832 / 125 : ℝ) * x ^ 3 * X * Y + (-3768 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5259253943 / 3125000 : ℝ) + (-4260259 / 6250 : ℝ) * x + (-426922 / 625 : ℝ) *
      t +
        (-84787 / 1250 : ℝ) * x ^ 2 + (-426922 / 3125 : ℝ) * x * t +
        (-213461 / 3125 : ℝ) * t ^ 2) +
        √2 * (((23024613 / 12500 : ℝ) + (68282113 / 62500 : ℝ) * x + (68499613 / 62500 : ℝ) * t +
          (27053 / 125 : ℝ) * x ^ 2 + (54483 / 125 : ℝ) * x * t + (5457 / 25 : ℝ) * t ^ 2 +
          (358 / 25 : ℝ) * x ^ 3 + (5428 / 125 : ℝ) * x ^ 2 * t + (5457 / 125 : ℝ) * x * t ^ 2 +
          (1819 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-933416007 / 1953125 : ℝ) + (-581286 / 3125 : ℝ) * x + (-23142 / 125 : ℝ) * t +
        (-58767 / 3125 : ℝ) * x ^ 2 + (-23142 / 625 : ℝ) * x * t + (-11571 / 625 : ℝ) * t ^ 2) +
        √2 * (((25294059 / 62500 : ℝ) + (63494059 / 312500 : ℝ) * x + (63044059 / 312500 : ℝ) * t +
          (4626 / 125 : ℝ) * x ^ 2 + (9096 / 125 : ℝ) * x * t + (906 / 25 : ℝ) * t ^ 2 +
          (314 / 125 : ℝ) * x ^ 3 + (918 / 125 : ℝ) * x ^ 2 * t + (906 / 125 : ℝ) * x * t ^ 2 +
          (302 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1865045713 / 2000000 : ℝ) + (-1856331 / 5000 : ℝ) * x + (-185721 / 500 : ℝ) *
      t +
        (-46357 / 1250 : ℝ) * x ^ 2 + (-185721 / 2500 : ℝ) * x * t +
        (-185721 / 5000 : ℝ) * t ^ 2) +
        √2 * (((2142173 / 2500 : ℝ) + (5827423 / 12500 : ℝ) * x + (5814673 / 12500 : ℝ) * t +
          (22171 / 250 : ℝ) * x ^ 2 + (44121 / 250 : ℝ) * x * t + (4407 / 50 : ℝ) * t ^ 2 +
          (743 / 125 : ℝ) * x ^ 3 + (2212 / 125 : ℝ) * x ^ 2 * t + (4407 / 250 : ℝ) * x * t ^ 2 +
          (1469 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1152470420092061281 / 1250000000000000 : ℝ) +
        (5396290027188088781 / 6250000000000000 : ℝ) * x +
        (5418088172169636281 / 6250000000000000 : ℝ) * t +
        (2978001950279561 / 12500000000000 : ℝ) * x ^ 2 +
        (5997371751860471 / 12500000000000 : ℝ) * x * t +
        (600967540985309 / 2500000000000 : ℝ) * t ^ 2 +
        (25314422766423 / 1250000000000 : ℝ) * x ^ 3 +
        (191908780413609 / 3125000000000 : ℝ) * x ^ 2 * t +
        (771736340985309 / 12500000000000 : ℝ) * x * t ^ 2 +
        (257245446995103 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((590188906118695983 / 6250000000000000 : ℝ) +
        (3166555936772095983 / 31250000000000000 : ℝ) * x +
        (3130276326465445983 / 31250000000000000 : ℝ) * t +
        (209573596976181 / 6250000000000 : ℝ) * x ^ 2 +
        (102941082041469 / 1562500000000 : ℝ) * x * t +
        (40921874375361 / 1250000000000 : ℝ) * t ^ 2 +
        (22203152929209 / 6250000000000 : ℝ) * x ^ 3 +
        (64912402512783 / 6250000000000 : ℝ) * x ^ 2 * t +
        (64063874375361 / 6250000000000 : ℝ) * x * t ^ 2 +
        (21354624791787 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-535478114147864552277 / 12500000000000000 : ℝ) +
      (-58395582845870987 / 3125000000000 : ℝ) * x + (-5873380961991161 / 312500000000 : ℝ) * t +
      (106978910996869 / 156250000000 : ℝ) * x ^ 2 +
      (1887334605458839 / 1562500000000 : ℝ) * x * t +
      (1705991401508839 / 3125000000000 : ℝ) * t ^ 2 + (28195675089 / 15625000 : ℝ) * x ^ 3 +
      (834163358449 / 156250000 : ℝ) * x ^ 2 * t + (1647121205889 / 312500000 : ℝ) * x * t ^ 2 +
      (54549744727 / 31250000 : ℝ) * t ^ 3 + (3226773191 / 7812500 : ℝ) * x ^ 4 +
      (12824635471 / 7812500 : ℝ) * x ^ 3 * t + (381053549437 / 156250000 : ℝ) * x ^ 2 * t ^ 2 +
      (252204944727 / 156250000 : ℝ) * x * t ^ 3 + (251504744727 / 625000000 : ℝ) * t ^ 4 +
      (604258 / 15625 : ℝ) * x ^ 5 + (3019858 / 15625 : ℝ) * x ^ 4 * t +
      (5994633 / 15625 : ℝ) * x ^ 3 * t ^ 2 + (5945994 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (2957826 / 15625 : ℝ) * x * t ^ 4 + (118173 / 3125 : ℝ) * t ^ 5 +
      (20022 / 15625 : ℝ) * x ^ 6 + (24232 / 3125 : ℝ) * x ^ 5 * t +
      (301594 / 15625 : ℝ) * x ^ 4 * t ^ 2 + (398578 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (593199 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (118173 / 15625 : ℝ) * x * t ^ 5 +
      (39391 / 31250 : ℝ) * t ^ 6) +
      √2 * (((11469972207426481 / 312500000000 : ℝ) + (36198335367256731 / 1562500000000 : ℝ) * x +
        (36497867350308981 / 1562500000000 : ℝ) * t +
        (174937696788071 / 31250000000 : ℝ) * x ^ 2 +
        (359418467782381 / 31250000000 : ℝ) * x * t + (36526483171459 / 6250000000 : ℝ) * t ^ 2 +
        (79130554919 / 125000000 : ℝ) * x ^ 3 + (8035437943007 / 3906250000 : ℝ) * x ^ 2 * t +
        (67597057371459 / 31250000000 : ℝ) * x * t ^ 2 +
        (22997176057153 / 31250000000 : ℝ) * t ^ 3 + (55088499 / 1562500 : ℝ) * x ^ 4 +
        (265213547 / 1562500 : ℝ) * x ^ 3 * t + (449789787 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (160001107 / 781250 : ℝ) * x * t ^ 3 + (6493009 / 125000 : ℝ) * t ^ 4 +
        (93106 / 78125 : ℝ) * x ^ 5 + (5874657 / 781250 : ℝ) * x ^ 4 * t +
        (27816809 / 1562500 : ℝ) * x ^ 3 * t ^ 2 + (30915633 / 1562500 : ℝ) * x ^ 2 * t ^ 3 +
        (6493009 / 625000 : ℝ) * x * t ^ 4 + (6493009 / 3125000 : ℝ) * t ^ 5) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4386387216521 / 390625000 : ℝ) + (17055219649021 / 976562500 : ℝ) * x +
      (17547359254021 / 976562500 : ℝ) * t + (82183750977771 / 9765625000 : ℝ) * x ^ 2 +
      (84730835381521 / 4882812500 : ℝ) * x * t + (85578356779021 / 9765625000 : ℝ) * t ^ 2 +
      (38145786921 / 19531250 : ℝ) * x ^ 3 + (117148560757 / 19531250 : ℝ) * x ^ 2 * t +
      (118446063471 / 19531250 : ℝ) * x * t ^ 2 + (3952208651 / 1953125 : ℝ) * t ^ 3 +
      (2003137589 / 7812500 : ℝ) * x ^ 4 + (20224287221 / 19531250 : ℝ) * x ^ 3 * t +
      (2432612123 / 1562500 : ℝ) * x ^ 2 * t ^ 2 + (10128933651 / 9765625 : ℝ) * x * t ^ 3 +
      (10107052401 / 39062500 : ℝ) * t ^ 4 + (302129 / 15625 : ℝ) * x ^ 5 +
      (1509929 / 15625 : ℝ) * x ^ 4 * t + (5994633 / 31250 : ℝ) * x ^ 3 * t ^ 2 +
      (2972997 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (1478913 / 15625 : ℝ) * x * t ^ 4 +
      (118173 / 6250 : ℝ) * t ^ 5 + (10011 / 15625 : ℝ) * x ^ 6 +
      (12116 / 3125 : ℝ) * x ^ 5 * t + (150797 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
      (199289 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (593199 / 62500 : ℝ) * x ^ 2 * t ^ 4 +
      (118173 / 31250 : ℝ) * x * t ^ 5 + (39391 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((283403740205288245795811997 / 31250000000000000000000 : ℝ) +
          (2199438538865661030187081247 / 156250000000000000000000 : ℝ) * x +
          (2224887419443237174021464497 / 156250000000000000000000 : ℝ) * t +
          (26879504556683459583048827 / 3125000000000000000000 : ℝ) * x ^ 2 +
          (54604116381326488793060297 / 3125000000000000000000 : ℝ) * x * t +
          (5506823068977456590039783 / 625000000000000000000 : ℝ) * t ^ 2 +
          (33747290467631391679803 / 12500000000000000000 : ℝ) * x ^ 3 +
          (3221790927980799449984659 / 390625000000000000000 : ℝ) * x ^ 2 * t +
          (26030879589992030075439783 / 3125000000000000000000 : ℝ) * x * t ^ 2 +
          (8707266300323641485013261 / 3125000000000000000000 : ℝ) * t ^ 3 +
          (72326154061640618263 / 156250000000000000 : ℝ) * x ^ 4 +
          (293999568929165342639 / 156250000000000000 : ℝ) * x ^ 3 * t +
          (444663431136091351519 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (148730045914861354359 / 78125000000000000 : ℝ) * x * t ^ 3 +
          (5948345033379047133 / 12500000000000000 : ℝ) * t ^ 4 +
          (157648088396901061 / 3906250000000000 : ℝ) * x ^ 5 +
          (15930091960367185709 / 78125000000000000 : ℝ) * x ^ 4 * t +
          (63880220854965587733 / 156250000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (63832070747785353021 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (12749554138839047133 / 62500000000000000 : ℝ) * x * t ^ 4 +
          (12735550138839047133 / 312500000000000000 : ℝ) * t ^ 5 + (20022 / 15625 : ℝ) * x ^ 6 +
          (24232 / 3125 : ℝ) * x ^ 5 * t + (301594 / 15625 : ℝ) * x ^ 4 * t ^ 2 +
          (398578 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (593199 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
          (118173 / 15625 : ℝ) * x * t ^ 5 + (39391 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X
      Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-114699436487 / 1562500 : ℝ) + (-594288038 / 15625 : ℝ) * x +
        (-19846332 / 3125 : ℝ) * x ^ 2 + (-42264 / 125 : ℝ) * x ^ 3) +
        √2 * (((40559136129 / 781250 : ℝ) + (844283957 / 31250 : ℝ) * x +
          (14299088 / 3125 : ℝ) * x ^ 2 + (31698 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-35193482376 / 1953125 : ℝ) + (-643309554 / 78125 : ℝ) * x +
        (-3921822 / 3125 : ℝ) * x ^ 2 + (-7824 / 125 : ℝ) * x ^ 3) +
        √2 * (((24886224534 / 1953125 : ℝ) + (911344131 / 156250 : ℝ) * x +
          (2805348 / 3125 : ℝ) * x ^ 2 + (5868 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-36755965017 / 1000000 : ℝ) + (-55494978 / 3125 : ℝ) * x +
        (-1405611 / 500 : ℝ) * x ^ 2 + (-18036 / 125 : ℝ) * x ^ 3) +
        √2 * (((12994562099 / 500000 : ℝ) + (78691447 / 6250 : ℝ) * x + (504337 / 250 : ℝ) * x ^ 2 +
          (13527 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((956214814286186573 / 78125000000000000 : ℝ) +
        (542174648080989809 / 3125000000000000 : ℝ) * x +
        (2347701119513241 / 19531250000000 : ℝ) * x ^ 2 +
        (128187075000213 / 6250000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((47693808391659279 / 97656250000000000 : ℝ) +
        (221612204650195047 / 15625000000000000 : ℝ) * x +
        (1138479719188869 / 78125000000000 : ℝ) * x ^ 2 +
        (11865129599679 / 3125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-175437382061795466514381 / 3125000000000000 : ℝ) +
      (-297116668502889223 / 9765625000 : ℝ) * x +
      (-3169702194818766087 / 781250000000 : ℝ) * x ^ 2 +
      (619083137265431 / 976562500 : ℝ) * x ^ 3 + (35617970086351 / 156250000 : ℝ) * x ^ 4 +
      (8688195252 / 390625 : ℝ) * x ^ 5 + (2284902 / 3125 : ℝ) * x ^ 6) +
      √2 * (((31013242158398827735479 / 781250000000000 : ℝ) +
        (1680769359761518071 / 78125000000 : ℝ) * x +
        (560411801290800033 / 195312500000 : ℝ) * x ^ 2) -
        ((3500073928922109 / 7812500000 : ℝ) * x ^ 3 + (6292876231509 / 39062500 : ℝ) * x ^ 4 +
        (12273358107 / 781250 : ℝ) * x ^ 5 + (1612872 / 3125 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((-10889013423378586618493 / 781250000000000 : ℝ) +
      (-288690873683693813 / 39062500000 : ℝ) * x +
      (-174700813649268591 / 195312500000 : ℝ) * x ^ 2 +
      (725847267018631 / 3906250000 : ℝ) * x ^ 3 + (2355525478607 / 39062500 : ℝ) * x ^ 4 +
      (2276804313 / 390625 : ℝ) * x ^ 5 + (604827 / 3125 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((215802380735842846662832523 / 78125000000000000000000000 : ℝ) +
          (3347576756682082804058827 / 7812500000000000000000 : ℝ) * x +
          (11642119295935722624355821 / 19531250000000000000000 : ℝ) * x ^ 2 +
          (140653925457465878367029 / 390625000000000000000 : ℝ) * x ^ 3 +
          (251080430448875348429 / 1953125000000000000 : ℝ) * x ^ 4 +
          (962050656703839267 / 39062500000000000 : ℝ) * x ^ 5 +
          (24728395106529 / 19531250000000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-69073839 / 3125 : ℝ) * X ^ 2 + (-12853038 / 625 : ℝ) * X * Y +
      (-75882177 / 15625 : ℝ) * Y ^ 2 + (-203758839 / 15625 : ℝ) * x * X ^ 2 +
      (-35092038 / 3125 : ℝ) * x * X * Y + (-192732177 / 78125 : ℝ) * x * Y ^ 2 +
      (-321156 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-268092 / 125 : ℝ) * x ^ 2 * X * Y +
      (-56952 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-21132 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-18036 / 125 : ℝ) * x ^ 3 * X * Y + (-3912 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-5259253943 / 3125000 : ℝ) + (-2122662 / 3125 : ℝ) * x + (-426922 / 625 : ℝ) *
      t +
        (-210474 / 3125 : ℝ) * x ^ 2 + (-426922 / 3125 : ℝ) * x * t +
        (-213461 / 3125 : ℝ) * t ^ 2) +
        √2 * (((23024613 / 12500 : ℝ) + (67919613 / 62500 : ℝ) * x + (68499613 / 62500 : ℝ) * t +
          (26763 / 125 : ℝ) * x ^ 2 + (54338 / 125 : ℝ) * x * t + (5457 / 25 : ℝ) * t ^ 2 +
          (1761 / 125 : ℝ) * x ^ 3 + (5399 / 125 : ℝ) * x ^ 2 * t +
          (5457 / 125 : ℝ) * x * t ^ 2 + (1819 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-933416007 / 1953125 : ℝ) + (-585846 / 3125 : ℝ) * x + (-23142 / 125 : ℝ) * t +
        (-59679 / 3125 : ℝ) * x ^ 2 + (-23142 / 625 : ℝ) * x * t + (-11571 / 625 : ℝ) * t ^ 2) +
        √2 * (((25294059 / 62500 : ℝ) + (64244059 / 312500 : ℝ) * x + (63044059 / 312500 : ℝ) * t +
          (4746 / 125 : ℝ) * x ^ 2 + (9156 / 125 : ℝ) * x * t + (906 / 25 : ℝ) * t ^ 2 +
          (326 / 125 : ℝ) * x ^ 3 + (186 / 25 : ℝ) * x ^ 2 * t + (906 / 125 : ℝ) * x * t ^ 2 +
          (302 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-1865045713 / 2000000 : ℝ) + (-927433 / 2500 : ℝ) * x + (-185721 / 500 : ℝ) * t +
        (-37027 / 1000 : ℝ) * x ^ 2 + (-185721 / 2500 : ℝ) * x * t +
        (-185721 / 5000 : ℝ) * t ^ 2) +
        √2 * (((2142173 / 2500 : ℝ) + (5848673 / 12500 : ℝ) * x + (5814673 / 12500 : ℝ) * t +
          (22341 / 250 : ℝ) * x ^ 2 + (22103 / 125 : ℝ) * x * t + (4407 / 50 : ℝ) * t ^ 2 +
          (1503 / 250 : ℝ) * x ^ 3 + (4441 / 250 : ℝ) * x ^ 2 * t +
          (4407 / 250 : ℝ) * x * t ^ 2 + (1469 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1152470420092061281 / 1250000000000000 : ℝ) +
        (5359959785552176281 / 6250000000000000 : ℝ) * x +
        (5418088172169636281 / 6250000000000000 : ℝ) * t +
        (2942963756970831 / 12500000000000 : ℝ) * x ^ 2 +
        (2988432827603053 / 6250000000000 : ℝ) * x * t +
        (600967540985309 / 2500000000000 : ℝ) * t ^ 2 +
        (249043008333357 / 12500000000000 : ℝ) * x ^ 3 +
        (763533902323563 / 12500000000000 : ℝ) * x ^ 2 * t +
        (771736340985309 / 12500000000000 : ℝ) * x * t ^ 2 +
        (257245446995103 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((590188906118695983 / 6250000000000000 : ℝ) +
        (3227021953949845983 / 31250000000000000 : ℝ) * x +
        (3130276326465445983 / 31250000000000000 : ℝ) * t +
        (216234878350401 / 6250000000000 : ℝ) * x ^ 2 +
        (208003484426493 / 3125000000000 : ℝ) * x * t +
        (40921874375361 / 1250000000000 : ℝ) * t ^ 2 +
        (23051681066631 / 6250000000000 : ℝ) * x ^ 3 +
        (13152186130041 / 1250000000000 : ℝ) * x ^ 2 * t +
        (64063874375361 / 6250000000000 : ℝ) * x * t ^ 2 +
        (21354624791787 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-535478114147864552277 / 12500000000000000 : ℝ) +
      (-28915935777901641 / 1562500000000 : ℝ) * x + (-5873380961991161 / 312500000000 : ℝ) * t +
      (2601097645375921 / 3125000000000 : ℝ) * x ^ 2 +
      (2189573278708839 / 1562500000000 : ℝ) * x * t +
      (1705991401508839 / 3125000000000 : ℝ) * t ^ 2 + (286192338673 / 156250000 : ℝ) * x ^ 3 +
      (853300155379 / 156250000 : ℝ) * x ^ 2 * t + (832417989677 / 156250000 : ℝ) * x * t ^ 2 +
      (54549744727 / 31250000 : ℝ) * t ^ 3 + (256516008167 / 625000000 : ℝ) * x ^ 4 +
      (260426814113 / 156250000 : ℝ) * x ^ 3 * t +
      (771727503567 / 312500000 : ℝ) * x ^ 2 * t ^ 2 +
      (253371944727 / 156250000 : ℝ) * x * t ^ 3 + (251504744727 / 625000000 : ℝ) * t ^ 4 +
      (117273 / 3125 : ℝ) * x ^ 5 + (3044297 / 15625 : ℝ) * x ^ 4 * t +
      (1215562 / 3125 : ℝ) * x ^ 3 * t ^ 2 + (5992674 / 15625 : ℝ) * x ^ 2 * t ^ 3 +
      (2963661 / 15625 : ℝ) * x * t ^ 4 + (118173 / 3125 : ℝ) * t ^ 5 +
      (7467 / 6250 : ℝ) * x ^ 6 + (24157 / 3125 : ℝ) * x ^ 5 * t +
      (612149 / 31250 : ℝ) * x ^ 4 * t ^ 2 + (403246 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (595533 / 31250 : ℝ) * x ^ 2 * t ^ 4 + (118173 / 15625 : ℝ) * x * t ^ 5 +
      (39391 / 31250 : ℝ) * t ^ 6) +
      √2 * (((11469972207426481 / 312500000000 : ℝ) + (35699115395502981 / 1562500000000 : ℝ) * x +
        (36497867350308981 / 1562500000000 : ℝ) * t +
        (164104528264041 / 31250000000 : ℝ) * x ^ 2 +
        (174837263947683 / 15625000000 : ℝ) * x * t + (36526483171459 / 6250000000 : ℝ) * t ^ 2 +
        (16120334502347 / 31250000000 : ℝ) * x ^ 3 +
        (57868009816653 / 31250000000 : ℝ) * x ^ 2 * t +
        (65272939371459 / 31250000000 : ℝ) * x * t ^ 2 +
        (22997176057153 / 31250000000 : ℝ) * t ^ 3 + (61732773 / 3125000 : ℝ) * x ^ 4 +
        (99890361 / 781250 : ℝ) * x ^ 3 * t + (403307427 / 1562500 : ℝ) * x ^ 2 * t ^ 2 +
        (156127577 / 781250 : ℝ) * x * t ^ 3 + (6493009 / 125000 : ℝ) * t ^ 4 +
        (1615581 / 3125000 : ℝ) * x ^ 5 + (15192321 / 3125000 : ℝ) * x ^ 4 * t +
        (23168573 / 1562500 : ℝ) * x ^ 3 * t ^ 2 + (29366221 / 1562500 : ℝ) * x ^ 2 * t ^ 3 +
        (6493009 / 625000 : ℝ) * x * t ^ 4 + (6493009 / 3125000 : ℝ) * t ^ 5) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4386387216521 / 390625000 : ℝ) + (16234986974021 / 976562500 : ℝ) * x +
      (17547359254021 / 976562500 : ℝ) * t + (77357061959021 / 9765625000 : ℝ) * x ^ 2 +
      (83318299719021 / 4882812500 : ℝ) * x * t + (85578356779021 / 9765625000 : ℝ) * t ^ 2 +
      (18092528313 / 9765625 : ℝ) * x ^ 3 + (57664478411 / 9765625 : ℝ) * x ^ 2 * t +
      (59122868353 / 9765625 : ℝ) * x * t ^ 2 + (3952208651 / 1953125 : ℝ) * t ^ 3 +
      (9671688489 / 39062500 : ℝ) * x ^ 4 + (2016860339 / 1953125 : ℝ) * x ^ 3 * t +
      (30557506497 / 19531250 : ℝ) * x ^ 2 * t ^ 2 + (10165402401 / 9765625 : ℝ) * x * t ^ 3 +
      (10107052401 / 39062500 : ℝ) * t ^ 4 + (117273 / 6250 : ℝ) * x ^ 5 +
      (3044297 / 31250 : ℝ) * x ^ 4 * t + (607781 / 3125 : ℝ) * x ^ 3 * t ^ 2 +
      (2996337 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (2963661 / 31250 : ℝ) * x * t ^ 4 +
      (118173 / 6250 : ℝ) * t ^ 5 + (7467 / 12500 : ℝ) * x ^ 6 + (24157 / 6250 : ℝ) * x ^ 5 * t +
      (612149 / 62500 : ℝ) * x ^ 4 * t ^ 2 + (201623 / 15625 : ℝ) * x ^ 3 * t ^ 3 +
      (595533 / 62500 : ℝ) * x ^ 2 * t ^ 4 + (118173 / 31250 : ℝ) * x * t ^ 5 +
      (39391 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((283403740205288245795811997 / 31250000000000000000000 : ℝ) +
          (2157023737903034123796442497 / 156250000000000000000000 : ℝ) * x +
          (2224887419443237174021464497 / 156250000000000000000000 : ℝ) * t +
          (25808982597109698458173717 / 3125000000000000000000 : ℝ) * x ^ 2 +
          (26915296266956513473748871 / 1562500000000000000000 : ℝ) * x * t +
          (5506823068977456590039783 / 625000000000000000000 : ℝ) * t ^ 2 +
          (8003606341776017199588239 / 3125000000000000000000 : ℝ) * x ^ 3 +
          (25249775538587096968014761 / 3125000000000000000000 : ℝ) * x ^ 2 * t +
          (25879347405027206109439783 / 3125000000000000000000 : ℝ) * x * t ^ 2 +
          (8707266300323641485013261 / 3125000000000000000000 : ℝ) * t ^ 3 +
          (136988336565430855201 / 312500000000000000 : ℝ) * x ^ 4 +
          (144340037384123531557 / 78125000000000000 : ℝ) * x ^ 3 * t +
          (442900035090294872199 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 2 +
          (148765746048836647749 / 78125000000000000 : ℝ) * x * t ^ 3 +
          (5948345033379047133 / 12500000000000000 : ℝ) * t ^ 4 +
          (11955777656130728697 / 312500000000000000 : ℝ) * x ^ 5 +
          (63034458640207856077 / 312500000000000000 : ℝ) * x ^ 4 * t +
          (64054631015735939801 / 156250000000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (64079750801375470377 / 156250000000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (12772894138839047133 / 62500000000000000 : ℝ) * x * t ^ 4 +
          (12735550138839047133 / 312500000000000000 : ℝ) * t ^ 5 + (7467 / 6250 : ℝ) * x ^ 6 +
          (24157 / 3125 : ℝ) * x ^ 5 * t + (612149 / 31250 : ℝ) * x ^ 4 * t ^ 2 +
          (403246 / 15625 : ℝ) * x ^ 3 * t ^ 3 + (595533 / 31250 : ℝ) * x ^ 2 * t ^ 4 +
          (118173 / 15625 : ℝ) * x * t ^ 5 + (39391 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (53 / 100) (51 / 50) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid8Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid8_OS_O1 hx ht,
      fun _ ht => mixedGrid8_OS_O4 hx ht, mixedGrid8_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid8_OElo_O1 hx ht,
      fun _ ht => mixedGrid8_OElo_O4 hx ht, mixedGrid8_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid8_OEhi_O1 hx ht,
      fun _ ht => mixedGrid8_OEhi_O4 hx ht, mixedGrid8_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid8_OOlo_O6 hx ht,
      fun _ ht => mixedGrid8_OOlo_O4 hx ht, mixedGrid8_OOlo_O3 hx, mixedGrid8_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid8_OOhi_O6 hx ht,
      fun _ ht => mixedGrid8_OOhi_O4 hx ht, mixedGrid8_OOhi_O3 hx, mixedGrid8_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid8_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (53 / 100) (51 / 50) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid8Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid8_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid8_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid8_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid8_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid8_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid8_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid8_iso_sig :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (2401 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (15017 / 15000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091
          / 10000 : ℝ) 1 ((53 / 100) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) 1 (53 / 100) +
      (2401 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (15017 / 15000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091
          / 10000 : ℝ) 1 ((53 / 100) + 2) =
      ((-1191373689937965469 / 39750000000000 : ℝ)) +
      √2 * (((842884779028858603 / 39750000000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-23634172717263533 / 3312500000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((64539607988692498365156911 / 3975000000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid8_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) (-1) ((53 / 100) + 3 +
        t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) (-1) ((53 / 100) +
      3 + t) =
      ((233218193 / 10000000 : ℝ) + (752243 / 62500 : ℝ) * t + (2131 / 1250 : ℝ) * t ^ 2) +
      √2 * (((3177 / 6250 : ℝ) * t ^ 2 + (6 / 125 : ℝ) * t ^ 3) -
        ((2314370723 / 250000000 : ℝ) + (142627 / 100000 : ℝ) * t)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((127872018007909689963 / 12500000000000000000 : ℝ) +
      (50094188111921387 / 5000000000000000 : ℝ) * t +
      (1514795648764949 / 625000000000000 : ℝ) * t ^ 2 +
      (424264068711 / 6250000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 + t)
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ) 1 ((53 / 100) + 4 +
      t) =
      ((-146482750181 / 50000000 : ℝ) + (-20141739 / 15625 : ℝ) * t + (-88926 / 625 : ℝ) * t ^ 2) +
      √2 * (((128249795343 / 50000000 : ℝ) + (3822251807 / 2500000 : ℝ) * t +
        (996147 / 3125 : ℝ) * t ^ 2 + (2932 / 125 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3488984976424746604291 / 5000000000000000000 : ℝ) +
      (218280210425263970259 / 250000000000000000 : ℝ) * t +
      (96413459751418839 / 312500000000000 : ℝ) * t ^ 2 +
      (103661854121721 / 3125000000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid8_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) + 4 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-26570044 / 15625 : ℝ) + (-53578711 / 78125 : ℝ) * t + (-213461 / 3125 : ℝ) *
      t ^ 2) +
        √2 * (((5854113411 / 3125000 : ℝ) + (345813443 / 312500 : ℝ) * t +
          (1369707 / 6250 : ℝ) * t ^ 2 + (1819 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-748872939 / 1562500 : ℝ) + (-2904321 / 15625 : ℝ) * t + (-11571 / 625 : ℝ) *
      t ^ 2) +
        √2 * (((6326398023 / 15625000 : ℝ) + (63257377 / 312500 : ℝ) * t +
          (113703 / 3125 : ℝ) * t ^ 2 + (302 / 125 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-47021825137 / 50000000 : ℝ) + (-46615971 / 125000 : ℝ) * t +
        (-185721 / 5000 : ℝ) * t ^ 2) +
        √2 * (((13491725143 / 15625000 : ℝ) + (73150181 / 156250 : ℝ) * t +
          (1106157 / 12500 : ℝ) * t ^ 2 + (1469 / 250 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((296495778148830194407 / 312500000000000000 : ℝ) +
        (27473921714046493991 / 31250000000000000 : ℝ) * t +
        (151013621587312559 / 625000000000000 : ℝ) * t ^ 2 +
        (257245446995103 / 12500000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((145814849507735519451 / 1562500000000000000 : ℝ) +
        (3137302047335210349 / 31250000000000000 : ℝ) * t +
        (10294532468215611 / 312500000000000 : ℝ) * t ^ 2 +
        (21354624791787 / 6250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((-2725365985022206109433 / 62500000000000000 : ℝ) +
      (-1493711785839552571 / 78125000000000 : ℝ) * t +
      (1739124792977143 / 3125000000000 : ℝ) * t ^ 2 +
      (13796161145189 / 7812500000 : ℝ) * t ^ 3 + (253498576719 / 625000000 : ℝ) * t ^ 4 +
      (29661423 / 781250 : ℝ) * t ^ 5 + (39391 / 31250 : ℝ) * t ^ 6) +
      √2 * (((14738293111624706071 / 390625000000000 : ℝ) +
        (470800293763378917 / 19531250000000 : ℝ) * t +
        (9387937878023081 / 1562500000000 : ℝ) * t ^ 2 +
        (23375809247017 / 31250000000 : ℝ) * t ^ 3 + (1629745259 / 31250000 : ℝ) * t ^ 4 +
        (6493009 / 3125000 : ℝ) * t ^ 5) -
        (0 : ℝ)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((393826276822820227 / 30517578125000 : ℝ) + (11455529059141799 /
          610351562500 : ℝ) * t +
      (869103433781107 / 97656250000 : ℝ) * t ^ 2 + (3981039387943 / 1953125000 : ℝ) * t ^ 3 +
      (40677438603 / 156250000 : ℝ) * t ^ 4 + (29661423 / 1562500 : ℝ) * t ^ 5 +
      (39391 / 62500 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((380955659825521944721682614827 / 39062500000000000000000000 : ℝ) +
          (29238421414806244930872255329 / 1953125000000000000000000 : ℝ) * t +
          (1414611146627585141409306197 / 156250000000000000000000 : ℝ) * t ^ 2 +
          (8824303104926149886595029 / 3125000000000000000000 : ℝ) * t ^ 3 +
          (1497973668443600830383 / 3125000000000000000 : ℝ) * t ^ 4 +
          (12782819338839047133 / 312500000000000000 : ℝ) * t ^ 5 + (39391 / 31250 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 / 2500 : ℝ) ((51 / 50) + 4 + t)
      X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 /
          2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ)
          1 (53 / 100) +
      (2401 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (15017 / 15000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091
          / 10000 : ℝ) 1 ((53 / 100) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2457626145236827707197 / 43841070000000000 : ℝ)) +
        √2 * (((1737806562330848879339 / 43841070000000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-252346827831963 / 41031250000 : ℝ)) +
        √2 * (((356876155976259 / 82062500000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-15096274231144141 / 1313000000000 : ℝ)) +
        √2 * (((2668657213794231 / 328250000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((288666035344426453197962464593098842739453 /
          3653422500000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((1361051318888663669857144016013000879 / 20515625000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((1359581307519473434379319875207870473 / 3197962495000000000000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((90128358948369751041102841078014841 / 299808983906250000000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((127462372287338615081802584363656337 / 1199235935625000000000000000 :
          ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((29425211196474002135574706345155195787251543505291 /
            11992359356250000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 / 2500 : ℝ) (51 / 50) X Y +
      (5253 / 5252 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid8Alpha (53 / 100) (51 / 50) (-5049 /
          2500 : ℝ) ((51 / 50) + 2) X Y +
      X ^ 2 * ((25 / 21 : ℝ) * (oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 / 10000 : ℝ)
          1 (53 / 100) +
      (2401 / 2650 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091 /
          10000 : ℝ) (-1) ((53 / 100) + 1) +
      (15017 / 15000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid8Alpha (53 / 100) (51 / 50) (-13091
          / 10000 : ℝ) 1 ((53 / 100) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid8Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-49461874336725112429 / 3653422500000000 : ℝ) * X ^ 2 +
      (-4434308566749 / 789062500 : ℝ) * X * Y + (-31088099570157 / 20515625000 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid8_casimir_sigma : casimir3d (53 / 100) 0 = (-13091 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid8_casimir_eps : casimir3d (51 / 50) 0 = (-5049 / 2500 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid8_b2_eps : casimir3d_b2 (51 / 50) 0 = (5253 / 5252 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid8_b1_sigma : rpB1 (53 / 100) 0 ((51 / 50) - (53 / 100)) = (2401 / 2650 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid8_b2_sigma : rpB2Scalar (53 / 100) ((51 / 50) - (53 / 100)) = (15017 / 15000 :
    ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid8_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid8Alpha (53 / 100) (51 / 50) := by
  unfold mixedSigmaLead
  rw [mixedGrid8_casimir_sigma, mixedGrid8_b1_sigma, mixedGrid8_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid8_iso_sig

theorem mixedGrid8_kappa_le : (25 / 21 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((53 / 100) : ℝ) - (51 /
    50)) :=
  mixedGrid_kappa_p9 (by norm_num)

theorem mixedGrid8_isolated_nonneg (S : MixedCorrelator3DSolution (53 / 100) (51 / 50)) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid8Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid8Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid8Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid8_kappa_le mixedGrid8_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid8_casimir_sigma, mixedGrid8_casimir_eps, mixedGrid8_b2_eps, mixedGrid8_b1_sigma,
        mixedGrid8_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid8_iso_core X Y
  · rw [mixedGrid8_casimir_eps]; exact mixedGrid8_iso_etail ht X Y
  · rw [mixedGrid8_casimir_sigma]; exact mixedGrid8_iso_sm ht
  · rw [mixedGrid8_casimir_sigma]; exact mixedGrid8_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(53/100, 51/50)``. -/
theorem mixedGrid8_excludes (S : MixedCorrelator3DSolution (53 / 100) (51 / 50)) : False :=
  S.exclusion mixedGrid8Alpha mixedGrid8Alpha_identity_pos (mixedGrid8_isolated_nonneg S)
    (fun i x y => mixedGrid8_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid8_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid8_excludes_exact (S : MixedCorrelator3DSolutionExact (53 / 100) (51 / 50)) :
    False :=
  mixedGrid8_excludes S.toSolution

end MixedGrid8

/-! ### Grid point 9: `(Δ_σ, Δ_ε) = (3/5, 101/100)` -/

section MixedGrid9

/-- Grid certificate at `(Δ_σ, Δ_ε) = `(3/5, 101/100)``. -/
def mixedGrid9Alpha : MixedVec
  | ⟨0, _⟩ => ![-10, 77 / 50, -23 / 100]
  | ⟨1, _⟩ => ![141 / 50, 7 / 50, 1 / 100]
  | ⟨2, _⟩ => ![137 / 25, 89 / 100, 0]
  | ⟨3, _⟩ => ![281 / 50, 89 / 100, 0]
  | ⟨4, _⟩ => ![-32 / 25, 0, 0]

theorem mixedGrid9Alpha_identity :
    mixedPair mixedGrid9Alpha (mixedIdentityVec (3 / 5) (101 / 100)) = (585179 / 12500000) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedGrid9Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedGrid9Alpha_identity_pos : 0 < mixedPair mixedGrid9Alpha (mixedIdentityVec (3 / 5)
    (101 / 100)) := by
  rw [mixedGrid9Alpha_identity]; norm_num

theorem mixedGrid9_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (-1) (3 + x + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((21 / 25 : ℝ) + (7 / 25 : ℝ) * x + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((5042848480977 / 2500000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * x +
      (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-28349798809 / 6250000 : ℝ) + (-225348 / 125 : ℝ) * x + (-225348 / 125 : ℝ) * t +
      (-112674 / 625 : ℝ) * x ^ 2 + (-225348 / 625 : ℝ) * x * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((52216557 / 12500 : ℝ) + (141216557 / 62500 : ℝ) * x + (141216557 / 62500 : ℝ) * t +
        (2136 / 5 : ℝ) * x ^ 2 + (4272 / 5 : ℝ) * x * t + (2136 / 5 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * x ^ 3 + (2136 / 25 : ℝ) * x ^ 2 * t + (2136 / 25 : ℝ) * x * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1714576547166616009 / 1250000000000000 : ℝ) +
      (8703637014059616009 / 6250000000000000 : ℝ) * x +
      (8703637014059616009 / 6250000000000000 : ℝ) * t +
      (26492102115279 / 62500000000 : ℝ) * x ^ 2 + (26492102115279 / 31250000000 : ℝ) * x * t +
      (26492102115279 / 62500000000 : ℝ) * t ^ 2 + (12586500705093 / 312500000000 : ℝ) * x ^ 3 +
      (37759502115279 / 312500000000 : ℝ) * x ^ 2 * t +
      (37759502115279 / 312500000000 : ℝ) * x * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x +
          0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-559433611281 / 3125000 : ℝ) + (-1343064942 / 15625 : ℝ) * x +
      (-8436132 / 625 : ℝ) * x ^ 2 + (-17088 / 25 : ℝ) * x ^ 3) +
      √2 * (((197789821827 / 1562500 : ℝ) + (1904273013 / 31250 : ℝ) * x +
        (6051288 / 625 : ℝ) * x ^ 2 + (12816 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-156649671 / 3125 : ℝ) + (-423649671 / 15625 : ℝ) * x + (-25632 / 5 :
        ℝ) * x ^ 2 +
      (-8544 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((24288598925184999 / 156250000000000000 : ℝ) +
      (691883743978332081 / 3125000000000000 : ℝ) * x +
      (1521019492585407 / 7812500000000 : ℝ) * x ^ 2 +
      (6478506345837 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((21 / 25 : ℝ) + (7 / 25 : ℝ) * x + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((5042848480977 / 2500000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * x +
      (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-28349798809 / 6250000 : ℝ) + (-225348 / 125 : ℝ) * x + (-225348 / 125 : ℝ) * t +
      (-112674 / 625 : ℝ) * x ^ 2 + (-225348 / 625 : ℝ) * x * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((52216557 / 12500 : ℝ) + (141216557 / 62500 : ℝ) * x + (141216557 / 62500 : ℝ) * t +
        (2136 / 5 : ℝ) * x ^ 2 + (4272 / 5 : ℝ) * x * t + (2136 / 5 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * x ^ 3 + (2136 / 25 : ℝ) * x ^ 2 * t + (2136 / 25 : ℝ) * x * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1714576547166616009 / 1250000000000000 : ℝ) +
      (8703637014059616009 / 6250000000000000 : ℝ) * x +
      (8703637014059616009 / 6250000000000000 : ℝ) * t +
      (26492102115279 / 62500000000 : ℝ) * x ^ 2 + (26492102115279 / 31250000000 : ℝ) * x * t +
      (26492102115279 / 62500000000 : ℝ) * t ^ 2 + (12586500705093 / 312500000000 : ℝ) * x ^ 3 +
      (37759502115279 / 312500000000 : ℝ) * x ^ 2 * t +
      (37759502115279 / 312500000000 : ℝ) * x * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3
          + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) 1 (3 + x +
          0 + 2) =
      ((-559433611281 / 3125000 : ℝ) + (-1343064942 / 15625 : ℝ) * x +
      (-8436132 / 625 : ℝ) * x ^ 2 + (-17088 / 25 : ℝ) * x ^ 3) +
      √2 * (((197789821827 / 1562500 : ℝ) + (1904273013 / 31250 : ℝ) * x +
        (6051288 / 625 : ℝ) * x ^ 2 + (12816 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-156649671 / 3125 : ℝ) + (-423649671 / 15625 : ℝ) * x + (-25632 / 5 :
        ℝ) * x ^ 2 +
      (-8544 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((24288598925184999 / 156250000000000000 : ℝ) +
      (691883743978332081 / 3125000000000000 : ℝ) * x +
      (1521019492585407 / 7812500000000 : ℝ) * x ^ 2 +
      (6478506345837 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((21 / 25 : ℝ) + (7 / 25 : ℝ) * x + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((5042848480977 / 2500000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * x +
      (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-28349798809 / 6250000 : ℝ) + (-225348 / 125 : ℝ) * x + (-225348 / 125 : ℝ) * t +
      (-112674 / 625 : ℝ) * x ^ 2 + (-225348 / 625 : ℝ) * x * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((52216557 / 12500 : ℝ) + (141216557 / 62500 : ℝ) * x + (141216557 / 62500 : ℝ) * t +
        (2136 / 5 : ℝ) * x ^ 2 + (4272 / 5 : ℝ) * x * t + (2136 / 5 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * x ^ 3 + (2136 / 25 : ℝ) * x ^ 2 * t + (2136 / 25 : ℝ) * x * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1714576547166616009 / 1250000000000000 : ℝ) +
      (8703637014059616009 / 6250000000000000 : ℝ) * x +
      (8703637014059616009 / 6250000000000000 : ℝ) * t +
      (26492102115279 / 62500000000 : ℝ) * x ^ 2 + (26492102115279 / 31250000000 : ℝ) * x * t +
      (26492102115279 / 62500000000 : ℝ) * t ^ 2 + (12586500705093 / 312500000000 : ℝ) * x ^ 3 +
      (37759502115279 / 312500000000 : ℝ) * x ^ 2 * t +
      (37759502115279 / 312500000000 : ℝ) * x * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1
          (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) 1 (3 +
          x + 0 + 2) =
      ((-559433611281 / 3125000 : ℝ) + (-1343064942 / 15625 : ℝ) * x +
      (-8436132 / 625 : ℝ) * x ^ 2 + (-17088 / 25 : ℝ) * x ^ 3) +
      √2 * (((197789821827 / 1562500 : ℝ) + (1904273013 / 31250 : ℝ) * x +
        (6051288 / 625 : ℝ) * x ^ 2 + (12816 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-156649671 / 3125 : ℝ) + (-423649671 / 15625 : ℝ) * x + (-25632 / 5 :
        ℝ) * x ^ 2 +
      (-8544 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((24288598925184999 / 156250000000000000 : ℝ) +
      (691883743978332081 / 3125000000000000 : ℝ) * x +
      (1521019492585407 / 7812500000000 : ℝ) * x ^ 2 +
      (6478506345837 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((28 / 25 : ℝ) + (7 / 25 : ℝ) * x + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1508199493659 / 625000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * x +
      (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-18209138809 / 6250000 : ℝ) + (-901392 / 625 : ℝ) * x + (-901392 / 625 : ℝ) * t +
      (-112674 / 625 : ℝ) * x ^ 2 + (-225348 / 625 : ℝ) * x * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((36196557 / 15625 : ℝ) + (93156557 / 62500 : ℝ) * x + (93156557 / 62500 : ℝ) * t +
        (8544 / 25 : ℝ) * x ^ 2 + (17088 / 25 : ℝ) * x * t + (8544 / 25 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * x ^ 3 + (2136 / 25 : ℝ) * x ^ 2 * t + (2136 / 25 : ℝ) * x * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((566681479799876009 / 1562500000000000 : ℝ) +
      (4160406633309396009 / 6250000000000000 : ℝ) * x +
      (4160406633309396009 / 6250000000000000 : ℝ) * t +
      (23675252115279 / 78125000000 : ℝ) * x ^ 2 + (23675252115279 / 39062500000 : ℝ) * x * t +
      (23675252115279 / 78125000000 : ℝ) * t ^ 2 + (12586500705093 / 312500000000 : ℝ) * x ^ 3 +
      (37759502115279 / 312500000000 : ℝ) * x ^ 2 * t +
      (37759502115279 / 312500000000 : ℝ) * x * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 1
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-559433611281 / 3125000 : ℝ) + (-1343064942 / 15625 : ℝ) * x +
      (-8436132 / 625 : ℝ) * x ^ 2 + (-17088 / 25 : ℝ) * x ^ 3) +
      √2 * (((197789821827 / 1562500 : ℝ) + (1904273013 / 31250 : ℝ) * x +
        (6051288 / 625 : ℝ) * x ^ 2 + (12816 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-156649671 / 3125 : ℝ) + (-423649671 / 15625 : ℝ) * x + (-25632 / 5 :
        ℝ) * x ^ 2 +
      (-8544 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((24288598925184999 / 156250000000000000 : ℝ) +
      (691883743978332081 / 3125000000000000 : ℝ) * x +
      (1521019492585407 / 7812500000000 : ℝ) * x ^ 2 +
      (6478506345837 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x +
          2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (x + x ^ 2) (-1) (2 + x + 2) =
      ((-14943 / 1250 : ℝ) + (-168 / 25 : ℝ) * x) +
      √2 * (((6031 / 625 : ℝ) + (126 / 25 : ℝ) * x) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336 / 25 : ℝ) + (-84 / 25 : ℝ) * x)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((105762199465347 / 62500000000000 : ℝ) + (509545442931 / 1250000000000 : ℝ) * x))
    (by ring) (by positivity)

theorem mixedGrid9_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((28 / 25 : ℝ) + (7 / 25 : ℝ) * x + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((1508199493659 / 625000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * x +
      (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-18209138809 / 6250000 : ℝ) + (-901392 / 625 : ℝ) * x + (-901392 / 625 : ℝ) * t +
      (-112674 / 625 : ℝ) * x ^ 2 + (-225348 / 625 : ℝ) * x * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((36196557 / 15625 : ℝ) + (93156557 / 62500 : ℝ) * x + (93156557 / 62500 : ℝ) * t +
        (8544 / 25 : ℝ) * x ^ 2 + (17088 / 25 : ℝ) * x * t + (8544 / 25 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * x ^ 3 + (2136 / 25 : ℝ) * x ^ 2 * t + (2136 / 25 : ℝ) * x * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((566681479799876009 / 1562500000000000 : ℝ) +
      (4160406633309396009 / 6250000000000000 : ℝ) * x +
      (4160406633309396009 / 6250000000000000 : ℝ) * t +
      (23675252115279 / 78125000000 : ℝ) * x ^ 2 + (23675252115279 / 39062500000 : ℝ) * x * t +
      (23675252115279 / 78125000000 : ℝ) * t ^ 2 + (12586500705093 / 312500000000 : ℝ) * x ^ 3 +
      (37759502115279 / 312500000000 : ℝ) * x ^ 2 * t +
      (37759502115279 / 312500000000 : ℝ) * x * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2
          + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) 1 (2 + x +
          1 + 2) =
      ((-559433611281 / 3125000 : ℝ) + (-1343064942 / 15625 : ℝ) * x +
      (-8436132 / 625 : ℝ) * x ^ 2 + (-17088 / 25 : ℝ) * x ^ 3) +
      √2 * (((197789821827 / 1562500 : ℝ) + (1904273013 / 31250 : ℝ) * x +
        (6051288 / 625 : ℝ) * x ^ 2 + (12816 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-156649671 / 3125 : ℝ) + (-423649671 / 15625 : ℝ) * x + (-25632 / 5 :
        ℝ) * x ^ 2 +
      (-8544 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((24288598925184999 / 156250000000000000 : ℝ) +
      (691883743978332081 / 3125000000000000 : ℝ) * x +
      (1521019492585407 / 7812500000000 : ℝ) * x ^ 2 +
      (6478506345837 / 156250000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1)
          (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (4 * x + 2 * x ^ 2) (-1) (2 + x
          + 2) =
      ((-14943 / 1250 : ℝ) + (-168 / 25 : ℝ) * x) +
      √2 * (((6031 / 625 : ℝ) + (126 / 25 : ℝ) * x) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-336 / 25 : ℝ) + (-84 / 25 : ℝ) * x)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((105762199465347 / 62500000000000 : ℝ) + (509545442931 / 1250000000000 : ℝ) * x))
    (by ring) (by positivity)

theorem mixedGrid9_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-2671744941 / 15625 : ℝ) + (-268295376 / 3125 : ℝ) * x + (-8651531 / 625 : ℝ)
      * x ^ 2 +
        (-88704 / 125 : ℝ) * x ^ 3) +
        √2 * (((7558372719 / 62500 : ℝ) + (761417677 / 12500 : ℝ) * x + (6207606 / 625 : ℝ) * x ^
            2 +
          (65912 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-74427798299 / 3906250 : ℝ) + (-676974099 / 78125 : ℝ) * x +
        (-4087363 / 3125 : ℝ) * x ^ 2 + (-8064 / 125 : ℝ) * x ^ 3) +
        √2 * (((26314702152 / 1953125 : ℝ) + (479366422 / 78125 : ℝ) * x +
          (2917998 / 3125 : ℝ) * x ^ 2 + (5992 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-6707010849063 / 125000000 : ℝ) + (-2010529638 / 78125 : ℝ) * x +
        (-25252059 / 6250 : ℝ) * x ^ 2 + (-25632 / 125 : ℝ) * x ^ 3) +
        √2 * (((1185671091687 / 31250000 : ℝ) + (22797372099 / 1250000 : ℝ) * x +
          (9036882 / 3125 : ℝ) * x ^ 2 + (19046 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((217344465721298403 / 6250000000000000 : ℝ) +
        (362570144166001449 / 1250000000000000 : ℝ) * x +
        (6367479752469311 / 31250000000000 : ℝ) * x ^ 2 +
        (56370554036643 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((8869044817815253 / 24414062500000000 : ℝ) +
        (47619816859037007 / 3906250000000000 : ℝ) * x +
        (1965467328426763 / 156250000000000 : ℝ) * x ^ 2 +
        (5124595821513 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((11853491095288176237463023 / 15625000000000000 : ℝ) +
      (6967154896658619306999 / 9765625000000 : ℝ) * x +
      (42558200940708172377 / 156250000000 : ℝ) * x ^ 2 +
      (13231164814060851 / 244140625 : ℝ) * x ^ 3 + (231775307325721 / 39062500 : ℝ) * x ^ 4 +
      (132290502768 / 390625 : ℝ) * x ^ 5 + (122698808 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((1047710476527869682856719 / 1953125000000000 : ℝ) +
        (39412158559387525517579 / 78125000000000 : ℝ) * x +
        (235102534138485321 / 1220703125 : ℝ) * x ^ 2 +
        (74845991914113971 / 1953125000 : ℝ) * x ^ 3 + (40970227729626 / 9765625 : ℝ) * x ^ 4 +
        (93517472766 / 390625 : ℝ) * x ^ 5 + (86654592 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((185354677172056769798031 / 976562500000000 : ℝ) +
      (3491918788399873754187 / 19531250000000 : ℝ) * x +
      (106936301065123526071 / 1562500000000 : ℝ) * x ^ 2 +
      (6679526091684663 / 488281250 : ℝ) * x ^ 3 + (58959684671343 / 39062500 : ℝ) * x ^ 4 +
      (34078050792 / 390625 : ℝ) * x ^ 5 + (32194588 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1077884803606883824144568439 / 97656250000000000000000000 : ℝ) +
          (1500795605660142172454846099 / 3906250000000000000000000 : ℝ) * x +
          (37626036485331328233801 / 61035156250000000000 : ℝ) * x ^ 2 +
          (55082888150703538099451 / 97656250000000000000 : ℝ) * x ^ 3 +
          (79378059900126873253 / 244140625000000000 : ℝ) * x ^ 4 +
          (920611570512696423 / 9765625000000000 : ℝ) * x ^ 5 +
          (58870605896309 / 6103515625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (3 + x
          + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-31540878 / 625 : ℝ) * X ^ 2 + (-470106513 / 15625 : ℝ) * X * Y +
      (-80394912 / 15625 : ℝ) * Y ^ 2 + (-89878878 / 3125 : ℝ) * x * X ^ 2 +
      (-1271106513 / 78125 : ℝ) * x * X * Y + (-203244912 / 78125 : ℝ) * x * Y ^ 2 +
      (-688464 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-76896 / 25 : ℝ) * x ^ 2 * X * Y +
      (-59472 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-44352 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-25632 / 125 : ℝ) * x ^ 3 * X * Y + (-4032 / 125 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-10548963 / 3125 : ℝ) + (-168672 / 125 : ℝ) * x + (-34038 / 25 : ℝ) * t +
        (-16513 / 125 : ℝ) * x ^ 2 + (-34038 / 125 : ℝ) * x * t + (-17019 / 125 : ℝ) * t ^ 2) +
        √2 * (((1752271 / 500 : ℝ) + (4993271 / 2500 : ℝ) * x + (5062271 / 2500 : ℝ) * t +
          (9562 / 25 : ℝ) * x ^ 2 + (19722 / 25 : ℝ) * x * t + (1986 / 5 : ℝ) * t ^ 2 +
          (616 / 25 : ℝ) * x ^ 3 + (388 / 5 : ℝ) * x ^ 2 * t + (1986 / 25 : ℝ) * x * t ^ 2 +
          (662 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-329496657 / 781250 : ℝ) + (-103033 / 625 : ℝ) * x + (-20516 / 125 : ℝ) * t +
        (-10409 / 625 : ℝ) * x ^ 2 + (-20516 / 625 : ℝ) * x * t + (-10258 / 625 : ℝ) * t ^ 2) +
        √2 * (((1116596 / 3125 : ℝ) + (2822846 / 15625 : ℝ) * x + (2804096 / 15625 : ℝ) * t +
          (826 / 25 : ℝ) * x ^ 2 + (1626 / 25 : ℝ) * x * t + (162 / 5 : ℝ) * t ^ 2 +
          (56 / 25 : ℝ) * x ^ 3 + (164 / 25 : ℝ) * x ^ 2 * t + (162 / 25 : ℝ) * x * t ^ 2 +
          (54 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-28376616309 / 25000000 : ℝ) + (-56337 / 125 : ℝ) * x + (-56337 / 125 : ℝ) * t +
        (-56337 / 1250 : ℝ) * x ^ 2 + (-56337 / 625 : ℝ) * x * t + (-56337 / 1250 : ℝ) * t ^ 2) +
        √2 * (((52234057 / 50000 : ℝ) + (141234057 / 250000 : ℝ) * x + (141234057 / 250000 : ℝ) *
            t +
          (534 / 5 : ℝ) * x ^ 2 + (1068 / 5 : ℝ) * x * t + (534 / 5 : ℝ) * t ^ 2 +
          (178 / 25 : ℝ) * x ^ 3 + (534 / 25 : ℝ) * x ^ 2 * t + (534 / 25 : ℝ) * x * t ^ 2 +
          (178 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((79025133314764227 / 50000000000000 : ℝ) +
        (368811156878881227 / 250000000000000 : ℝ) * x +
        (375533230459234227 / 250000000000000 : ℝ) * t +
        (511005504169097 / 1250000000000 : ℝ) * x ^ 2 +
        (1054175993853057 / 1250000000000 : ℝ) * x * t +
        (106393406743341 / 250000000000 : ℝ) * t ^ 2 +
        (10889444430249 / 312500000000 : ℝ) * x ^ 3 +
        (13717871554989 / 125000000000 : ℝ) * x ^ 2 * t +
        (140431406743341 / 1250000000000 : ℝ) * x * t ^ 2 +
        (46810468914447 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((6527964472202313 / 78125000000000 : ℝ) +
        (70814104884095251 / 781250000000000 : ℝ) * x +
        (1094602026083959 / 12207031250000 : ℝ) * t +
        (37589020125881 / 1250000000000 : ℝ) * x ^ 2 +
        (73943562620681 / 1250000000000 : ℝ) * x * t +
        (7351929855197 / 250000000000 : ℝ) * t ^ 2 + (989949493659 / 312500000000 : ℝ) * x ^ 3 +
        (5798275605717 / 625000000000 : ℝ) * x ^ 2 * t +
        (11455129855197 / 1250000000000 : ℝ) * x * t ^ 2 +
        (3818376618399 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((285649422214043612519 / 625000000000000 : ℝ) + (1360437049136613 / 3125000000 : ℝ) * x +
      (280829764912929 / 625000000 : ℝ) * t + (1068337288414241 / 6250000000 : ℝ) * x ^ 2 +
      (1123933112832929 / 3125000000 : ℝ) * x * t + (1149918741312929 / 6250000000 : ℝ) * t ^ 2 +
      (14071165149 / 390625 : ℝ) * x ^ 3 + (45218111383 / 390625 : ℝ) * x ^ 2 * t +
      (47071016259 / 390625 : ℝ) * x * t ^ 2 + (3188722441 / 78125 : ℝ) * t ^ 3 +
      (6862860513 / 1562500 : ℝ) * x ^ 4 + (7492205537 / 390625 : ℝ) * x ^ 3 * t +
      (23775550419 / 781250 : ℝ) * x ^ 2 * t ^ 2 + (8181722441 / 390625 : ℝ) * x * t ^ 3 +
      (8268722441 / 1562500 : ℝ) * t ^ 4 + (187536 / 625 : ℝ) * x ^ 5 +
      (1048112 / 625 : ℝ) * x ^ 4 * t + (2256336 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (472832 / 125 : ℝ) * x ^ 2 * t ^ 3 + (242448 / 125 : ℝ) * x * t ^ 4 +
      (48768 / 125 : ℝ) * t ^ 5 + (5624 / 625 : ℝ) * x ^ 6 + (7824 / 125 : ℝ) * x ^ 5 * t +
      (107816 / 625 : ℝ) * x ^ 4 * t ^ 2 + (30656 / 125 : ℝ) * x ^ 3 * t ^ 3 +
      (4784 / 25 : ℝ) * x ^ 2 * t ^ 4 + (48768 / 625 : ℝ) * x * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((195413617858111587 / 625000000000 : ℝ) + (899894544813311587 / 3125000000000 : ℝ) * x +
        (929234374340111587 / 3125000000000 : ℝ) * t + (8250854596591 / 78125000 : ℝ) * x ^ 2 +
        (4349140049899 / 19531250 : ℝ) * x * t + (1779701134723 / 15625000 : ℝ) * t ^ 2 +
        (1512899892363 / 78125000 : ℝ) * x ^ 3 + (977655189769 / 15625000 : ℝ) * x ^ 2 * t +
        (5098425534723 / 78125000 : ℝ) * x * t ^ 2 + (1724850378241 / 78125000 : ℝ) * t ^ 3 +
        (27726386 / 15625 : ℝ) * x ^ 4 + (24505372 / 3125 : ℝ) * x ^ 3 * t +
        (195570936 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (134778992 / 15625 : ℝ) * x * t ^ 3 +
        (271588 / 125 : ℝ) * t ^ 4 + (1007598 / 15625 : ℝ) * x ^ 5 +
        (5762686 / 15625 : ℝ) * x ^ 4 * t + (12564392 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (13241064 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (271588 / 625 : ℝ) * x * t ^ 4 +
        (271588 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((402129352546351 / 2500000000 : ℝ) + (1040258303346351 / 6250000000 :
          ℝ) * x +
      (1075610337546351 / 6250000000 : ℝ) * t + (4437216026746351 / 62500000000 : ℝ) * x ^ 2 +
      (4671330209146351 / 31250000000 : ℝ) * x * t +
      (4785534277546351 / 62500000000 : ℝ) * t ^ 2 + (12654999109 / 781250 : ℝ) * x ^ 3 +
      (20330679319 / 390625 : ℝ) * x ^ 2 * t + (42343919379 / 781250 : ℝ) * x * t ^ 2 +
      (287096197 / 15625 : ℝ) * t ^ 3 + (3299520871 / 1562500 : ℝ) * x ^ 4 +
      (3600325928 / 390625 : ℝ) * x ^ 3 * t + (5712118949 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (786396197 / 78125 : ℝ) * x * t ^ 3 + (795096197 / 312500 : ℝ) * t ^ 4 +
      (93768 / 625 : ℝ) * x ^ 5 + (524056 / 625 : ℝ) * x ^ 4 * t +
      (1128168 / 625 : ℝ) * x ^ 3 * t ^ 2 + (236416 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (121224 / 125 : ℝ) * x * t ^ 4 + (24384 / 125 : ℝ) * t ^ 5 + (2812 / 625 : ℝ) * x ^ 6 +
      (3912 / 125 : ℝ) * x ^ 5 * t + (53908 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (15328 / 125 : ℝ) * x ^ 3 * t ^ 3 + (2392 / 25 : ℝ) * x ^ 2 * t ^ 4 +
      (24384 / 625 : ℝ) * x * t ^ 5 + (4064 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((464641678267981984408735147 / 31250000000000000000000 : ℝ) +
          (4389698957492553425189935147 / 156250000000000000000000 : ℝ) * x +
          (4500648487158266541100735147 / 156250000000000000000000 : ℝ) * t +
          (84287281672682829307671 / 3906250000000000000 : ℝ) * x ^ 2 +
          (43698455597430525040019 / 976562500000000000 : ℝ) * x * t +
          (17895968578699017773963 / 781250000000000000 : ℝ) * t ^ 2 +
          (33733474174850160694803 / 3906250000000000000 : ℝ) * x ^ 3 +
          (21305561330874379035489 / 781250000000000000 : ℝ) * x ^ 2 * t +
          (110197035690511489173963 / 3906250000000000000 : ℝ) * x * t ^ 2 +
          (37470782150765247591321 / 3906250000000000000 : ℝ) * t ^ 3 +
          (735439350325426033 / 390625000000000 : ℝ) * x ^ 4 +
          (316022685780411183 / 39062500000000 : ℝ) * x ^ 3 * t +
          (1243324614259056327 / 97656250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (427070685092795247 / 48828125000000 : ℝ) * x * t ^ 3 +
          (3467679528754257 / 1562500000000 : ℝ) * t ^ 4 +
          (81586031074325919 / 390625000000000 : ℝ) * x ^ 5 +
          (451328282576566183 / 390625000000000 : ℝ) * x ^ 4 * t +
          (241497915190882669 / 97656250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (252364423192865173 / 97656250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (10351957087754257 / 7812500000000 : ℝ) * x * t ^ 4 +
          (10438957087754257 / 39062500000000 : ℝ) * t ^ 5 + (5624 / 625 : ℝ) * x ^ 6 +
          (7824 / 125 : ℝ) * x ^ 5 * t + (107816 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (30656 / 125 : ℝ) * x ^ 3 * t ^ 3 + (4784 / 25 : ℝ) * x ^ 2 * t ^ 4 +
          (48768 / 625 : ℝ) * x * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) ((3 + x) * x) (3 + x + 2 + t) X Y = X ^
      2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2)
          (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-440408184 / 3125 : ℝ) + (-44634126 / 625 : ℝ) * x + (-1444674 / 125 : ℝ) * x
      ^ 2 +
        (-14784 / 25 : ℝ) * x ^ 3) +
        √2 * (((311418566 / 3125 : ℝ) + (63356679 / 1250 : ℝ) * x + (1039336 / 125 : ℝ) * x ^ 2 +
          (11088 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-6245370413 / 390625 : ℝ) + (-113267354 / 15625 : ℝ) * x +
        (-682962 / 625 : ℝ) * x ^ 2 + (-1344 / 25 : ℝ) * x ^ 3) +
        √2 * (((4416286142 / 390625 : ℝ) + (80228628 / 15625 : ℝ) * x + (488408 / 625 : ℝ) * x ^ 2 +
          (1008 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-559779968781 / 12500000 : ℝ) + (-671584971 / 31250 : ℝ) * x +
        (-2109033 / 625 : ℝ) * x ^ 2 + (-4272 / 25 : ℝ) * x ^ 3) +
        √2 * (((197908774327 / 6250000 : ℝ) + (1904430513 / 125000 : ℝ) * x +
          (1512822 / 625 : ℝ) * x ^ 2 + (3204 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((208780550848071 / 156250000000000 : ℝ) +
        (33162270852256923 / 125000000000000 : ℝ) * x +
        (314613338242329 / 1562500000000 : ℝ) * x ^ 2 +
        (5604999872241 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((10067216154183827 / 19531250000000000 : ℝ) +
        (4826495198438209 / 390625000000000 : ℝ) * x +
        (96890219625087 / 7812500000000 : ℝ) * x ^ 2 + (509545442931 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((77449145213343797158607 / 156250000000000 : ℝ) +
      (46707964499953331349 / 97656250000 : ℝ) * x +
      (290350785721620153 / 1562500000 : ℝ) * x ^ 2 + (365519977331604 / 9765625 : ℝ) * x ^ 3 +
      (1614287272889 / 390625 : ℝ) * x ^ 4 + (3704657472 / 15625 : ℝ) * x ^ 5 +
      (3441888 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((13691203941037930066613 / 39062500000000 : ℝ) +
        (264220016617423662811 / 781250000000 : ℝ) * x +
        (51327142794928867 / 390625000 : ℝ) * x ^ 2 + (516917529225539 / 19531250 : ℝ) * x ^ 3 +
        (1141394223804 / 390625 : ℝ) * x ^ 4 + (2618566776 / 15625 : ℝ) * x ^ 5 +
        (2429568 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4842148960778581601071 / 39062500000000 : ℝ) +
      (46814944429163678649 / 390625000000 : ℝ) * x +
      (729950190881891919 / 15625000000 : ℝ) * x ^ 2 + (92399329074051 / 9765625 : ℝ) * x ^ 3 +
      (411890023507 / 390625 : ℝ) * x ^ 4 + (959557968 / 15625 : ℝ) * x ^ 5 +
      (911088 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((230480136772283428459053 / 1953125000000000000000000 : ℝ) +
          (9252349856751517388267491 / 39062500000000000000000 : ℝ) * x +
          (7748580086772561638827 / 19531250000000000000 : ℝ) * x ^ 2 +
          (408710024536416718859 / 976562500000000000 : ℝ) * x ^ 3 +
          (1401019539877063831 / 4882812500000000 : ℝ) * x ^ 4 +
          (9030146144553207 / 97656250000000 : ℝ) * x ^ 5 +
          (2328118623261 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (3 +
          x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-5174013 / 125 : ℝ) * X ^ 2 + (-156702171 / 6250 : ℝ) * X * Y +
      (-13489152 / 3125 : ℝ) * Y ^ 2 + (-14897013 / 625 : ℝ) * x * X ^ 2 +
      (-423702171 / 31250 : ℝ) * x * X * Y + (-33964152 / 15625 : ℝ) * x * Y ^ 2 +
      (-114744 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-12816 / 5 : ℝ) * x ^ 2 * X * Y +
      (-9912 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-7392 / 25 : ℝ) * x ^ 3 * X ^ 2 +
      (-4272 / 25 : ℝ) * x ^ 3 * X * Y + (-672 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-10473063 / 3125 : ℝ) + (-168672 / 125 : ℝ) * x + (-34038 / 25 : ℝ) * t +
        (-16513 / 125 : ℝ) * x ^ 2 + (-34038 / 125 : ℝ) * x * t + (-17019 / 125 : ℝ) * t ^ 2) +
        √2 * (((1724671 / 500 : ℝ) + (4965671 / 2500 : ℝ) * x + (5034671 / 2500 : ℝ) * t +
          (9562 / 25 : ℝ) * x ^ 2 + (19722 / 25 : ℝ) * x * t + (1986 / 5 : ℝ) * t ^ 2 +
          (616 / 25 : ℝ) * x ^ 3 + (388 / 5 : ℝ) * x ^ 2 * t + (1986 / 25 : ℝ) * x * t ^ 2 +
          (662 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-330629157 / 781250 : ℝ) + (-103033 / 625 : ℝ) * x + (-20516 / 125 : ℝ) * t +
        (-10409 / 625 : ℝ) * x ^ 2 + (-20516 / 625 : ℝ) * x * t + (-10258 / 625 : ℝ) * t ^ 2) +
        √2 * (((1124096 / 3125 : ℝ) + (2830346 / 15625 : ℝ) * x + (2811596 / 15625 : ℝ) * t +
          (826 / 25 : ℝ) * x ^ 2 + (1626 / 25 : ℝ) * x * t + (162 / 5 : ℝ) * t ^ 2 +
          (56 / 25 : ℝ) * x ^ 3 + (164 / 25 : ℝ) * x ^ 2 * t + (162 / 25 : ℝ) * x * t ^ 2 +
          (54 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-28376616309 / 25000000 : ℝ) + (-56337 / 125 : ℝ) * x + (-56337 / 125 : ℝ) * t +
        (-56337 / 1250 : ℝ) * x ^ 2 + (-56337 / 625 : ℝ) * x * t + (-56337 / 1250 : ℝ) * t ^ 2) +
        √2 * (((52234057 / 50000 : ℝ) + (141234057 / 250000 : ℝ) * x + (141234057 / 250000 : ℝ) *
            t +
          (534 / 5 : ℝ) * x ^ 2 + (1068 / 5 : ℝ) * x * t + (534 / 5 : ℝ) * t ^ 2 +
          (178 / 25 : ℝ) * x ^ 3 + (534 / 25 : ℝ) * x ^ 2 * t + (534 / 25 : ℝ) * x * t ^ 2 +
          (178 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((76336303882623027 / 50000000000000 : ℝ) +
        (364907927446740027 / 250000000000000 : ℝ) * x +
        (371630001027093027 / 250000000000000 : ℝ) * t +
        (511005504169097 / 1250000000000 : ℝ) * x ^ 2 +
        (1054175993853057 / 1250000000000 : ℝ) * x * t +
        (106393406743341 / 250000000000 : ℝ) * t ^ 2 +
        (10889444430249 / 312500000000 : ℝ) * x ^ 3 +
        (13717871554989 / 125000000000 : ℝ) * x ^ 2 * t +
        (140431406743341 / 1250000000000 : ℝ) * x * t ^ 2 +
        (46810468914447 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((104373117424167 / 1220703125000 : ℝ) + (71344434969984001 / 781250000000000 : ℝ) * x +
        (35292429877631063 / 390625000000000 : ℝ) * t +
        (37589020125881 / 1250000000000 : ℝ) * x ^ 2 +
        (73943562620681 / 1250000000000 : ℝ) * x * t +
        (7351929855197 / 250000000000 : ℝ) * t ^ 2 + (989949493659 / 312500000000 : ℝ) * x ^ 3 +
        (5798275605717 / 625000000000 : ℝ) * x ^ 2 * t +
        (11455129855197 / 1250000000000 : ℝ) * x * t ^ 2 +
        (3818376618399 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((267977107114830812519 / 625000000000000 : ℝ) + (1307196567536613 / 3125000000 : ℝ) * x +
      (270369273520929 / 625000000 : ℝ) * t + (1042669047262241 / 6250000000 : ℝ) * x ^ 2 +
      (1099221421440929 / 3125000000 : ℝ) * x * t + (1125538249920929 / 6250000000 : ℝ) * t ^ 2 +
      (13879225149 / 390625 : ℝ) * x ^ 3 + (44674031383 / 390625 : ℝ) * x ^ 2 * t +
      (46544876259 / 390625 : ℝ) * x * t ^ 2 + (3153922441 / 78125 : ℝ) * t ^ 3 +
      (6822540513 / 1562500 : ℝ) * x ^ 4 + (7454645537 / 390625 : ℝ) * x ^ 3 * t +
      (23668390419 / 781250 : ℝ) * x ^ 2 * t ^ 2 + (8146922441 / 390625 : ℝ) * x * t ^ 3 +
      (8233922441 / 1562500 : ℝ) * t ^ 4 + (187536 / 625 : ℝ) * x ^ 5 +
      (1048112 / 625 : ℝ) * x ^ 4 * t + (2256336 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (472832 / 125 : ℝ) * x ^ 2 * t ^ 3 + (242448 / 125 : ℝ) * x * t ^ 4 +
      (48768 / 125 : ℝ) * t ^ 5 + (5624 / 625 : ℝ) * x ^ 6 + (7824 / 125 : ℝ) * x ^ 5 * t +
      (107816 / 625 : ℝ) * x ^ 4 * t ^ 2 + (30656 / 125 : ℝ) * x ^ 3 * t ^ 3 +
      (4784 / 25 : ℝ) * x ^ 2 * t ^ 4 + (48768 / 625 : ℝ) * x * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((183591242847391587 / 625000000000 : ℝ) + (867339793802591587 / 3125000000000 : ℝ) * x +
        (897111839329391587 / 3125000000000 : ℝ) * t + (8092840516591 / 78125000 : ℝ) * x ^ 2 +
        (4272474179899 / 19531250 : ℝ) * x * t + (1749250894723 / 15625000 : ℝ) * t ^ 2 +
        (1502029452363 / 78125000 : ℝ) * x ^ 3 + (971421069769 / 15625000 : ℝ) * x ^ 2 * t +
        (5067975294723 / 78125000 : ℝ) * x * t ^ 2 + (1714700298241 / 78125000 : ℝ) * t ^ 3 +
        (27726386 / 15625 : ℝ) * x ^ 4 + (24505372 / 3125 : ℝ) * x ^ 3 * t +
        (195570936 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (134778992 / 15625 : ℝ) * x * t ^ 3 +
        (271588 / 125 : ℝ) * t ^ 4 + (1007598 / 15625 : ℝ) * x ^ 5 +
        (5762686 / 15625 : ℝ) * x ^ 4 * t + (12564392 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (13241064 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (271588 / 625 : ℝ) * x * t ^ 4 +
        (271588 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((373516525186351 / 2500000000 : ℝ) + (993417475986351 / 6250000000 :
          ℝ) * x +
      (1029597510186351 / 6250000000 : ℝ) * t + (4315531199386351 / 62500000000 : ℝ) * x ^ 2 +
      (4554061381786351 / 31250000000 : ℝ) * x * t +
      (4669921450186351 / 62500000000 : ℝ) * t ^ 2 + (12463059109 / 781250 : ℝ) * x ^ 3 +
      (20058639319 / 390625 : ℝ) * x ^ 2 * t + (41817779379 / 781250 : ℝ) * x * t ^ 2 +
      (283616197 / 15625 : ℝ) * t ^ 3 + (3279360871 / 1562500 : ℝ) * x ^ 4 +
      (3581545928 / 390625 : ℝ) * x ^ 3 * t + (5685328949 / 390625 : ℝ) * x ^ 2 * t ^ 2 +
      (782916197 / 78125 : ℝ) * x * t ^ 3 + (791616197 / 312500 : ℝ) * t ^ 4 +
      (93768 / 625 : ℝ) * x ^ 5 + (524056 / 625 : ℝ) * x ^ 4 * t +
      (1128168 / 625 : ℝ) * x ^ 3 * t ^ 2 + (236416 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (121224 / 125 : ℝ) * x * t ^ 4 + (24384 / 125 : ℝ) * t ^ 5 + (2812 / 625 : ℝ) * x ^ 6 +
      (3912 / 125 : ℝ) * x ^ 5 * t + (53908 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (15328 / 125 : ℝ) * x ^ 3 * t ^ 3 + (2392 / 25 : ℝ) * x ^ 2 * t ^ 4 +
      (24384 / 625 : ℝ) * x * t ^ 5 + (4064 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((416994077292473078844415147 / 31250000000000000000000 : ℝ) +
          (4029643397455765263625615147 / 156250000000000000000000 : ℝ) * x +
          (4156931872667596675536415147 / 156250000000000000000000 : ℝ) * t +
          (79417913701832744827671 / 3906250000000000000 : ℝ) * x ^ 2 +
          (41397147693713623570019 / 976562500000000000 : ℝ) * x * t +
          (17001564273985316333963 / 781250000000000000 : ℝ) * t ^ 2 +
          (32582730358702063054803 / 3906250000000000000 : ℝ) * x ^ 3 +
          (20658220183549599315489 / 781250000000000000 : ℝ) * x ^ 2 * t +
          (107088792809797787733963 / 3906250000000000000 : ℝ) * x * t ^ 2 +
          (36448501190527347111321 / 3906250000000000000 : ℝ) * t ^ 3 +
          (725359350325426033 / 390625000000000 : ℝ) * x ^ 4 +
          (312266685780411183 / 39062500000000 : ℝ) * x ^ 3 * t +
          (1229929614259056327 / 97656250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (422720685092795247 / 48828125000000 : ℝ) * x * t ^ 3 +
          (3432879528754257 / 1562500000000 : ℝ) * t ^ 4 +
          (81586031074325919 / 390625000000000 : ℝ) * x ^ 5 +
          (451328282576566183 / 390625000000000 : ℝ) * x ^ 4 * t +
          (241497915190882669 / 97656250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (252364423192865173 / 97656250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (10351957087754257 / 7812500000000 : ℝ) * x * t ^ 4 +
          (10438957087754257 / 39062500000000 : ℝ) * t ^ 5 + (5624 / 625 : ℝ) * x ^ 6 +
          (7824 / 125 : ℝ) * x ^ 5 * t + (107816 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (30656 / 125 : ℝ) * x ^ 3 * t ^ 3 + (4784 / 25 : ℝ) * x ^ 2 * t ^ 4 +
          (48768 / 625 : ℝ) * x * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y
      = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x
          ^ 2) (3 + x + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-440408184 / 3125 : ℝ) + (-43716426 / 625 : ℝ) * x + (-1380366 / 125 : ℝ) * x
      ^ 2 +
        (-2736 / 5 : ℝ) * x ^ 3) +
        √2 * (((311418566 / 3125 : ℝ) + (62041079 / 1250 : ℝ) * x + (992324 / 125 : ℝ) * x ^ 2 +
          (2052 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-6245370413 / 390625 : ℝ) + (-114357104 / 15625 : ℝ) * x +
        (-139536 / 125 : ℝ) * x ^ 2 + (-1392 / 25 : ℝ) * x ^ 3) +
        √2 * (((4416286142 / 390625 : ℝ) + (81005128 / 15625 : ℝ) * x + (99824 / 125 : ℝ) * x ^ 2 +
          (1044 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-559779968781 / 12500000 : ℝ) + (-671584971 / 31250 : ℝ) * x +
        (-2109033 / 625 : ℝ) * x ^ 2 + (-4272 / 25 : ℝ) * x ^ 3) +
        √2 * (((197908774327 / 6250000 : ℝ) + (1904430513 / 125000 : ℝ) * x +
          (1512822 / 625 : ℝ) * x ^ 2 + (3204 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((208780550848071 / 156250000000000 : ℝ) +
        (30648334586859723 / 125000000000000 : ℝ) * x +
        (574801476631197 / 3125000000000 : ℝ) * x ^ 2 +
        (4149155749581 / 125000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((10067216154183827 / 19531250000000000 : ℝ) +
        (2518082988972917 / 195312500000000 : ℝ) * x +
        (10227841562643 / 781250000000 : ℝ) * x ^ 2 + (2110973977857 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((77449145213343797158607 / 156250000000000 : ℝ) +
      (44018523212407211349 / 97656250000 : ℝ) * x +
      (256545441820493369 / 1562500000 : ℝ) * x ^ 2 + (59762799468476 / 1953125 : ℝ) * x ^ 3 +
      (238040163757 / 78125 : ℝ) * x ^ 4 + (2345510016 / 15625 : ℝ) * x ^ 5 +
      (1684224 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((13691203941037930066613 / 39062500000000 : ℝ) +
        (249006244571624302811 / 781250000000 : ℝ) * x +
        (45351180327895531 / 390625000 : ℝ) * x ^ 2 + (84516752443001 / 3906250 : ℝ) * x ^ 3 +
        (168311777052 / 78125 : ℝ) * x ^ 4 + (1658009328 / 15625 : ℝ) * x ^ 5 +
        (1188864 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((4842148960778581601071 / 39062500000000 : ℝ) +
      (44101423722423518649 / 390625000000 : ℝ) * x +
      (644300506076722639 / 15625000000 : ℝ) * x ^ 2 + (15082723049179 / 1953125 : ℝ) * x ^ 3 +
      (303113224033 / 390625 : ℝ) * x ^ 4 + (606739104 / 15625 : ℝ) * x ^ 5 +
      (445824 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((230480136772283428459053 / 1953125000000000000000000 : ℝ) +
          (8875437767422533592107491 / 39062500000000000000000 : ℝ) * x +
          (5308273621343300413811 / 19531250000000000000 : ℝ) * x ^ 2 +
          (43069187349394604881 / 195312500000000000 : ℝ) * x ^ 3 +
          (142074272284318703 / 976562500000000 : ℝ) * x ^ 4 +
          (2283555593281623 / 48828125000000 : ℝ) * x ^ 5 +
          (142402703841 / 30517578125 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2)
          (3 + x + 2) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-5174013 / 125 : ℝ) * X ^ 2 + (-156702171 / 6250 : ℝ) * X * Y +
      (-13489152 / 3125 : ℝ) * Y ^ 2 + (-14552013 / 625 : ℝ) * x * X ^ 2 +
      (-423702171 / 31250 : ℝ) * x * X * Y + (-34339152 / 15625 : ℝ) * x * Y ^ 2 +
      (-109224 / 25 : ℝ) * x ^ 2 * X ^ 2 + (-12816 / 5 : ℝ) * x ^ 2 * X * Y +
      (-10152 / 25 : ℝ) * x ^ 2 * Y ^ 2 + (-1368 / 5 : ℝ) * x ^ 3 * X ^ 2 +
      (-4272 / 25 : ℝ) * x ^ 3 * X * Y + (-696 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y
        := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-10473063 / 3125 : ℝ) + (-166142 / 125 : ℝ) * x + (-34038 / 25 : ℝ) * t +
        (-16007 / 125 : ℝ) * x ^ 2 + (-34038 / 125 : ℝ) * x * t + (-17019 / 125 : ℝ) * t ^ 2) +
        √2 * (((1724671 / 500 : ℝ) + (4850671 / 2500 : ℝ) * x + (5034671 / 2500 : ℝ) * t +
          (9102 / 25 : ℝ) * x ^ 2 + (19492 / 25 : ℝ) * x * t + (1986 / 5 : ℝ) * t ^ 2 +
          (114 / 5 : ℝ) * x ^ 3 + (1894 / 25 : ℝ) * x ^ 2 * t + (1986 / 25 : ℝ) * x * t ^ 2 +
          (662 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-330629157 / 781250 : ℝ) + (-103788 / 625 : ℝ) * x + (-20516 / 125 : ℝ) * t +
        (-2112 / 125 : ℝ) * x ^ 2 + (-20516 / 625 : ℝ) * x * t + (-10258 / 625 : ℝ) * t ^ 2) +
        √2 * (((1124096 / 3125 : ℝ) + (2861596 / 15625 : ℝ) * x + (2811596 / 15625 : ℝ) * t +
          (846 / 25 : ℝ) * x ^ 2 + (1636 / 25 : ℝ) * x * t + (162 / 5 : ℝ) * t ^ 2 +
          (58 / 25 : ℝ) * x ^ 3 + (166 / 25 : ℝ) * x ^ 2 * t + (162 / 25 : ℝ) * x * t ^ 2 +
          (54 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-28376616309 / 25000000 : ℝ) + (-56337 / 125 : ℝ) * x + (-56337 / 125 : ℝ) * t +
        (-56337 / 1250 : ℝ) * x ^ 2 + (-56337 / 625 : ℝ) * x * t + (-56337 / 1250 : ℝ) * t ^ 2) +
        √2 * (((52234057 / 50000 : ℝ) + (141234057 / 250000 : ℝ) * x + (141234057 / 250000 : ℝ) *
            t +
          (534 / 5 : ℝ) * x ^ 2 + (1068 / 5 : ℝ) * x * t + (534 / 5 : ℝ) * t ^ 2 +
          (178 / 25 : ℝ) * x ^ 3 + (534 / 25 : ℝ) * x ^ 2 * t + (534 / 25 : ℝ) * x * t ^ 2 +
          (178 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((76336303882623027 / 50000000000000 : ℝ) +
        (353704471479485027 / 250000000000000 : ℝ) * x +
        (371630001027093027 / 250000000000000 : ℝ) * t +
        (483538592234587 / 1250000000000 : ℝ) * x ^ 2 +
        (518956268942901 / 625000000000 : ℝ) * x * t +
        (106393406743341 / 250000000000 : ℝ) * t ^ 2 +
        (8061017305509 / 250000000000 : ℝ) * x ^ 3 +
        (133926024356439 / 1250000000000 : ℝ) * x ^ 2 * t +
        (140431406743341 / 1250000000000 : ℝ) * x * t ^ 2 +
        (46810468914447 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((104373117424167 / 1220703125000 : ℝ) + (36305196830593563 / 390625000000000 : ℝ) * x +
        (35292429877631063 / 390625000000000 : ℝ) * t +
        (38701233688251 / 1250000000000 : ℝ) * x ^ 2 +
        (37325334700933 / 625000000000 : ℝ) * x * t +
        (7351929855197 / 250000000000 : ℝ) * t ^ 2 +
        (4101219330873 / 1250000000000 : ℝ) * x ^ 3 +
        (11737972567671 / 1250000000000 : ℝ) * x ^ 2 * t +
        (11455129855197 / 1250000000000 : ℝ) * x * t ^ 2 +
        (3818376618399 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((267977107114830812519 / 625000000000000 : ℝ) + (1232780234089893 / 3125000000 : ℝ) * x +
      (270369273520929 / 625000000 : ℝ) * t + (922313565883553 / 6250000000 : ℝ) * x ^ 2 +
      (1055360040640929 / 3125000000 : ℝ) * x * t + (1125538249920929 / 6250000000 : ℝ) * t ^ 2 +
      (11361490589 / 390625 : ℝ) * x ^ 3 + (40967712343 / 390625 : ℝ) * x ^ 2 * t +
      (45271608999 / 390625 : ℝ) * x * t ^ 2 + (3153922441 / 78125 : ℝ) * t ^ 3 +
      (1007988469 / 312500 : ℝ) * x ^ 4 + (6467788633 / 390625 : ℝ) * x ^ 3 * t +
      (4455286703 / 156250 : ℝ) * x ^ 2 * t ^ 2 + (8001922441 / 390625 : ℝ) * x * t ^ 3 +
      (8233922441 / 1562500 : ℝ) * t ^ 4 + (119232 / 625 : ℝ) * x ^ 5 +
      (847424 / 625 : ℝ) * x ^ 4 * t + (2042752 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (454272 / 125 : ℝ) * x ^ 2 * t ^ 3 + (240128 / 125 : ℝ) * x * t ^ 4 +
      (48768 / 125 : ℝ) * t ^ 5 + (2752 / 625 : ℝ) * x ^ 6 + (28736 / 625 : ℝ) * x ^ 5 * t +
      (93344 / 625 : ℝ) * x ^ 4 * t ^ 2 + (1152 / 5 : ℝ) * x ^ 3 * t ^ 3 +
      (23456 / 125 : ℝ) * x ^ 2 * t ^ 4 + (48768 / 625 : ℝ) * x * t ^ 5 +
      (8128 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((183591242847391587 / 625000000000 : ℝ) + (817719717924591587 / 3125000000000 : ℝ) * x +
        (897111839329391587 / 3125000000000 : ℝ) * t + (7157211507811 / 78125000 : ℝ) * x ^ 2 +
        (8209438170103 / 39062500 : ℝ) * x * t + (1749250894723 / 15625000 : ℝ) * t ^ 2 +
        (245968765297 / 15625000 : ℝ) * x ^ 3 + (4465847622967 / 78125000 : ℝ) * x ^ 2 * t +
        (4941099294723 / 78125000 : ℝ) * x * t ^ 2 + (1714700298241 / 78125000 : ℝ) * t ^ 3 +
        (4093484 / 3125 : ℝ) * x ^ 4 + (106989584 / 15625 : ℝ) * x ^ 3 * t +
        (185420856 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (133087312 / 15625 : ℝ) * x * t ^ 3 +
        (271588 / 125 : ℝ) * t ^ 4 + (633244 / 15625 : ℝ) * x ^ 5 +
        (942332 / 3125 : ℝ) * x ^ 4 * t + (11549384 / 15625 : ℝ) * x ^ 3 * t ^ 2 +
        (12902728 / 15625 : ℝ) * x ^ 2 * t ^ 3 + (271588 / 625 : ℝ) * x * t ^ 4 +
        (271588 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((373516525186351 / 2500000000 : ℝ) + (933117418986351 / 6250000000 :
          ℝ) * x +
      (1029597510186351 / 6250000000 : ℝ) * t + (3796080857386351 / 62500000000 : ℝ) * x ^ 2 +
      (4360961267786351 / 31250000000 : ℝ) * x * t +
      (4669921450186351 / 62500000000 : ℝ) * t ^ 2 + (5075904127 / 390625 : ℝ) * x ^ 3 +
      (18336513749 / 390625 : ℝ) * x ^ 2 * t + (20305014547 / 390625 : ℝ) * x * t ^ 2 +
      (283616197 / 15625 : ℝ) * t ^ 3 + (2416560757 / 1562500 : ℝ) * x ^ 4 +
      (3101220871 / 390625 : ℝ) * x ^ 3 * t + (10687782841 / 781250 : ℝ) * x ^ 2 * t ^ 2 +
      (768416197 / 78125 : ℝ) * x * t ^ 3 + (791616197 / 312500 : ℝ) * t ^ 4 +
      (59616 / 625 : ℝ) * x ^ 5 + (423712 / 625 : ℝ) * x ^ 4 * t +
      (1021376 / 625 : ℝ) * x ^ 3 * t ^ 2 + (227136 / 125 : ℝ) * x ^ 2 * t ^ 3 +
      (120064 / 125 : ℝ) * x * t ^ 4 + (24384 / 125 : ℝ) * t ^ 5 + (1376 / 625 : ℝ) * x ^ 6 +
      (14368 / 625 : ℝ) * x ^ 5 * t + (46672 / 625 : ℝ) * x ^ 4 * t ^ 2 +
      (576 / 5 : ℝ) * x ^ 3 * t ^ 3 + (11728 / 125 : ℝ) * x ^ 2 * t ^ 4 +
      (24384 / 625 : ℝ) * x * t ^ 5 + (4064 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((416994077292473078844415147 / 31250000000000000000000 : ℝ) +
          (3817495938769379577107615147 / 156250000000000000000000 : ℝ) * x +
          (4156931872667596675536415147 / 156250000000000000000000 : ℝ) * t +
          (70354699518794349712491 / 3906250000000000000 : ℝ) * x ^ 2 +
          (79105085416595022923743 / 1953125000000000000 : ℝ) * x * t +
          (17001564273985316333963 / 781250000000000000 : ℝ) * t ^ 2 +
          (5330362987755975563657 / 781250000000000000 : ℝ) * x ^ 3 +
          (93894009633879191240927 / 3906250000000000000 : ℝ) * x ^ 2 * t +
          (103327608206824031733963 / 3906250000000000000 : ℝ) * x * t ^ 2 +
          (36448501190527347111321 / 3906250000000000000 : ℝ) * t ^ 3 +
          (53635301247680851 / 39062500000000 : ℝ) * x ^ 4 +
          (335641951855642969 / 48828125000000 : ℝ) * x ^ 3 * t +
          (1145649881229318767 / 97656250000000 : ℝ) * x ^ 2 * t ^ 2 +
          (412071925090317117 / 48828125000000 : ℝ) * x * t ^ 3 +
          (3432879528754257 / 1562500000000 : ℝ) * t ^ 4 +
          (26065721836302991 / 195312500000000 : ℝ) * x ^ 5 +
          (36305766316691623 / 39062500000000 : ℝ) * x ^ 4 * t +
          (217096903187908913 / 97656250000000 : ℝ) * x ^ 3 * t ^ 2 +
          (240854919191873921 / 97656250000000 : ℝ) * x ^ 2 * t ^ 3 +
          (10206957087754257 / 7812500000000 : ℝ) * x * t ^ 4 +
          (10438957087754257 / 39062500000000 : ℝ) * t ^ 5 + (2752 / 625 : ℝ) * x ^ 6 +
          (28736 / 625 : ℝ) * x ^ 5 * t + (93344 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (1152 / 5 : ℝ) * x ^ 3 * t ^ 3 + (23456 / 125 : ℝ) * x ^ 2 * t ^ 4 +
          (48768 / 625 : ℝ) * x * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t)
      X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (3 / 5) (101 / 100) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedGrid9Alpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedGrid9_OS_O1 hx ht,
      fun _ ht => mixedGrid9_OS_O4 hx ht, mixedGrid9_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid9_OElo_O1 hx ht,
      fun _ ht => mixedGrid9_OElo_O4 hx ht, mixedGrid9_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid9_OEhi_O1 hx ht,
      fun _ ht => mixedGrid9_OEhi_O4 hx ht, mixedGrid9_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid9_OOlo_O6 hx ht,
      fun _ ht => mixedGrid9_OOlo_O4 hx ht, mixedGrid9_OOlo_O3 hx, mixedGrid9_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedGrid9_OOhi_O6 hx ht,
      fun _ ht => mixedGrid9_OOhi_O4 hx ht, mixedGrid9_OOhi_O3 hx, mixedGrid9_OOhi_O5 hx⟩)
    B hgap

theorem mixedGrid9_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (3 / 5) (101 / 100) Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedGrid9Alpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedGrid9_ES_E1 hx X Y,
      fun _ ht X Y => mixedGrid9_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid9_EElo_E1 hx X Y,
      fun _ ht X Y => mixedGrid9_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedGrid9_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedGrid9_EEhi_E2 hx ht X Y⟩)
    B hgap x y

theorem mixedGrid9_iso_sig :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 (3 / 5) +
      (1681 / 3000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 :
          ℝ) (-1) ((3 / 5) + 1) +
      (8101761 / 8000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36
          / 25 : ℝ) 1 ((3 / 5) + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 (3 / 5) +
      (1681 / 3000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 :
          ℝ) (-1) ((3 / 5) + 1) +
      (8101761 / 8000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36
          / 25 : ℝ) 1 ((3 / 5) + 2) =
      ((-6231392733296054939 / 150000000000000 : ℝ)) +
      √2 * (((45917476933387529 / 1562500000000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-18721476087168209 / 1875000000000 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((8033297152312489271505119 / 468750000000000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedGrid9_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) (-1) ((3 / 5) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) (-1) ((3 / 5) + 3 + t) =
      ((2073 / 2500 : ℝ)) +
      √2 * (((126 / 125 : ℝ) + (7 / 25 : ℝ) * t) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((14092045442931 / 6250000000000 : ℝ) + (989949493659 / 2500000000000 : ℝ) * t))
    (by ring) (by positivity)

theorem mixedGrid9_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 ((3 / 5) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 ((3 / 5) + 4 + t) =
      ((-24023117209 / 6250000 : ℝ) + (-5183004 / 3125 : ℝ) * t + (-112674 / 625 : ℝ) * t ^ 2) +
      √2 * (((1043771211 / 312500 : ℝ) + (120710957 / 62500 : ℝ) * t + (49128 / 125 : ℝ) * t ^ 2 +
        (712 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((27495954215755893007 / 31250000000000000 : ℝ) +
      (6705099251606188809 / 6250000000000000 : ℝ) * t +
      (586783548651417 / 1562500000000 : ℝ) * t ^ 2 +
      (12586500705093 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedGrid9_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099 / 10000 : ℝ) ((101 / 100) + 4 + t) X
        Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-4246791313 / 1250000 : ℝ) + (-8526519 / 6250 : ℝ) * t + (-17019 / 125 : ℝ) *
      t ^ 2) +
        √2 * (((22145993079 / 6250000 : ℝ) + (12728491 / 6250 : ℝ) * t +
          (497493 / 1250 : ℝ) * t ^ 2 + (662 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-528641313 / 1250000 : ℝ) + (-2569629 / 15625 : ℝ) * t + (-10258 / 625 : ℝ) *
      t ^ 2) +
        √2 * (((279924231 / 781250 : ℝ) + (3599 / 20 : ℝ) * t + (40581 / 1250 : ℝ) * t ^ 2 +
          (54 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-28489402983 / 25000000 : ℝ) + (-28224837 / 62500 : ℝ) * t +
        (-56337 / 1250 : ℝ) * t ^ 2) +
        √2 * (((5251705947 / 5000000 : ℝ) + (141768591 / 250000 : ℝ) * t +
          (133767 / 1250 : ℝ) * t ^ 2 + (178 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1008520719947395483723 / 625000000000000000 : ℝ) +
        (947428560070448367 / 625000000000000 : ℝ) * t +
        (53337134778413841 / 125000000000000 : ℝ) * t ^ 2 +
        (46810468914447 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((6547182329119278747 / 78125000000000000 : ℝ) +
        (180062949096963 / 2000000000000 : ℝ) * t +
        (3687420057453697 / 125000000000000 : ℝ) * t ^ 2 +
        (3818376618399 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((58868021073563928921 / 125000000000000 : ℝ) +
      (716570098435883073 / 1562500000000 : ℝ) * t +
      (5828784931108229 / 31250000000 : ℝ) * t ^ 2 + (1608485560521 / 39062500 : ℝ) * t ^ 3 +
      (8310890341 / 1562500 : ℝ) * t ^ 4 + (6108192 / 15625 : ℝ) * t ^ 5 +
      (8128 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((20122234520047481307 / 62500000000000 : ℝ) +
        (947136603047663539 / 3125000000000 : ℝ) * t +
        (900145671606819 / 7812500000 : ℝ) * t ^ 2 + (1735046975573 / 78125000 : ℝ) * t ^ 3 +
        (34016397 / 15625 : ℝ) * t ^ 4 + (271588 / 3125 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((103987226699531677647 / 625000000000000 : ℝ) +
      (110055864039668211 / 625000000000 : ℝ) * t +
      (4858801642223443 / 62500000000 : ℝ) * t ^ 2 + (28985751291 / 1562500 : ℝ) * t ^ 3 +
      (799312987 / 312500 : ℝ) * t ^ 4 + (3054096 / 15625 : ℝ) * t ^ 5 +
      (4064 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((48843678656990319729053578467 / 3125000000000000000000000 : ℝ) +
          (4684338370761896378758596859 / 156250000000000000000000 : ℝ) * t +
          (9209900793652006665506539 / 390625000000000000000 : ℝ) * t ^ 2 +
          (38162207841013141412813 / 3906250000000000000 : ℝ) * t ^ 3 +
          (1750122671464882757 / 781250000000000 : ℝ) * t ^ 4 +
          (10469437087754257 / 39062500000000 : ℝ) * t ^ 5 + (8128 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099 / 10000 : ℝ) ((101 / 100) + 4 +
      t) X Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099 / 10000 : ℝ) (101 / 100) X Y +
      (20503 / 20502 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099
          / 10000 : ℝ) ((101 / 100) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 (3 /
          5) +
      (1681 / 3000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 :
          ℝ) (-1) ((3 / 5) + 1) +
      (8101761 / 8000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36
          / 25 : ℝ) 1 ((3 / 5) + 2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1144906912108369272070327 / 12813750000000000000 : ℝ)) +
        √2 * (((8433045793189886036197 / 133476562500000000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-692661076450001 / 128137500000 : ℝ)) +
        √2 * (((122448317168021 / 32034375000 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-799184026585291 / 56950000000 : ℝ)) +
        √2 * (((5085960299109743 / 512550000000 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((10548785248840986527784159562808890143056971 /
          100107421875000000000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
      (L := ((77825452148382508040394621834697089 / 889843750000000000000000000000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((104377985977012021660878924395667553727 / 182435765625000000000000000000 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((33212871760496775012652863176393451319 / 82096094531250000000000000000 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((14678400569337492230520999322671656663 /
          102620118164062500000000000000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact mixedGrid_sqrt2_lower_bound_hp (by positivity) (by positivity)
        (L := ((24099866276493667336491862127757271510788624068852869 /
            3283843781250000000000000000000000000000000000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099 / 10000 : ℝ) (101 / 100) X Y +
      (20503 / 20502 : ℝ) * (17 - 12 * √2) * evenQuad mixedGrid9Alpha (3 / 5) (101 / 100) (-20099
          / 10000 : ℝ) ((101 / 100) + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 : ℝ) 1 (3 /
          5) +
      (1681 / 3000 : ℝ) * (3 - 2 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36 / 25 :
          ℝ) (-1) ((3 / 5) + 1) +
      (8101761 / 8000000 : ℝ) * (17 - 12 * √2) * oddPsi mixedGrid9Alpha (3 / 5) (101 / 100) (-36
          / 25 : ℝ) 1 ((3 / 5) + 2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedGrid9Alpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec,
          pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-1163243085298938111479 / 53390625000000000 : ℝ) * X ^ 2 +
      (-29451212596421 / 4271250000 : ℝ) * X * Y + (-1777709662568 / 1334765625 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedGrid9_casimir_sigma : casimir3d (3 / 5) 0 = (-36 / 25 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid9_casimir_eps : casimir3d (101 / 100) 0 = (-20099 / 10000 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedGrid9_b2_eps : casimir3d_b2 (101 / 100) 0 = (20503 / 20502 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedGrid9_b1_sigma : rpB1 (3 / 5) 0 ((101 / 100) - (3 / 5)) = (1681 / 3000 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedGrid9_b2_sigma : rpB2Scalar (3 / 5) ((101 / 100) - (3 / 5)) = (8101761 / 8000000 :
    ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedGrid9_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedGrid9Alpha (3 / 5) (101 / 100) := by
  unfold mixedSigmaLead
  rw [mixedGrid9_casimir_sigma, mixedGrid9_b1_sigma, mixedGrid9_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedGrid9_iso_sig

theorem mixedGrid9_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((3 / 5) : ℝ) - (101 /
    100)) :=
  mixedGrid_kappa_p8 (by norm_num)

theorem mixedGrid9_isolated_nonneg (S : MixedCorrelator3DSolution (3 / 5) (101 / 100)) (x y : ℝ) :
    0 ≤ mixedPair mixedGrid9Alpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedGrid9Alpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedGrid9Alpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedGrid9_kappa_le mixedGrid9_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t
        ht => ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedGrid9_casimir_sigma, mixedGrid9_casimir_eps, mixedGrid9_b2_eps, mixedGrid9_b1_sigma,
        mixedGrid9_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedGrid9_iso_core X Y
  · rw [mixedGrid9_casimir_eps]; exact mixedGrid9_iso_etail ht X Y
  · rw [mixedGrid9_casimir_sigma]; exact mixedGrid9_iso_sm ht
  · rw [mixedGrid9_casimir_sigma]; exact mixedGrid9_iso_sp ht

/-- No unitary mixed-correlator crossing solution with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at
`(Δ_σ, Δ_ε) = `(3/5, 101/100)``. -/
theorem mixedGrid9_excludes (S : MixedCorrelator3DSolution (3 / 5) (101 / 100)) : False :=
  S.exclusion mixedGrid9Alpha mixedGrid9Alpha_identity_pos (mixedGrid9_isolated_nonneg S)
    (fun i x y => mixedGrid9_even_nonneg _ (S.gapE i) x y) (fun k => mixedGrid9_odd_nonneg _
        (S.gapO k))

/-- The same exclusion on exact odd blocks (no `c₀ ≤ c₂`, `c₁ ≤ c₃` hypothesis). -/
theorem mixedGrid9_excludes_exact (S : MixedCorrelator3DSolutionExact (3 / 5) (101 / 100)) :
    False :=
  mixedGrid9_excludes S.toSolution

end MixedGrid9
/-! ## Summary: the Twelve-Point Grid -/

section MixedGridSummary

/-- **Packet P8 with exact odd blocks:** no solution at `(Δ_σ, Δ_ε) = (3/5, 1)`. -/
theorem mixedIsl_excludes_exact (S : MixedCorrelator3DSolutionExact (3 / 5) 1) : False :=
  mixedIsl_excludes S.toSolution

/-- The twelve certified points: grid points 1–9 of this module, the two P9 certificates and the
P8 point. -/
def mixedGridPoints : List (ℝ × ℝ) :=
  [(51 / 100, 19 / 20), (51815 / 100000, 19 / 20), (53 / 100, 19 / 20),
    (51 / 100, 1), (53 / 100, 1), (51 / 100, 51 / 50), (51815 / 100000, 51 / 50),
    (53 / 100, 51 / 50), (3 / 5, 101 / 100), (51815 / 100000, 1),
    (51815 / 100000, 101815 / 100000), (3 / 5, 1)]

/-- **Grid exclusion.** At every point of `mixedGridPoints` there is no unitary 3D
mixed-correlator crossing solution with exact odd blocks and gaps `Δ_{σ'}, Δ_{ε'} ≥ 3`. -/
theorem mixedGrid_excludes_exact {ds de : ℝ} (h : (ds, de) ∈ mixedGridPoints)
    (S : MixedCorrelator3DSolutionExact ds de) : False := by
  simp only [mixedGridPoints, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mixedGrid1_excludes_exact S
  · exact mixedGrid2_excludes_exact S
  · exact mixedGrid3_excludes_exact S
  · exact mixedGrid4_excludes_exact S
  · exact mixedGrid5_excludes_exact S
  · exact mixedGrid6_excludes_exact S
  · exact mixedGrid7_excludes_exact S
  · exact mixedGrid8_excludes_exact S
  · exact mixedGrid9_excludes_exact S
  · exact mixedCert1_excludes_exact S
  · exact mixedCert2_excludes_exact S
  · exact mixedIsl_excludes_exact S

/-- Every grid point has `Δ_ε ≤ 51/50`. -/
theorem mixedGrid_de_le : ∀ p ∈ mixedGridPoints, p.2 ≤ 51 / 50 := by
  intro p hp
  simp only [mixedGridPoints, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The 3D Ising point `(0.51815, 1.4126)` is not a grid point. -/
theorem ising_not_mem_mixedGrid : ((51815 / 100000 : ℝ), (14126 / 10000 : ℝ)) ∉ mixedGridPoints :=
  fun h => by have := mixedGrid_de_le _ h; norm_num at this

/-- A solution with exact odd blocks at `Δ_σ = 0.51815` has `Δ_ε ∉ {19/20, 1, 1.01815, 51/50}`. -/
theorem MixedCorrelator3DSolutionExact.ising_grid_column {de : ℝ}
    (S : MixedCorrelator3DSolutionExact (51815 / 100000) de) :
    de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact mixedGrid2_excludes_exact S
  · exact mixedCert1_excludes_exact S
  · exact mixedCert2_excludes_exact S
  · exact mixedGrid7_excludes_exact S

end MixedGridSummary

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
