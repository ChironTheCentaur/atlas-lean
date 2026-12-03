/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# `Λ = 7` 3D Bootstrap: the First Spin-2 Primary Has `Δ < 315 / 100`

`Bootstrap3DHighOrder` packages the hypotheses of a unitary `Λ = 7` (10-component) 3D
`SO(4, 1)` crossing solution as `Unitary3DCrossingSolution7`, and uses them to bound the first
scalar. This module uses the same hypotheses to bound the first **spin-2** primary instead. At
`Δ_σ = 51815 / 100000` it proves:

* **`bootstrap3d_ising_lambda7_first_spin2_lt`:** every solution contains a spin-2 primary with
  `Δ < 315 / 100`. No scalar gap is assumed: scalars may sit anywhere above the unitarity
  bound `1 / 2`.
* **`bootstrap3d_ising_lambda7_first_spin2_lt_of_gap`:** if every scalar has `Δ ≥ 7 / 5`, there
  is a spin-2 primary with `Δ < 307 / 100`.

Since unitarity forces `Δ ≥ 3` for spin 2, both results place a spin-2 primary in a window just
above the stress-tensor dimension `3` (`[3, 3.15)` and `[3, 3.07)`).

## Method

Each bound is a dual functional `α` (10 rational entries) that is positive on the identity,
nonnegative on every scalar block above the gap, on every spin-2 block with `Δ` above the claimed
bound and on every unitary block of spin `ℓ ≥ 4`. The exclusion principle
`Unitary3DCrossingSolution7.exists_spin2_lt` then gives the spin-2 primary.

Positivity uses the reductions of `Bootstrap3DHighOrder`: the paired `(k = 0, 1)` radial term
with `b_2 ≥ 1`, the nonnegative tail of radial descendants starting at `Δ + 2`, and the exact
cubic dependence on the Casimir `C_2`. Two changes are needed for spin 2:

* The `C_2` range of each family is split at its midpoint and the cubic Bernstein reduction is
  applied on both halves (`fsCubic_halves_nonneg`). Without the split the reductions stall at
  about `3.16`.
* The scalar tail with no gap uses the range `C_2 ∈ [-9/4, q² + Δ₀ (Δ₀ - 3)]`, valid for
  `Δ₀ ≤ 3 / 2`.

This leaves `34` univariate test polynomials per functional in a parameter `s ≥ 0`, with
coefficients in `ℚ(√2)`. Each is certified as in `Bootstrap3DLambda7Sharp`: `√2` is replaced
coefficientwise by a twelve-digit rational bound, and the resulting rational polynomial is shown
nonnegative by nonnegative Bernstein coefficients on explicit subintervals of `[0, S]` and
nonnegative shifted coefficients on `[S, ∞)`. There are `47` subintervals for the zero-gap
functional and `59` for the gapped one. No grid in `Δ` or in the spin is used.

The functionals were found by a floating-point linear program over exactly these families (the
program is not part of the proof). A sampled program with exact `b_2(Δ, ℓ)` reaches about `3.12`
at zero scalar gap, so `315 / 100` is near what these hypotheses allow at `Λ = 7`.

## Scope note

Every theorem is an exact consequence of the unitary 3D `SO(4, 1)` radial-block crossing
hypotheses packaged in `Unitary3DCrossingSolution7`, in which the radial coefficients `c_k` with
`k ≥ 2` are only assumed nonnegative. Nothing here derives conformal invariance or the scaling
limit of the lattice `ℤ³` Ising model. The bound is on the first spin-2 primary; a bound on a
second spin-2 primary above the stress tensor does not follow at `Λ = 7`
(see `Bootstrap3DSpin2Gap`).
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section


/-! ## A. Twelve-digit `√2` bounds and `ℚ(√2)` sign certificates -/

section Spin2SqrtTwo

/-- Twelve-digit rational lower bound `141421356237 / 10¹¹ < √2`. -/
theorem fs_sqrt_two_gt : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Twelve-digit rational upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem fs_sqrt_two_lt : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Sign certificate for `A + B √2` with `B ≥ 0`, checked against the lower bound of `√2`. -/
theorem fs_qsqrt2_nonneg_of_nonneg {A B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ A + B * ((141421356237 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonneg_left fs_sqrt_two_gt.le hB
  linarith

/-- Sign certificate for `A + B √2` with `B ≤ 0`, checked against the upper bound of `√2`. -/
theorem fs_qsqrt2_nonneg_of_nonpos {A B : ℝ} (hB : B ≤ 0)
    (h : 0 ≤ A + B * ((141421356238 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonpos_left fs_sqrt_two_lt.le hB
  linarith

end Spin2SqrtTwo

/-! ## B. `Δ_σ`-independent transverse radial derivatives

The transverse slices `G₂, G₄, G₆` of the radial basis function do not depend on the external
dimension. The private helpers of `Bootstrap3DHighOrder` are restated here verbatim. -/

section Spin2Radial

private def fsG2R_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def fsG2R_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def fsG2R_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def fsG2R_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def fsG2R_4 (C2 p : ℝ) : ℝ :=
  (6063 : ℝ) / 2 * Real.sqrt 2 * p
   - (4550 : ℝ) * p ^ 2
   + (5400 : ℝ) * Real.sqrt 2 * p ^ 3
   - (3152 : ℝ) * p ^ 4
   + (672 : ℝ) * Real.sqrt 2 * p ^ 5
   - (128 : ℝ) * p ^ 6
   + (2304 : ℝ) * C2
   - (2252 : ℝ) * Real.sqrt 2 * C2 * p
   + (2416 : ℝ) * C2 * p ^ 2
   - (448 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (128 : ℝ) * C2 * p ^ 4

private def fsG2R_5 (C2 p : ℝ) : ℝ :=
  (-13185 : ℝ) / 2 * Real.sqrt 2 * p
   + (103194 : ℝ) * p ^ 2
   - (54724 : ℝ) * Real.sqrt 2 * p ^ 3
   + (56160 : ℝ) * p ^ 4
   - (12160 : ℝ) * Real.sqrt 2 * p ^ 5
   + (3456 : ℝ) * p ^ 6
   - (256 : ℝ) * Real.sqrt 2 * p ^ 7
   - (23040 : ℝ) * C2
   + (33724 : ℝ) * Real.sqrt 2 * C2 * p
   - (31280 : ℝ) * C2 * p ^ 2
   + (9760 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (2560 : ℝ) * C2 * p ^ 4
   + (256 : ℝ) * Real.sqrt 2 * C2 * p ^ 5

private lemma fsCas3d_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff fsG2R_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff fsG2R_0 fsG2R_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff fsG2R_0 fsG2R_1 fsG2R_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff fsG2R_0 fsG2R_1 fsG2R_2 fsG2R_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff fsG2R_1 fsG2R_2 fsG2R_3 fsG2R_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = fsG2R_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff fsG2R_2 fsG2R_3 fsG2R_4 fsG2R_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def fsG4R_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def fsG4R_1 (C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * Real.sqrt 2 * p
   + (643 : ℝ) / 8 * p ^ 2
   - (31 : ℝ) / 4 * Real.sqrt 2 * p ^ 3
   - (14 : ℝ) * p ^ 4
   + (2 : ℝ) * Real.sqrt 2 * p ^ 5
   - (19 : ℝ) * C2
   + (21 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   + (18 : ℝ) * C2 * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (4 : ℝ) * C2 ^ 2
   + (2 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p

private def fsG4R_2 (C2 p : ℝ) : ℝ :=
  (13895 : ℝ) / 32 * Real.sqrt 2 * p
   - (3547 : ℝ) / 8 * p ^ 2
   + (229 : ℝ) * Real.sqrt 2 * p ^ 3
   + (13 : ℝ) * p ^ 4
   - (38 : ℝ) * Real.sqrt 2 * p ^ 5
   + (8 : ℝ) * p ^ 6
   + (268 : ℝ) * C2
   - (103 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (42 : ℝ) * C2 * p ^ 2
   + (56 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   - (16 : ℝ) * C2 * p ^ 4
   + (40 : ℝ) * C2 ^ 2
   - (18 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p
   + (8 : ℝ) * C2 ^ 2 * p ^ 2

private def fsG4R_3 (C2 p : ℝ) : ℝ :=
  (-38457 : ℝ) / 32 * Real.sqrt 2 * p
   + (84837 : ℝ) / 8 * p ^ 2
   - (12127 : ℝ) / 4 * Real.sqrt 2 * p ^ 3
   + (644 : ℝ) * p ^ 4
   + (252 : ℝ) * Real.sqrt 2 * p ^ 5
   - (200 : ℝ) * p ^ 6
   + (16 : ℝ) * Real.sqrt 2 * p ^ 7
   - (2328 : ℝ) * C2
   + (4035 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   + (658 : ℝ) * C2 * p ^ 2
   - (508 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (320 : ℝ) * C2 * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 5
   - (384 : ℝ) * C2 ^ 2
   + (278 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p
   - (120 : ℝ) * C2 ^ 2 * p ^ 2
   + (16 : ℝ) * Real.sqrt 2 * C2 ^ 2 * p ^ 3

private lemma fsCas3d_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := fsCas3d_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff fsG2R_0 fsG2R_1 fsG2R_2 fsG4R_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff fsG2R_0 fsG2R_1 fsG2R_2 fsG2R_3 fsG4R_0 fsG4R_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff fsG2R_1 fsG2R_2 fsG2R_3 fsG2R_4 fsG4R_0 fsG4R_1 fsG4R_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = fsG4R_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff fsG2R_2 fsG2R_3 fsG2R_4 fsG2R_5 fsG4R_0 fsG4R_1 fsG4R_2 fsG4R_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def fsG6R_0 (C2 p : ℝ) : ℝ :=
  (9125 : ℝ) / 384 * Real.sqrt 2 * p
   - (641 : ℝ) / 96 * p ^ 2
   - (293 : ℝ) / 24 * Real.sqrt 2 * p ^ 3
   + (191 : ℝ) / 36 * p ^ 4
   + (1 : ℝ) / 2 * Real.sqrt 2 * p ^ 5
   - (2 : ℝ) / 9 * p ^ 6
   + (233 : ℝ) / 18 * C2
   + (183 : ℝ) / 16 * Real.sqrt 2 * C2 * p
   - (355 : ℝ) / 36 * C2 * p ^ 2
   - (1 : ℝ) * Real.sqrt 2 * C2 * p ^ 3
   + (2 : ℝ) / 3 * C2 * p ^ 4
   + (41 : ℝ) / 9 * C2 ^ 2
   + (1 : ℝ) / 2 * Real.sqrt 2 * C2 ^ 2 * p
   - (2 : ℝ) / 3 * C2 ^ 2 * p ^ 2
   + (2 : ℝ) / 9 * C2 ^ 3

private def fsG6R_1 (C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * Real.sqrt 2 * p
   + (30863 : ℝ) / 96 * p ^ 2
   + (107 : ℝ) / 16 * Real.sqrt 2 * p ^ 3
   - (637 : ℝ) / 6 * p ^ 4
   + (118 : ℝ) / 9 * Real.sqrt 2 * p ^ 5
   + (10 : ℝ) / 3 * p ^ 6
   - (4 : ℝ) / 9 * Real.sqrt 2 * p ^ 7
   - (81 : ℝ) * C2
   + (2549 : ℝ) / 144 * Real.sqrt 2 * C2 * p
   + (1589 : ℝ) / 12 * C2 * p ^ 2
   - (445 : ℝ) / 18 * Real.sqrt 2 * C2 * p ^ 3
   - (8 : ℝ) * C2 * p ^ 4
   + (4 : ℝ) / 3 * Real.sqrt 2 * C2 * p ^ 5
   - (88 : ℝ) / 3 * C2 ^ 2
   + (209 : ℝ) / 18 * Real.sqrt 2 * C2 ^ 2 * p
   + (6 : ℝ) * C2 ^ 2 * p ^ 2
   - (4 : ℝ) / 3 * Real.sqrt 2 * C2 ^ 2 * p ^ 3
   - (4 : ℝ) / 3 * C2 ^ 3
   + (4 : ℝ) / 9 * Real.sqrt 2 * C2 ^ 3 * p

private lemma fsCas3d_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = fsG6R_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = fsG6R_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := fsCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := fsCas3d_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = fsG6R_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold fsG2R_1 fsG2R_2 fsG4R_0 fsG4R_1 fsG4R_2 fsG6R_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = fsG6R_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold fsG2R_2 fsG2R_3 fsG4R_0 fsG4R_1 fsG4R_2 fsG4R_3 fsG6R_0 fsG6R_1; ring
  exact ⟨h0, h1⟩

end Spin2Radial

/-! ## C. Exact `ℚ(√2)[Δ_σ, C_2, p]` form of the `Λ = 7` radial basis vector -/

section Spin2Basis

/-- `A`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_0 (a _C2 _p : ℝ) : ℝ :=
  (-4 : ℝ) * a

/-- `B`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_0 (_a _C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

/-- `A`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_1 (a _C2 p : ℝ) : ℝ :=
  (-4 : ℝ) * p ^ 2 - (16 : ℝ) / 3 * a - (16 : ℝ) * a * p ^ 2 + (16 : ℝ) * a ^ 2
    - (32 : ℝ) / 3 * a ^ 3

/-- `B`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_1 (a _C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 3 * p + (8 : ℝ) / 3 * p ^ 3 - (4 : ℝ) * a * p + (16 : ℝ) * a ^ 2 * p

/-- `A`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_2 (a _C2 p : ℝ) : ℝ :=
  (-41 : ℝ) / 3 * p ^ 2 - (16 : ℝ) / 3 * p ^ 4 - (64 : ℝ) / 5 * a - (140 : ℝ) / 3 * a * p ^ 2
    - (32 : ℝ) / 3 * a * p ^ 4 + (160 : ℝ) / 3 * a ^ 2 + (32 : ℝ) * a ^ 2 * p ^ 2
    - (224 : ℝ) / 3 * a ^ 3 - (128 : ℝ) / 3 * a ^ 3 * p ^ 2 + (128 : ℝ) / 3 * a ^ 4
    - (128 : ℝ) / 15 * a ^ 5

/-- `B`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_2 (a _C2 p : ℝ) : ℝ :=
  (107 : ℝ) / 20 * p + (34 : ℝ) / 3 * p ^ 3 + (16 : ℝ) / 15 * p ^ 5 - (11 : ℝ) * a * p
    + (16 : ℝ) / 3 * a * p ^ 3 + (184 : ℝ) / 3 * a ^ 2 * p + (64 : ℝ) / 3 * a ^ 2 * p ^ 3
    - (160 : ℝ) / 3 * a ^ 3 * p + (64 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_3 (a _C2 p : ℝ) : ℝ :=
  (-1391 : ℝ) / 30 * p ^ 2 - (32 : ℝ) * p ^ 4 - (32 : ℝ) / 15 * p ^ 6 - (256 : ℝ) / 7 * a
    - (6526 : ℝ) / 45 * a * p ^ 2 - (176 : ℝ) / 3 * a * p ^ 4 - (128 : ℝ) / 45 * a * p ^ 6
    + (896 : ℝ) / 5 * a ^ 2 + (152 : ℝ) * a ^ 2 * p ^ 2 - (14848 : ℝ) / 45 * a ^ 3
    - (2528 : ℝ) / 9 * a ^ 3 * p ^ 2 - (256 : ℝ) / 9 * a ^ 3 * p ^ 4 + (896 : ℝ) / 3 * a ^ 4
    + (128 : ℝ) * a ^ 4 * p ^ 2 - (1280 : ℝ) / 9 * a ^ 5 - (512 : ℝ) / 15 * a ^ 5 * p ^ 2
    + (512 : ℝ) / 15 * a ^ 6 - (1024 : ℝ) / 315 * a ^ 7

/-- `B`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_3 (a _C2 p : ℝ) : ℝ :=
  (835 : ℝ) / 56 * p + (1963 : ℝ) / 45 * p ^ 3 + (80 : ℝ) / 9 * p ^ 5 + (64 : ℝ) / 315 * p ^ 7
    - (983 : ℝ) / 30 * a * p + (88 : ℝ) / 3 * a * p ^ 3 + (32 : ℝ) / 5 * a * p ^ 5
    + (9754 : ℝ) / 45 * a ^ 2 * p + (944 : ℝ) / 9 * a ^ 2 * p ^ 3 + (128 : ℝ) / 15 * a ^ 2 * p ^ 5
    - (296 : ℝ) * a ^ 3 * p - (128 : ℝ) / 3 * a ^ 3 * p ^ 3 + (224 : ℝ) * a ^ 4 * p
    + (256 : ℝ) / 9 * a ^ 4 * p ^ 3 - (384 : ℝ) / 5 * a ^ 5 * p + (512 : ℝ) / 45 * a ^ 6 * p

/-- `A`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_4 (a C2 p : ℝ) : ℝ :=
  (18 : ℝ) * p ^ 2 - (4 : ℝ) * C2 - (16 : ℝ) * a + (8 : ℝ) * a * p ^ 2 - (8 : ℝ) * a * C2
    + (16 : ℝ) * a ^ 2

/-- `B`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_4 (a C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * p - (4 : ℝ) * p ^ 3 + (4 : ℝ) * C2 * p - (22 : ℝ) * a * p

/-- `A`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_5 (a C2 p : ℝ) : ℝ :=
  (427 : ℝ) / 3 * p ^ 2 + (128 : ℝ) / 3 * p ^ 4 - (32 : ℝ) * C2 - (24 : ℝ) * C2 * p ^ 2
    - (128 : ℝ) * a - (28 : ℝ) / 3 * a * p ^ 2 + (32 : ℝ) * a * p ^ 4 - (176 : ℝ) / 3 * a * C2
    - (32 : ℝ) * a * C2 * p ^ 2 + (832 : ℝ) / 3 * a ^ 2 + (176 : ℝ) * a ^ 2 * p ^ 2
    - (192 : ℝ) * a ^ 3 + (64 : ℝ) / 3 * a ^ 3 * p ^ 2 - (64 : ℝ) / 3 * a ^ 3 * C2
    + (128 : ℝ) / 3 * a ^ 4

/-- `B`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_5 (a C2 p : ℝ) : ℝ :=
  (-29 : ℝ) / 4 * p - (170 : ℝ) / 3 * p ^ 3 - (16 : ℝ) / 3 * p ^ 5 + (122 : ℝ) / 3 * C2 * p
    + (16 : ℝ) / 3 * C2 * p ^ 3 - (199 : ℝ) * a * p - (272 : ℝ) / 3 * a * p ^ 3
    + (24 : ℝ) * a * C2 * p + (196 : ℝ) * a ^ 2 * p - (32 : ℝ) * a ^ 2 * p ^ 3
    + (32 : ℝ) * a ^ 2 * C2 * p - (304 : ℝ) / 3 * a ^ 3 * p

/-- `A`-part of component `6` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_6 (a C2 p : ℝ) : ℝ :=
  (17199 : ℝ) / 20 * p ^ 2 + (468 : ℝ) * p ^ 4 + (144 : ℝ) / 5 * p ^ 6 - (192 : ℝ) * C2
    - (782 : ℝ) / 3 * C2 * p ^ 2 - (64 : ℝ) / 3 * C2 * p ^ 4 - (768 : ℝ) * a
    - (3401 : ℝ) / 15 * a * p ^ 2 + (376 : ℝ) * a * p ^ 4 + (64 : ℝ) / 3 * a * p ^ 6
    - (5024 : ℝ) / 15 * a * C2 - (1048 : ℝ) / 3 * a * C2 * p ^ 2 - (64 : ℝ) / 3 * a * C2 * p ^ 4
    + (11136 : ℝ) / 5 * a ^ 2 + (6344 : ℝ) / 3 * a ^ 2 * p ^ 2 + (256 : ℝ) * a ^ 2 * p ^ 4
    - (32 : ℝ) / 3 * a ^ 2 * C2 - (64 : ℝ) * a ^ 2 * C2 * p ^ 2 - (7424 : ℝ) / 3 * a ^ 3
    - (800 : ℝ) * a ^ 3 * p ^ 2 + (256 : ℝ) / 3 * a ^ 3 * p ^ 4 - (192 : ℝ) * a ^ 3 * C2
    - (256 : ℝ) / 3 * a ^ 3 * C2 * p ^ 2 + (3968 : ℝ) / 3 * a ^ 4 + (832 : ℝ) / 3 * a ^ 4 * p ^ 2
    + (128 : ℝ) / 3 * a ^ 4 * C2 - (1024 : ℝ) / 3 * a ^ 5 + (256 : ℝ) / 15 * a ^ 5 * p ^ 2
    - (256 : ℝ) / 15 * a ^ 5 * C2 + (512 : ℝ) / 15 * a ^ 6

/-- `B`-part of component `6` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_6 (a C2 p : ℝ) : ℝ :=
  (-879 : ℝ) / 16 * p - (13681 : ℝ) / 30 * p ^ 3 - (304 : ℝ) / 3 * p ^ 5 - (32 : ℝ) / 15 * p ^ 7
    + (8431 : ℝ) / 30 * C2 * p + (244 : ℝ) / 3 * C2 * p ^ 3 + (32 : ℝ) / 15 * C2 * p ^ 5
    - (25009 : ℝ) / 20 * a * p - (2636 : ℝ) / 3 * a * p ^ 3 - (1424 : ℝ) / 15 * a * p ^ 5
    + (234 : ℝ) * a * C2 * p + (160 : ℝ) / 3 * a * C2 * p ^ 3 + (2002 : ℝ) * a ^ 2 * p
    - (112 : ℝ) / 3 * a ^ 2 * p ^ 3 - (128 : ℝ) / 3 * a ^ 2 * p ^ 5 + (848 : ℝ) / 3 * a ^ 2 * C2 * p
    + (128 : ℝ) / 3 * a ^ 2 * C2 * p ^ 3 - (5672 : ℝ) / 3 * a ^ 3 * p
    - (640 : ℝ) / 3 * a ^ 3 * p ^ 3 - (64 : ℝ) / 3 * a ^ 3 * C2 * p + (2096 : ℝ) / 3 * a ^ 4 * p
    - (128 : ℝ) / 3 * a ^ 4 * p ^ 3 + (128 : ℝ) / 3 * a ^ 4 * C2 * p - (576 : ℝ) / 5 * a ^ 5 * p

/-- `A`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_7 (a C2 p : ℝ) : ℝ :=
  (643 : ℝ) / 8 * p ^ 2 - (14 : ℝ) * p ^ 4 - (19 : ℝ) * C2 + (18 : ℝ) * C2 * p ^ 2
    - (4 : ℝ) * C2 ^ 2 - (64 : ℝ) * a - (55 : ℝ) / 2 * a * p ^ 2 - (4 : ℝ) * a * p ^ 4
    - (34 : ℝ) * a * C2 + (8 : ℝ) * a * C2 * p ^ 2 - (4 : ℝ) * a * C2 ^ 2 + (96 : ℝ) * a ^ 2
    - (32 : ℝ) * a ^ 2 * p ^ 2 + (32 : ℝ) * a ^ 2 * C2 - (32 : ℝ) * a ^ 3

/-- `B`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_7 (a C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * p - (31 : ℝ) / 4 * p ^ 3 + (2 : ℝ) * p ^ 5 + (21 : ℝ) / 2 * C2 * p
    - (4 : ℝ) * C2 * p ^ 3 + (2 : ℝ) * C2 ^ 2 * p - (821 : ℝ) / 8 * a * p + (26 : ℝ) * a * p ^ 3
    - (26 : ℝ) * a * C2 * p + (72 : ℝ) * a ^ 2 * p

/-- `A`-part of component `8` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_8 (a C2 p : ℝ) : ℝ :=
  (28279 : ℝ) / 16 * p ^ 2 + (322 : ℝ) / 3 * p ^ 4 - (100 : ℝ) / 3 * p ^ 6 - (388 : ℝ) * C2
    + (329 : ℝ) / 3 * C2 * p ^ 2 + (160 : ℝ) / 3 * C2 * p ^ 4 - (64 : ℝ) * C2 ^ 2
    - (20 : ℝ) * C2 ^ 2 * p ^ 2 - (1280 : ℝ) * a - (5033 : ℝ) / 12 * a * p ^ 2
    - (18 : ℝ) * a * p ^ 4 - (16 : ℝ) * a * p ^ 6 - (676 : ℝ) * a * C2
    - (28 : ℝ) / 3 * a * C2 * p ^ 2 + (32 : ℝ) * a * C2 * p ^ 4 - (208 : ℝ) / 3 * a * C2 ^ 2
    - (16 : ℝ) * a * C2 ^ 2 * p ^ 2 + (8576 : ℝ) / 3 * a ^ 2 + (4291 : ℝ) / 3 * a ^ 2 * p ^ 2
    - (224 : ℝ) * a ^ 2 * p ^ 4 + (1232 : ℝ) / 3 * a ^ 2 * C2 + (240 : ℝ) * a ^ 2 * C2 * p ^ 2
    - (16 : ℝ) * a ^ 2 * C2 ^ 2 - (6656 : ℝ) / 3 * a ^ 3 - (860 : ℝ) / 3 * a ^ 3 * p ^ 2
    - (32 : ℝ) / 3 * a ^ 3 * p ^ 4 - (304 : ℝ) * a ^ 3 * C2 + (64 : ℝ) / 3 * a ^ 3 * C2 * p ^ 2
    - (32 : ℝ) / 3 * a ^ 3 * C2 ^ 2 + (2176 : ℝ) / 3 * a ^ 4 - (256 : ℝ) / 3 * a ^ 4 * p ^ 2
    + (256 : ℝ) / 3 * a ^ 4 * C2 - (256 : ℝ) / 3 * a ^ 5

/-- `B`-part of component `8` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_8 (a C2 p : ℝ) : ℝ :=
  (-12819 : ℝ) / 64 * p - (12127 : ℝ) / 24 * p ^ 3 + (42 : ℝ) * p ^ 5 + (8 : ℝ) / 3 * p ^ 7
    + (1345 : ℝ) / 4 * C2 * p - (254 : ℝ) / 3 * C2 * p ^ 3 - (16 : ℝ) / 3 * C2 * p ^ 5
    + (139 : ℝ) / 3 * C2 ^ 2 * p + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3 - (107603 : ℝ) / 48 * a * p
    - (1201 : ℝ) / 3 * a * p ^ 3 + (268 : ℝ) / 3 * a * p ^ 5 - (147 : ℝ) * a * C2 * p
    - (352 : ℝ) / 3 * a * C2 * p ^ 3 + (28 : ℝ) * a * C2 ^ 2 * p + (30097 : ℝ) / 12 * a ^ 2 * p
    - (50 : ℝ) / 3 * a ^ 2 * p ^ 3 + (16 : ℝ) * a ^ 2 * p ^ 5 + (284 : ℝ) * a ^ 2 * C2 * p
    - (32 : ℝ) * a ^ 2 * C2 * p ^ 3 + (16 : ℝ) * a ^ 2 * C2 ^ 2 * p - (1415 : ℝ) * a ^ 3 * p
    + (464 : ℝ) / 3 * a ^ 3 * p ^ 3 - (464 : ℝ) / 3 * a ^ 3 * C2 * p + (832 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `9` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisA_9 (a C2 p : ℝ) : ℝ :=
  (30863 : ℝ) / 96 * p ^ 2 - (637 : ℝ) / 6 * p ^ 4 + (10 : ℝ) / 3 * p ^ 6 - (81 : ℝ) * C2
    + (1589 : ℝ) / 12 * C2 * p ^ 2 - (8 : ℝ) * C2 * p ^ 4 - (88 : ℝ) / 3 * C2 ^ 2
    + (6 : ℝ) * C2 ^ 2 * p ^ 2 - (4 : ℝ) / 3 * C2 ^ 3 - (256 : ℝ) * a - (6259 : ℝ) / 24 * a * p ^ 2
    + (169 : ℝ) / 9 * a * p ^ 4 + (8 : ℝ) / 9 * a * p ^ 6 - (1294 : ℝ) / 9 * a * C2
    - (5 : ℝ) / 9 * a * C2 * p ^ 2 - (8 : ℝ) / 3 * a * C2 * p ^ 4 - (164 : ℝ) / 9 * a * C2 ^ 2
    + (8 : ℝ) / 3 * a * C2 ^ 2 * p ^ 2 - (8 : ℝ) / 9 * a * C2 ^ 3 + (1408 : ℝ) / 3 * a ^ 2
    - (98 : ℝ) * a ^ 2 * p ^ 2 + (16 : ℝ) * a ^ 2 * p ^ 4 + (232 : ℝ) * a ^ 2 * C2
    - (32 : ℝ) * a ^ 2 * C2 * p ^ 2 + (16 : ℝ) * a ^ 2 * C2 ^ 2 - (256 : ℝ) * a ^ 3
    + (64 : ℝ) * a ^ 3 * p ^ 2 - (64 : ℝ) * a ^ 3 * C2 + (128 : ℝ) / 3 * a ^ 4

/-- `B`-part of component `9` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def fsBasisB_9 (a C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * p + (107 : ℝ) / 16 * p ^ 3 + (118 : ℝ) / 9 * p ^ 5 - (4 : ℝ) / 9 * p ^ 7
    + (2549 : ℝ) / 144 * C2 * p - (445 : ℝ) / 18 * C2 * p ^ 3 + (4 : ℝ) / 3 * C2 * p ^ 5
    + (209 : ℝ) / 18 * C2 ^ 2 * p - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3 + (4 : ℝ) / 9 * C2 ^ 3 * p
    - (14603 : ℝ) / 32 * a * p + (911 : ℝ) / 6 * a * p ^ 3 - (10 : ℝ) * a * p ^ 5
    - (639 : ℝ) / 4 * a * C2 * p + (20 : ℝ) * a * C2 * p ^ 3 - (10 : ℝ) * a * C2 ^ 2 * p
    + (1053 : ℝ) / 2 * a ^ 2 * p - (72 : ℝ) * a ^ 2 * p ^ 3 + (72 : ℝ) * a ^ 2 * C2 * p
    - (400 : ℝ) / 3 * a ^ 3 * p

theorem fsRadialBasisVec3D7_eq_0 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 0 =
      fsBasisA_0 a C2 p + fsBasisB_0 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    fsBasisA_0,
    fsBasisB_0]
  ring

theorem fsRadialBasisVec3D7_eq_1 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 1 =
      fsBasisA_1 a C2 p + fsBasisB_1 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    fsBasisA_1,
    fsBasisB_1]
  ring

theorem fsRadialBasisVec3D7_eq_2 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 2 =
      fsBasisA_2 a C2 p + fsBasisB_2 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    fsBasisA_2,
    fsBasisB_2]
  ring

theorem fsRadialBasisVec3D7_eq_3 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 3 =
      fsBasisA_3 a C2 p + fsBasisB_3 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    fsBasisA_3,
    fsBasisB_3]
  ring

theorem fsRadialBasisVec3D7_eq_4 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 4 =
      fsBasisA_4 a C2 p + fsBasisB_4 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := fsCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff fsBasisA_4 fsBasisB_4 fsG2R_0 fsG2R_1
  ring

theorem fsRadialBasisVec3D7_eq_5 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 5 =
      fsBasisA_5 a C2 p + fsBasisB_5 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := fsCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff fsBasisA_5 fsBasisB_5 fsG2R_0 fsG2R_1 fsG2R_2 fsG2R_3
  ring

theorem fsRadialBasisVec3D7_eq_6 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 6 =
      fsBasisA_6 a C2 p + fsBasisB_6 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := fsCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff fsBasisA_6 fsBasisB_6 fsG2R_0 fsG2R_1 fsG2R_2 fsG2R_3 fsG2R_4 fsG2R_5
  ring

theorem fsRadialBasisVec3D7_eq_7 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 7 =
      fsBasisA_7 a C2 p + fsBasisB_7 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := fsCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := fsCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff fsBasisA_7 fsBasisB_7 fsG2R_0 fsG2R_1 fsG4R_0 fsG4R_1
  ring

theorem fsRadialBasisVec3D7_eq_8 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 8 =
      fsBasisA_8 a C2 p + fsBasisB_8 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := fsCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := fsCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff fsBasisA_8 fsBasisB_8 fsG2R_0 fsG2R_1 fsG2R_2 fsG2R_3
    fsG4R_0 fsG4R_1 fsG4R_2 fsG4R_3
  ring

theorem fsRadialBasisVec3D7_eq_9 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 9 =
      fsBasisA_9 a C2 p + fsBasisB_9 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := fsCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := fsCas3d_G4_radial C2 p
  obtain ⟨g60, g61⟩ := fsCas3d_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff fsBasisA_9 fsBasisB_9 fsG2R_0 fsG2R_1 fsG4R_0 fsG4R_1 fsG6R_0 fsG6R_1
  ring

end Spin2Basis


/-! ## C'. Shared helpers -/

section Spin2Shared

/-- Gap between `√2` and its twelve-digit lower bound. -/
def fsGapLo : ℝ := Real.sqrt 2 - (141421356237 : ℝ) / 100000000000

/-- Gap between the twelve-digit upper bound of `√2` and `√2`. -/
def fsGapHi : ℝ := (141421356238 : ℝ) / 100000000000 - Real.sqrt 2

theorem fsGapLo_nonneg : 0 ≤ fsGapLo := by
  unfold fsGapLo; linarith [fs_sqrt_two_gt]

theorem fsGapHi_nonneg : 0 ≤ fsGapHi := by
  unfold fsGapHi; linarith [fs_sqrt_two_lt]

private lemma fsSum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Cubic Bernstein reduction on `[L, U]` split at the midpoint `M = (L + U) / 2`: the eight
Bernstein coefficients on `[L, M]` and `[M, U]` being nonnegative gives nonnegativity of the
cubic on `[L, U]`. -/
theorem fsCubic_halves_nonneg {c0 c1 c2 c3 L U C2 : ℝ} (hL : L ≤ C2) (hU : C2 ≤ U)
    (h00 : 0 ≤ bernB0 c0 c1 c2 c3 L) (h01 : 0 ≤ bernB1 c0 c1 c2 c3 L ((L + U) / 2))
    (h02 : 0 ≤ bernB2 c0 c1 c2 c3 L ((L + U) / 2))
    (h03 : 0 ≤ bernB3 c0 c1 c2 c3 L ((L + U) / 2))
    (h10 : 0 ≤ bernB0 c0 c1 c2 c3 ((L + U) / 2))
    (h11 : 0 ≤ bernB1 c0 c1 c2 c3 ((L + U) / 2) U)
    (h12 : 0 ≤ bernB2 c0 c1 c2 c3 ((L + U) / 2) U)
    (h13 : 0 ≤ bernB3 c0 c1 c2 c3 ((L + U) / 2) U) :
    0 ≤ c0 + c1 * C2 + c2 * C2 ^ 2 + c3 * C2 ^ 3 := by
  rcases le_total C2 ((L + U) / 2) with h | h
  · exact cubic_bernstein_nonneg hL h h00 h01 h02 h03
  · exact cubic_bernstein_nonneg h hU h10 h11 h12 h13

end Spin2Shared

/-! ## C''. Spin-2 exclusion principle -/

section Spin2Principle

/-- **Generic `Λ = 7` spin-2 exclusion principle.** Suppose a 10-component functional `α` is
strictly positive on the identity, nonnegative on every scalar block with `Δ ≥ Δ₀`, on every
spin-2 block with `Δ ≥ Δ_T`, and on every unitary block of spin `ℓ ≥ 4`. Then every
`S : Unitary3DCrossingSolution7 a` whose scalars all have `Δ ≥ Δ₀` contains a spin-2 primary
with `Δ < Δ_T`. -/
theorem Unitary3DCrossingSolution7.exists_spin2_lt {a Δ₀ Δ_T : ℝ}
    (S : Unitary3DCrossingSolution7 a) (α : Fin 10 → ℝ)
    (hgap : ∀ i : S.ι, S.spin i = 0 → Δ₀ ≤ S.dim i)
    (hid : 0 < ∑ j : Fin 10, α j * identity3dCrossingVec7 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData7 a Δ 0), 1 / 2 < Δ → Δ₀ ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin2 : ∀ (Δ : ℝ) (B : Unitary3DBlockData7 a Δ 2), Δ_T ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData7 a Δ ℓ), 4 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 2 ∧ S.dim i < Δ_T := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 10, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData7 a (S.dim i) ℓ),
        (ℓ = 0 → Δ₀ ≤ S.dim i) → (ℓ = 2 → Δ_T ≤ S.dim i) →
          0 ≤ ∑ j : Fin 10, α j * B.crossingVec j from
      this (S.spin i) (S.block i) (hgap i) (hnone i)
    intro ℓ B h0 h2
    rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B hΔ (h0 rfl)
    · have hcases : ℓ = 2 ∨ 4 ≤ ℓ := by
        obtain ⟨r, hr⟩ := hev
        omega
      rcases hcases with rfl | hl4
      · exact hspin2 (S.dim i) B (h2 rfl)
      · exact hspin (S.dim i) ℓ B hl4 hev hΔ
  have hterm_nn : ∀ i : S.ι,
      0 ≤ S.weight i * ∑ j : Fin 10, α j * (S.block i).crossingVec j :=
    fun i => mul_nonneg (S.hweight_nonneg i) (hblock_nn i)
  have hsum_zero :
      (∑ j : Fin 10, α j * identity3dCrossingVec7 a j) +
      ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) = 0 := by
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
      congr 1; ext i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap] at h2
    exact h2
  have htsum_nn : 0 ≤ ∑' i : S.ι, S.weight i * (∑ j : Fin 10, α j * (S.block i).crossingVec j) :=
    tsum_nonneg hterm_nn
  linarith

end Spin2Principle

/-! ## D. The first-spin-2 functional at zero scalar gap -/

section fmPhi

/-- The first-spin-2 functional at zero scalar gap (`α₀ = 1`, six-decimal rational entries). -/
def ising3dDualAlpha7Spin2 : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (318039 : ℝ) / 1000000
  | ⟨2, _⟩ => (4517 : ℝ) / 250000
  | ⟨3, _⟩ => (143 : ℝ) / 250000
  | ⟨4, _⟩ => (-99333 : ℝ) / 250000
  | ⟨5, _⟩ => (20763 : ℝ) / 1000000
  | ⟨6, _⟩ => (29 : ℝ) / 200000
  | ⟨7, _⟩ => (-5673 : ℝ) / 100000
  | ⟨8, _⟩ => (1201 : ℝ) / 1000000
  | ⟨9, _⟩ => (-8027 : ℝ) / 1000000

/-- Exact `C_2^0` coefficient of `fmPhiA` at `Δ_σ = 51815 / 100000`. -/
def fmPhiA_c0 (p : ℝ) : ℝ :=
  (72776047008609527986703798713 : ℝ) / 1562500000000000000000000000000000
    - (6573215031094477129201719871 : ℝ) / 562500000000000000000000000 * p ^ 2
    + (6297495022304901247 : ℝ) / 2250000000000000000 * p ^ 4 - (2877312217 : ℝ) / 37500000000
    * p ^ 6

/-- Exact `C_2^0` coefficient of `fmPhiB` at `Δ_σ = 51815 / 100000`. -/
def fmPhiB_c0 (p : ℝ) : ℝ :=
  (7721111265465274927073818259207 : ℝ) / 820312500000000000000000000000 * p
    - (14801689235930434220551 : ℝ) / 11250000000000000000000 * p ^ 3 - (194148524222663 : ℝ)
    / 1125000000000000 * p ^ 5 + (172649 : ℝ) / 26250000 * p ^ 7

/-- Exact `C_2^1` coefficient of `fmPhiA` at `Δ_σ = 51815 / 100000`. -/
def fmPhiA_c1 (p : ℝ) : ℝ :=
  (386341226417980271735170259 : ℝ) / 112500000000000000000000000 - (3320904068271205139 : ℝ)
    / 1125000000000000000 * p ^ 2 + (386444759 : ℝ) / 2500000000 * p ^ 4

/-- Exact `C_2^1` coefficient of `fmPhiB` at `Δ_σ = 51815 / 100000`. -/
def fmPhiB_c1 (p : ℝ) : ℝ :=
  (1518366970543821409907 : ℝ) / 2250000000000000000000 * p + (32102960104439 : ℝ) / 112500000000000
    * p ^ 3 - (12599 : ℝ) / 750000 * p ^ 5

/-- Exact `C_2^2` coefficient of `fmPhiA` at `Δ_σ = 51815 / 100000`. -/
def fmPhiA_c2 (p : ℝ) : ℝ :=
  (1112207332209684359 : ℝ) / 2250000000000000000 - (699224579 : ℝ) / 7500000000 * p ^ 2

/-- Exact `C_2^2` coefficient of `fmPhiB` at `Δ_σ = 51815 / 100000`. -/
def fmPhiB_c2 (p : ℝ) : ℝ :=
  (-19539158911379 : ℝ) / 225000000000000 * p + (10429 : ℝ) / 750000 * p ^ 3

/-- Exact `C_2^3` coefficient of `fmPhiA` at `Δ_σ = 51815 / 100000`. -/
def fmPhiA_c3 (_p : ℝ) : ℝ :=
  (323993801 : ℝ) / 22500000000

/-- Exact `C_2^3` coefficient of `fmPhiB` at `Δ_σ = 51815 / 100000`. -/
def fmPhiB_c3 (p : ℝ) : ℝ :=
  (-8027 : ℝ) / 2250000 * p

/-- Rational part `A(C_2, p)` of `ising3dDualAlpha7Spin2 · radialBasisVec3D7 = A + B √2`. -/
def fmPhiA (C2 p : ℝ) : ℝ :=
  fmPhiA_c0 p + fmPhiA_c1 p * C2 + fmPhiA_c2 p * C2 ^ 2 + fmPhiA_c3 p * C2 ^ 3

/-- `√2` part `B(C_2, p)` of `ising3dDualAlpha7Spin2 · radialBasisVec3D7 = A + B √2`. -/
def fmPhiB (C2 p : ℝ) : ℝ :=
  fmPhiB_c0 p + fmPhiB_c1 p * C2 + fmPhiB_c2 p * C2 ^ 2 + fmPhiB_c3 p * C2 ^ 3

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7Spin2 · radialBasisVec3D7` at
`Δ_σ = 51815 / 100000`. -/
theorem fmRadialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      fmPhiA C2 p + fmPhiB C2 p * Real.sqrt 2 := by
  rw [fsSum_fin10]
  rw [fsRadialBasisVec3D7_eq_0, fsRadialBasisVec3D7_eq_1, fsRadialBasisVec3D7_eq_2,
    fsRadialBasisVec3D7_eq_3, fsRadialBasisVec3D7_eq_4, fsRadialBasisVec3D7_eq_5,
    fsRadialBasisVec3D7_eq_6, fsRadialBasisVec3D7_eq_7, fsRadialBasisVec3D7_eq_8,
    fsRadialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7Spin2, ising3dDeltaSigma, fmPhiA, fmPhiB,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3,
    fsBasisA_0, fsBasisA_1, fsBasisA_2, fsBasisA_3, fsBasisA_4,
    fsBasisA_5, fsBasisA_6, fsBasisA_7, fsBasisA_8, fsBasisA_9,
    fsBasisB_0, fsBasisB_1, fsBasisB_2, fsBasisB_3, fsBasisB_4,
    fsBasisB_5, fsBasisB_6, fsBasisB_7, fsBasisB_8, fsBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fmPair_c0 (D b2_lo : ℝ) : ℝ :=
  (fmPhiA_c0 D + b2_lo * (17 * fmPhiA_c0 (D + 2) - 24 * fmPhiB_c0 (D + 2))) +
  (fmPhiB_c0 D + b2_lo * (17 * fmPhiB_c0 (D + 2) - 12 * fmPhiA_c0 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fmPair_c1 (D b2_lo : ℝ) : ℝ :=
  (fmPhiA_c1 D + b2_lo * (17 * fmPhiA_c1 (D + 2) - 24 * fmPhiB_c1 (D + 2))) +
  (fmPhiB_c1 D + b2_lo * (17 * fmPhiB_c1 (D + 2) - 12 * fmPhiA_c1 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fmPair_c2 (D b2_lo : ℝ) : ℝ :=
  (fmPhiA_c2 D + b2_lo * (17 * fmPhiA_c2 (D + 2) - 24 * fmPhiB_c2 (D + 2))) +
  (fmPhiB_c2 D + b2_lo * (17 * fmPhiB_c2 (D + 2) - 12 * fmPhiA_c2 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fmPair_c3 (D b2_lo : ℝ) : ℝ :=
  (fmPhiA_c3 D + b2_lo * (17 * fmPhiA_c3 (D + 2) - 24 * fmPhiB_c3 (D + 2))) +
  (fmPhiB_c3 D + b2_lo * (17 * fmPhiB_c3 (D + 2) - 12 * fmPhiA_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem fmRadialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2 j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          ising3dDualAlpha7Spin2 j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    fmPair_c0 D b2_lo + fmPair_c1 D b2_lo * C2 +
      fmPair_c2 D b2_lo * C2 ^ 2 + fmPair_c3 D b2_lo * C2 ^ 3 := by
  rw [fmRadialBasisVec3D7_dot_eq, fmRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold fmPhiA fmPhiB fmPair_c0 fmPair_c1 fmPair_c2 fmPair_c3
  linear_combination
    -12 * b2_lo * (fmPhiB_c0 (D + 2) + fmPhiB_c1 (D + 2) * C2 +
      fmPhiB_c2 (D + 2) * C2 ^ 2 + fmPhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def fmTail_c0 (p : ℝ) : ℝ := fmPhiA_c0 p + fmPhiB_c0 p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def fmTail_c1 (p : ℝ) : ℝ := fmPhiA_c1 p + fmPhiB_c1 p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def fmTail_c2 (p : ℝ) : ℝ := fmPhiA_c2 p + fmPhiB_c2 p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def fmTail_c3 (p : ℝ) : ℝ := fmPhiA_c3 p + fmPhiB_c3 p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem fmRadialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      fmTail_c0 p + fmTail_c1 p * C2 + fmTail_c2 p * C2 ^ 2 + fmTail_c3 p * C2 ^ 3 := by
  rw [fmRadialBasisVec3D7_dot_eq]
  unfold fmPhiA fmPhiB fmTail_c0 fmTail_c1 fmTail_c2 fmTail_c3
  ring

end fmPhi



section fmIdentity

/-- **Identity positivity:** the identity pairing is an explicit positive rational
at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha7Spin2_identity_eq :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2 j * identity3dCrossingVec7 ising3dDeltaSigma j) =
      (72776047008609527986703798713 : ℝ) / 1562500000000000000000000000000000 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, fmRadialBasisVec3D7_dot_eq]
  unfold fmPhiA fmPhiB fmPhiA_c0 fmPhiA_c1 fmPhiA_c2 fmPhiA_c3
    fmPhiB_c0 fmPhiB_c1 fmPhiB_c2 fmPhiB_c3
  norm_num

theorem ising3dDualAlpha7Spin2_identity_pos :
    0 < ∑ j : Fin 10, ising3dDualAlpha7Spin2 j * identity3dCrossingVec7 ising3dDeltaSigma j := by
  rw [ising3dDualAlpha7Spin2_identity_eq]
  norm_num

end fmIdentity


/-! ## E. The `34` test polynomials for `ising3dDualAlpha7Spin2` and their certificates -/

section fmCases

/-- Scalar paired test polynomial -/
private def fmScPairVal (s : ℝ) : ℝ :=
  let D := (1 : ℝ) / 2 + s
  let C2 := D * (D - 3)
  fmPair_c0 D 1 + fmPair_c1 D 1 * C2 + fmPair_c2 D 1 * C2 ^ 2 + fmPair_c3 D 1 * C2 ^ 3

private def fmScPairValExact (s : ℝ) : ℝ :=
  ((1998294162772005922247820580618865251 : ℝ) / 2343750000000000000000000000000000
    + (-2118403382513557755392276773189775251 : ℝ) / 3515625000000000000000000000000000 * Real.sqrt
    2) + ((381828785157017527257646397495047 : ℝ) / 136718750000000000000000000000
    + (-2430413013346678431497738730945161 : ℝ) / 1230468750000000000000000000000 * Real.sqrt 2) * s
    + ((11254731343221949994269880713 : ℝ) / 8789062500000000000000000
    + (-15937926041371020486934571159 : ℝ) / 17578125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-37096832265055575222119 : ℝ) / 175781250000000000000 + (11797602044643488603623 : ℝ)
    / 78125000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1228512834232908563 : ℝ) / 11718750000000000
    + (1298738302549572313 : ℝ) / 17578125000000000 * Real.sqrt 2) * s ^ 4
    + ((-2775125965467 : ℝ) / 488281250000 + (123545187434 : ℝ) / 30517578125 * Real.sqrt 2) * s ^ 5
    + ((-2123176 : ℝ) / 146484375 + (3959477 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-4576 : ℝ) / 1640625 + (1144 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fmScPairVal_eq (s : ℝ) : fmScPairVal s = fmScPairValExact s := by
  simp only [fmScPairVal, fmScPairValExact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, fmPhiA_c0,
    fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScPairValLow (s : ℝ) : ℝ :=
  (78322500783428573527124058832727149586567131 : ℝ) / 175781250000000000000000000000000000000000000
    - (33198962327942261495515607451674111632159 : ℝ) / 61523437500000000000000000000000000000000
    * s - (167602652624345297688559437483307769 : ℝ) / 97656250000000000000000000000000000 * s ^ 2
    + (177163027458747326431161746619859 : ℝ) / 70312500000000000000000000000000 * s ^ 3
    - (67510332381837002359437091 : ℝ) / 195312500000000000000000000 * s ^ 4
    + (63695339650949962929 : ℝ) / 1525878906250000000000 * s ^ 5 - (25666064223597317 : ℝ)
    / 14648437500000000000 * s ^ 6 + (3469761825673 : ℝ) / 20507812500000000 * s ^ 7

private theorem fmScPairVal_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScPairValLow s ≤ fmScPairValExact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScPairValExact s - fmScPairValLow s =
      (2118403382513557755392276773189775251 : ℝ) / 3515625000000000000000000000000000 * fsGapHi
      + (2430413013346678431497738730945161 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (15937926041371020486934571159 : ℝ) / 17578125000000000000000000 * fsGapHi * s ^ 2
      + (11797602044643488603623 : ℝ) / 78125000000000000000 * fsGapLo * s ^ 3
      + (1298738302549572313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (123545187434 : ℝ)
      / 30517578125 * fsGapLo * s ^ 5 + (3959477 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fmScPairValExact fmScPairValLow fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2118403382513557755392276773189775251 : ℝ) / 3515625000000000000000000000000000 * fsGapHi
      + (2430413013346678431497738730945161 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (15937926041371020486934571159 : ℝ) / 17578125000000000000000000 * fsGapHi * s ^ 2
      + (11797602044643488603623 : ℝ) / 78125000000000000000 * fsGapLo * s ^ 3
      + (1298738302549572313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (123545187434 : ℝ)
      / 30517578125 * fsGapLo * s ^ 5 + (3959477 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScPairVal_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ fmScPairValLow s := by
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fmScPairValLow s =
      (78322500783428573527124058832727149586567131 : ℝ)
      / 175781250000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 7
      + (1168604305036192495957974269428963071140066473 : ℝ)
      / 410156250000000000000000000000000000000000000 * s * ((1 : ℝ) / 2 - s) ^ 6
      + (2997840506573592310345779324412674939648609419 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 2 - s) ^ 5
      + (2391394137296246525558281695327175820927019419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 2 - s) ^ 4
      + (1758666193114672424889257514260330169755429419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 2 - s) ^ 3
      + (389022554015000205156444101175275432877946473 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 2 - s) ^ 2
      + (75525498713903836487996734946789168895805491 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 2 - s)
      + (50854517929317420710886375389621020934379917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScPairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fmScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScPairVal_iv1 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (5 : ℝ) / 8) :
    0 ≤ fmScPairValLow s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (5 : ℝ) / 8 - s := by linarith
  have key : (1 : ℝ) / 2097152 * fmScPairValLow s =
      (50854517929317420710886375389621020934379917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * ((5 : ℝ) / 8 - s) ^ 7
      + (275044659775243799122263131028908303160261919 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((5 : ℝ) / 8 - s) ^ 6
      + (204332088464012747247171365718654985095489419 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2
      * ((5 : ℝ) / 8 - s) ^ 5 + (48256980697020782811346403205535253243051473 : ℝ)
      / 82031250000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3 * ((5 : ℝ) / 8 - s) ^ 4
      + (97273403554489616259045164093887592881569419 : ℝ)
      / 246093750000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4
      * ((5 : ℝ) / 8 - s) ^ 3 + (20912425318583467047100766657057782936848973 : ℝ)
      / 136718750000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5
      * ((5 : ℝ) / 8 - s) ^ 2 + (42046444979739610831897222826298977711399419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6 * ((5 : ℝ) / 8 - s)
      + (1717682691669097326297814835431819200806639 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7 := by
    unfold fmScPairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * fmScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScPairVal_iv2 {s : ℝ} (hl : (5 : ℝ) / 8 ≤ s) (hh : s ≤ (3 : ℝ) / 4) :
    0 ≤ fmScPairValLow s := by
  have hy : 0 ≤ s - (5 : ℝ) / 8 := by linarith
  have hz : 0 ≤ (3 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 2097152 * fmScPairValLow s =
      (1717682691669097326297814835431819200806639 : ℝ)
      / 410156250000000000000000000000000000000000000 * ((3 : ℝ) / 4 - s) ^ 7
      + (30096228070362476872611000261837428722479419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) * ((3 : ℝ) / 4 - s) ^ 6
      + (38836842136996133222729854842250250832706919 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 2
      * ((3 : ℝ) / 4 - s) ^ 5 + (63163604623545811424034854170110393180434419 : ℝ)
      / 246093750000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 3
      * ((3 : ℝ) / 4 - s) ^ 4 + (34644493880768066922762583479063117611991473 : ℝ)
      / 82031250000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 4 * ((3 : ℝ) / 4 - s) ^ 3
      + (53996812383174238251983969230677029269046473 : ℝ)
      / 136718750000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 5
      * ((3 : ℝ) / 4 - s) ^ 2 + (238165885825850937483881413631944204539241919 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 6 * ((3 : ℝ) / 4 - s)
      + (47611305985978636827498188352884208273584917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (5 : ℝ) / 8) ^ 7 := by
    unfold fmScPairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * fmScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScPairVal_iv3 {s : ℝ} (hl : (3 : ℝ) / 4 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmScPairValLow s := by
  have hy : 0 ≤ s - (3 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 16384 * fmScPairValLow s =
      (47611305985978636827498188352884208273584917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (523505654053849498409699128146679964666799419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) * ((1 : ℝ) - s) ^ 6
      + (263161131934844576449872177805499672664501473 : ℝ)
      / 136718750000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 2 * ((1 : ℝ) - s) ^ 5
      + (379255626999465287111842645328577552319236473 : ℝ)
      / 82031250000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1574717016278520680987633137815701295621914419 : ℝ)
      / 246093750000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 4 * ((1 : ℝ) - s) ^ 3
      + (2106515463503027743532362984872959723048619419 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2739178742646274882118235143691797103300324419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 6 * ((1 : ℝ) - s)
      + (165646293530064462354176614351154141687596639 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 7 := by
    unfold fmScPairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * fmScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScPairVal_iv4 {s : ℝ} (hl : (1 : ℝ) ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmScPairValLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmScPairValLow s =
      (165646293530064462354176614351154141687596639 : ℝ)
      / 410156250000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (6436145850071669018715603932103996463996349419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (1 : ℝ)) * ((2 : ℝ) - s) ^ 6
      + (3700467271160430449243708181550465274251056473 : ℝ)
      / 136718750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2 * ((2 : ℝ) - s) ^ 5
      + (17849719921438083908801665113545941551709989419 : ℝ)
      / 246093750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 * ((2 : ℝ) - s) ^ 4
      + (3001974488432861941943741653184126683429645491 : ℝ)
      / 27343750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4 * ((2 : ℝ) - s) ^ 3
      + (38917780522159264053401973145194498120223629419 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5 * ((2 : ℝ) - s) ^ 2
      + (53851102707932191006301064483707521959780449419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 * ((2 : ℝ) - s)
      + (10303220170414705481095493418583674024219609917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmScPairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScPairVal_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmScPairValLow s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmScPairValLow s =
      (10303220170414705481095493418583674024219609917 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (913571924248537368068369472318909810487841 : ℝ) / 61523437500000000000000000000000000000000
      * (s - (2 : ℝ)) + (2384368785141300291763070077046551693 : ℝ)
      / 292968750000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (87086925625257151850715724539859 : ℝ) / 70312500000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (8218647582887289769048727 : ℝ) / 585937500000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (53298770781909566679 : ℝ) / 1525878906250000000000 * (s - (2 : ℝ)) ^ 5
      + (9031554033132683 : ℝ) / 14648437500000000000 * (s - (2 : ℝ)) ^ 6 + (3469761825673 : ℝ)
      / 20507812500000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmScPairValLow
    ring
  rw [key]
  positivity

private theorem fmScPairVal_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScPairValLow s := by
  rcases le_or_gt s ((1 : ℝ) / 2) with h0 | h0
  · exact fmScPairVal_iv0 hs h0
  rcases le_or_gt s ((5 : ℝ) / 8) with h1 | h1
  · exact fmScPairVal_iv1 h0.le h1
  rcases le_or_gt s ((3 : ℝ) / 4) with h2 | h2
  · exact fmScPairVal_iv2 h1.le h2
  rcases le_or_gt s ((1 : ℝ)) with h3 | h3
  · exact fmScPairVal_iv3 h2.le h3
  rcases le_or_gt s ((2 : ℝ)) with h4 | h4
  · exact fmScPairVal_iv4 h3.le h4
  exact fmScPairVal_tail h4.le

private theorem fmScPairVal_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScPairVal s := by
  rw [fmScPairVal_eq]
  exact le_trans (fmScPairVal_low_nonneg hs) (fmScPairVal_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fmScTailH0B0 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L

private def fmScTailH0B0Exact (s : ℝ) : ℝ :=
  ((174142744263720892713218005048896139 : ℝ) / 4687500000000000000000000000000000
    + (-932824305302278649821720159399 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2)
    + ((9073741036082195049048280129 : ℝ) / 112500000000000000000000000
    + (-105763898013236363186825263972379 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((23311041918612827842798280129 : ℝ) / 562500000000000000000000000
    + (-97768607167452002661653 : ℝ) / 4500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((119983978454901247 : ℝ) / 225000000000000000 + (-4946063882864528073517 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-10669936835295098753 : ℝ) / 2250000000000000000 + (172089975777337 : ℝ) / 90000000000000
    * Real.sqrt 2) * s ^ 4 + ((-2877312217 : ℝ) / 2500000000 + (819523725777337 : ℝ)
    / 1125000000000000 * Real.sqrt 2) * s ^ 5 + ((-2877312217 : ℝ) / 37500000000 + (172649 : ℝ)
    / 1500000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (172649 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH0B0_eq (s : ℝ) : fmScTailH0B0 s = fmScTailH0B0Exact s := by
  simp only [fmScTailH0B0, fmScTailH0B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH0B0Low (s : ℝ) : ℝ :=
  (7036910979350411917273143866097336003173 : ℝ) / 781250000000000000000000000000000000000
    + (815255769730066918708924696281883741441633 : ℝ) / 41015625000000000000000000000000000000000
    * s + (2411132255884476243529235504129293 : ℝ) / 225000000000000000000000000000000 * s ^ 2
    - (749258647394481775367899265823569 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    - (18342549571956918143799131 : ℝ) / 9000000000000000000000000 * s ^ 4
    - (4526964332389908127266377 : ℝ) / 37500000000000000000000000 * s ^ 5 + (12907006864961813 : ℝ)
    / 150000000000000000 * s ^ 6 + (1162678844426753 : ℝ) / 125000000000000000 * s ^ 7

private theorem fmScTailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH0B0Low s ≤ fmScTailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH0B0Exact s - fmScTailH0B0Low s =
      (932824305302278649821720159399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (105763898013236363186825263972379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (97768607167452002661653 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (4946063882864528073517 : ℝ) / 3750000000000000000000 * fsGapHi * s ^ 3
      + (172089975777337 : ℝ) / 90000000000000 * fsGapLo * s ^ 4 + (819523725777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (172649 : ℝ) / 1500000 * fsGapLo * s ^ 6 + (172649 : ℝ)
      / 26250000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH0B0Exact fmScTailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (932824305302278649821720159399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (105763898013236363186825263972379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (97768607167452002661653 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (4946063882864528073517 : ℝ) / 3750000000000000000000 * fsGapHi * s ^ 3
      + (172089975777337 : ℝ) / 90000000000000 * fsGapLo * s ^ 4 + (819523725777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (172649 : ℝ) / 1500000 * fsGapLo * s ^ 6 + (172649 : ℝ)
      / 26250000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmScTailH0B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmScTailH0B0Low s =
      (7036910979350411917273143866097336003173 : ℝ) / 781250000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (8433152648742820434031459526709076928098687 : ℝ)
      / 82031250000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (115796285168462376545244830137095163919786971 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (54889818986068513673791447135381599153895253 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (72043175595249258197883936400600366026194849 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (51604510091296280560316832424166914174096667 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (91848015552006423284493059510838573645794041 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (12598697390953579856462835590886431113299091 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH0B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fmScTailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmScTailH0B0Low s =
      (12598697390953579856462835590886431113299091 : ℝ)
      / 246093750000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (17272462965801875370122648789777647973348687 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (246478019352648094138046254400818931414929699 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (75410232845031014299628983730849667320293031 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (66165835069608045601054780085327498125192829 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (164515333502675421832662935938840721796527881 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (565252403063713565524104170237227766049899 : ℝ) / 3281250000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s) + (485922087617279378070939404906404149244321 : ℝ)
      / 27343750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B0_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (7 : ℝ) / 2) :
    0 ≤ fmScTailH0B0Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (7 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fmScTailH0B0Low s =
      (485922087617279378070939404906404149244321 : ℝ) / 27343750000000000000000000000000000000000
      * ((7 : ℝ) / 2 - s) ^ 7 + (4120445360823940420091644563293191812786187 : ℝ)
      / 41015625000000000000000000000000000000000 * (s - (3 : ℝ)) * ((7 : ℝ) / 2 - s) ^ 6
      + (56994515100913582618447558466094173873438563 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((7 : ℝ) / 2 - s) ^ 5
      + (85388687712023806101008602145782733498387 : ℝ) / 307617187500000000000000000000000000000
      * (s - (3 : ℝ)) ^ 3 * ((7 : ℝ) / 2 - s) ^ 4
      + (8988260209549302851604029620118009421566819 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((7 : ℝ) / 2 - s) ^ 3
      + (7963523819059851096242212971953588598525077 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((7 : ℝ) / 2 - s) ^ 2
      + (3025440730769071355224990063404534756154117 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((7 : ℝ) / 2 - s)
      + (13353699225074909138584181904602793148171 : ℝ) / 8789062500000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 7 := by
    unfold fmScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fmScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B0_iv3 {s : ℝ} (hl : (7 : ℝ) / 2 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH0B0Low s := by
  have hy : 0 ≤ s - (7 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * fmScTailH0B0Low s =
      (13353699225074909138584181904602793148171 : ℝ) / 8789062500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (441841873092058605420001848639952031585783 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) * ((4 : ℝ) - s) ^ 6
      + (5514829723133516111867270511339264803849471 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (7499146682378702799964938733259107555016213 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (1779448355963954424325607419690978334917639 : ℝ) / 6152343750000000000000000000000000000000
      * (s - (7 : ℝ) / 2) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (73601201054892884970266604431993806493810533 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1304745803002784326325114534875204311662197 : ℝ) / 8203125000000000000000000000000000000000
      * (s - (7 : ℝ) / 2) ^ 6 * ((4 : ℝ) - s) + (2805915134654649620197234822596188711866229 : ℝ)
      / 82031250000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 7 := by
    unfold fmScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fmScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fmScTailH0B0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fmScTailH0B0Low s =
      (2805915134654649620197234822596188711866229 : ℝ) / 82031250000000000000000000000000000000000
      + (6593947912554704078129498409421277866441633 : ℝ)
      / 41015625000000000000000000000000000000000 * (s - (4 : ℝ))
      + (283787154242461847847712584740880809 : ℝ) / 1125000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (78876321342016203935393664934176431 : ℝ)
      / 562500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (1666528822585841769426611297 : ℝ)
      / 45000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (190113104375597672272733623 : ℝ)
      / 37500000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (259865080188503569 : ℝ)
      / 750000000000000000 * (s - (4 : ℝ)) ^ 6 + (1162678844426753 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH0B0Low
    ring
  rw [key]
  positivity

private theorem fmScTailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmScTailH0B0_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact fmScTailH0B0_iv1 h0.le h1
  rcases le_or_gt s ((7 : ℝ) / 2) with h2 | h2
  · exact fmScTailH0B0_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact fmScTailH0B0_iv3 h2.le h3
  exact fmScTailH0B0_tail h3.le

private theorem fmScTailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B0 s := by
  rw [fmScTailH0B0_eq]
  exact le_trans (fmScTailH0B0_low_nonneg hs) (fmScTailH0B0_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fmScTailH0B1 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmScTailH0B1Exact (s : ℝ) : ℝ :=
  ((502832724675747013120595062209188417 : ℝ) / 4687500000000000000000000000000000
    + (-2696071955370097631498832353197 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2)
    + ((27052429181228783862394840387 : ℝ) / 112500000000000000000000000
    + (-314944363307283815351932901292137 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((136999493479316604882715532069 : ℝ) / 1125000000000000000000000000
    + (-190414401850108852973461 : ℝ) / 3000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((392528445758202343 : ℝ) / 450000000000000000 + (-8541451591946122030419 : ℝ)
    / 2500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-14081791266828250699 : ℝ) / 1125000000000000000 + (3221494497537 : ℝ) / 625000000000
    * Real.sqrt 2) * s ^ 4 + ((-837464107 : ℝ) / 312500000 + (991930363927103 : ℝ) / 562500000000000
    * Real.sqrt 2) * s ^ 5 + ((-3822400639 : ℝ) / 25000000000 + (720919 : ℝ) / 3000000 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (594929 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH0B1_eq (s : ℝ) : fmScTailH0B1 s = fmScTailH0B1Exact s := by
  simp only [fmScTailH0B1, fmScTailH0B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH0B1Low (s : ℝ) : ℝ :=
  (60775286116035599421779321053337820903557 : ℝ) / 2343750000000000000000000000000000000000
    + (2439554972584747397988532861842383802449899 : ℝ) / 41015625000000000000000000000000000000000
    * s + (14406802956391746389930122366400423 : ℝ) / 450000000000000000000000000000000 * s ^ 2
    - (4454425393288595451649273721316749 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (2940602544848686784705579 : ℝ) / 562500000000000000000000 * s ^ 4
    - (3487800633589370779202863 : ℝ) / 18750000000000000000000000 * s ^ 5 + (18694845016340601 : ℝ)
    / 100000000000000000 * s ^ 6 + (4006460287843913 : ℝ) / 250000000000000000 * s ^ 7

private theorem fmScTailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH0B1Low s ≤ fmScTailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH0B1Exact s - fmScTailH0B1Low s =
      (2696071955370097631498832353197 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (314944363307283815351932901292137 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (190414401850108852973461 : ℝ) / 3000000000000000000000 * fsGapHi * s ^ 2
      + (8541451591946122030419 : ℝ) / 2500000000000000000000 * fsGapHi * s ^ 3
      + (3221494497537 : ℝ) / 625000000000 * fsGapLo * s ^ 4 + (991930363927103 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (720919 : ℝ) / 3000000 * fsGapLo * s ^ 6 + (594929 : ℝ)
      / 52500000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH0B1Exact fmScTailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2696071955370097631498832353197 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (314944363307283815351932901292137 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (190414401850108852973461 : ℝ) / 3000000000000000000000 * fsGapHi * s ^ 2
      + (8541451591946122030419 : ℝ) / 2500000000000000000000 * fsGapHi * s ^ 3
      + (3221494497537 : ℝ) / 625000000000 * fsGapLo * s ^ 4 + (991930363927103 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (720919 : ℝ) / 3000000 * fsGapLo * s ^ 6 + (594929 : ℝ)
      / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmScTailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmScTailH0B1Low s =
      (60775286116035599421779321053337820903557 : ℝ) / 2343750000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (24648164988767711450290065105437301331171061 : ℝ)
      / 82031250000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (341172345379067254608169911651762454181235913 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (18049960765310334302498875652729908712756751 : ℝ)
      / 5468750000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (71481732600058578667834956628598707635569849 : ℝ)
      / 16406250000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (155657843856944454038856201857084473631665001 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (31663695002215409659183377826682479522556347 : ℝ)
      / 27343750000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (13591953249448748126010293752301897128924091 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fmScTailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmScTailH0B1Low s =
      (13591953249448748126010293752301897128924091 : ℝ) / 82031250000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (6347997774392582722288867843943080037991229 : ℝ)
      / 5468750000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (838852030340816523213602589729509089401039097 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (88865919456378613118567245985075172070293031 : ℝ)
      / 16406250000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (27368848302566857040241361350783161463605943 : ℝ)
      / 5468750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (657614219124517587729211965150617698748958643 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (830037932465406755855310199861178878549899 : ℝ) / 1093750000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s) + (7241877183623564603693064612079470936948889 : ℝ)
      / 82031250000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B1_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (7 : ℝ) / 2) :
    0 ≤ fmScTailH0B1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (7 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fmScTailH0B1Low s =
      (7241877183623564603693064612079470936948889 : ℝ) / 82031250000000000000000000000000000000000
      * ((7 : ℝ) / 2 - s) ^ 7 + (7485547993432445832367174322006706148723687 : ℝ)
      / 13671875000000000000000000000000000000000 * (s - (3 : ℝ)) * ((7 : ℝ) / 2 - s) ^ 6
      + (350526238938545339202293322690475815467971939 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((7 : ℝ) / 2 - s) ^ 5
      + (102888925265321111757607007055625387647631 : ℝ) / 51269531250000000000000000000000000000
      * (s - (3 : ℝ)) ^ 3 * ((7 : ℝ) / 2 - s) ^ 4
      + (27006862840990230869444065277131166054379319 : ℝ)
      / 16406250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((7 : ℝ) / 2 - s) ^ 3
      + (96279107828361890045084349778034063998700231 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((7 : ℝ) / 2 - s) ^ 2
      + (16335183080246184742716473654243341142872867 : ℝ)
      / 82031250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((7 : ℝ) / 2 - s)
      + (61850861242381526172801747552482656429421 : ℝ) / 2929687500000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 7 := by
    unfold fmScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fmScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B1_iv3 {s : ℝ} (hl : (7 : ℝ) / 2 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH0B1Low s := by
  have hy : 0 ≤ s - (7 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * fmScTailH0B1Low s =
      (61850861242381526172801747552482656429421 : ℝ) / 2929687500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (527356968451158234468120759088657345164011 : ℝ)
      / 5468750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) * ((4 : ℝ) - s) ^ 6
      + (20455650847052589013832389366812735309985913 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (6975703185776915951071572214860892532236139 : ℝ)
      / 49218750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (598714023678078759366515842149186598502917 : ℝ) / 6152343750000000000000000000000000000000
      * (s - (7 : ℝ) / 2) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (24887036116821348276872960017101176258775349 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1890624832418947642213062395159313945584773 : ℝ)
      / 24609375000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 6 * ((4 : ℝ) - s)
      + (5464998495170943864299029282386897703671061 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 7 := by
    unfold fmScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fmScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fmScTailH0B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fmScTailH0B1Low s =
      (5464998495170943864299029282386897703671061 : ℝ) / 246093750000000000000000000000000000000000
      + (6449580380669043542654193675038381489949899 : ℝ)
      / 41015625000000000000000000000000000000000 * (s - (4 : ℝ))
      + (958702247141460512708345828120400139 : ℝ) / 2250000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (99569884710088898172474904492894417 : ℝ)
      / 375000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (50496647122238529522215879 : ℝ)
      / 703125000000000000000000 * (s - (4 : ℝ)) ^ 4 + (181601801193609941320797137 : ℝ)
      / 18750000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (317836001200962133 : ℝ)
      / 500000000000000000 * (s - (4 : ℝ)) ^ 6 + (4006460287843913 : ℝ) / 250000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH0B1Low
    ring
  rw [key]
  positivity

private theorem fmScTailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmScTailH0B1_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact fmScTailH0B1_iv1 h0.le h1
  rcases le_or_gt s ((7 : ℝ) / 2) with h2 | h2
  · exact fmScTailH0B1_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact fmScTailH0B1_iv3 h2.le h3
  exact fmScTailH0B1_tail h3.le

private theorem fmScTailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B1 s := by
  rw [fmScTailH0B1_eq]
  exact le_trans (fmScTailH0B1_low_nonneg hs) (fmScTailH0B1_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fmScTailH0B2 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmScTailH0B2Exact (s : ℝ) : ℝ :=
  ((1449059251916790426115545827815065251 : ℝ) / 14062500000000000000000000000000000
    + (-7778890546574835362472512684591 : ℝ) / 140625000000000000000000000000 * Real.sqrt 2)
    + ((26870524793354732577644840387 : ℝ) / 112500000000000000000000000
    + (-34719470835677843677390556740793 : ℝ) / 273437500000000000000000000000 * Real.sqrt 2) * s
    + ((11166844240247596983199281947 : ℝ) / 93750000000000000000000000
    + (-4338815965168047280241 : ℝ) / 70312500000000000000 * Real.sqrt 2) * s ^ 2
    + ((-9932666515750699 : ℝ) / 112500000000000000 + (-15602912927259410306059 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-98106487562201141789 : ℝ) / 9000000000000000000 + (1670287592923201 : ℝ) / 360000000000000
    * Real.sqrt 2) * s ^ 4 + ((-60705991627 : ℝ) / 30000000000 + (6290599068948709 : ℝ)
    / 4500000000000000 * Real.sqrt 2) * s ^ 5 + ((-14837183959 : ℝ) / 150000000000 + (968323 : ℝ)
    / 6000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (672943 : ℝ) / 105000000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH0B2_eq (s : ℝ) : fmScTailH0B2 s = fmScTailH0B2Exact s := by
  simp only [fmScTailH0B2, fmScTailH0B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH0B2Low (s : ℝ) : ℝ :=
  (19386555599623339088506708609141539259519 : ℝ) / 781250000000000000000000000000000000000
    + (7294300552219123247731377753345474141724697 : ℝ) / 123046875000000000000000000000000000000000
    * s + (111956039878708779893078333265821 : ℝ) / 3515625000000000000000000000000 * s ^ 2
    - (125347135556400107829498802713669 : ℝ) / 31250000000000000000000000000000 * s ^ 3
    - (156211613551771318352645363 : ℝ) / 36000000000000000000000000 * s ^ 4
    - (6988274177021366476583989 : ℝ) / 150000000000000000000000000 * s ^ 5
    + (77592816099480551 : ℝ) / 600000000000000000 * s ^ 6 + (4531833891914071 : ℝ)
    / 500000000000000000 * s ^ 7

private theorem fmScTailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH0B2Low s ≤ fmScTailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH0B2Exact s - fmScTailH0B2Low s =
      (7778890546574835362472512684591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (34719470835677843677390556740793 : ℝ) / 273437500000000000000000000000 * fsGapHi * s
      + (4338815965168047280241 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (15602912927259410306059 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (1670287592923201 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (6290599068948709 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (968323 : ℝ) / 6000000 * fsGapLo * s ^ 6 + (672943 : ℝ)
      / 105000000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH0B2Exact fmScTailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (7778890546574835362472512684591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (34719470835677843677390556740793 : ℝ) / 273437500000000000000000000000 * fsGapHi * s
      + (4338815965168047280241 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (15602912927259410306059 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (1670287592923201 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (6290599068948709 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (968323 : ℝ) / 6000000 * fsGapLo * s ^ 6 + (672943 : ℝ)
      / 105000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH0B2Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH0B2Low s =
      (19386555599623339088506708609141539259519 : ℝ) / 781250000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (101101759514922448672008314509920887201036971 : ℝ)
      / 246093750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (603759256462180137441825742867773561004503641 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (330566341750497123246744612507630158268632123 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (421732472297028588677777052801499965802429699 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (41862590740503690779690436150079532928347273 : ℝ)
      / 9843750000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (53892138308290041565522145871580748870024851 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (8466992993889208355120485158673722000546061 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH0B2Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fmScTailH0B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fmScTailH0B2Low s =
      (8466992993889208355120485158673722000546061 : ℝ) / 246093750000000000000000000000000000000000
      + (74677953457422457226684031099101460191633 : ℝ) / 13671875000000000000000000000000000000000
      * (s - (4 : ℝ)) + (16089621277402239206368896729547357 : ℝ) / 70312500000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (46645074307849822732478643700576979 : ℝ)
      / 281250000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (8292376961594737139198757449 : ℝ)
      / 180000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (915377478724800296323416011 : ℝ)
      / 150000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (1149312174338966683 : ℝ)
      / 3000000000000000000 * (s - (4 : ℝ)) ^ 6 + (4531833891914071 : ℝ) / 500000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH0B2Low
    ring
  rw [key]
  positivity

private theorem fmScTailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B2Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH0B2_iv0 hs h0
  exact fmScTailH0B2_tail h0.le

private theorem fmScTailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B2 s := by
  rw [fmScTailH0B2_eq]
  exact le_trans (fmScTailH0B2_low_nonneg hs) (fmScTailH0B2_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fmScTailH0B3 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmScTailH0B3Exact (s : ℝ) : ℝ :=
  ((51446069188490576654823850703798713 : ℝ) / 1562500000000000000000000000000000
    + (-829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2)
    + ((8891836648208143764298280129 : ℝ) / 112500000000000000000000000
    + (-103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((43630796124648964601272411553 : ℝ) / 1125000000000000000000000000
    + (-179692553576087498273771 : ℝ) / 9000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-12819410327426843 : ℝ) / 30000000000000000 + (-15245071928709711391567 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-28083305698605531209 : ℝ) / 9000000000000000000 + (501862615451237 : ℝ) / 360000000000000
    * Real.sqrt 2) * s ^ 4 + ((-14837183959 : ℝ) / 30000000000 + (1627230810641233 : ℝ)
    / 4500000000000000 * Real.sqrt 2) * s ^ 5 + ((-18852204953 : ℝ) / 900000000000 + (1262351 : ℝ)
    / 36000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (761141 : ℝ) / 630000000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH0B3_eq (s : ℝ) : fmScTailH0B3 s = fmScTailH0B3Exact s := by
  simp only [fmScTailH0B3, fmScTailH0B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH0B3Low (s : ℝ) : ℝ :=
  (18495637012739421740091486372378804884519 : ℝ) / 2343750000000000000000000000000000000000
    + (807108447609683334475903168887991319566633 : ℝ) / 41015625000000000000000000000000000000000
    * s + (4746136133559700374692375299883251 : ℝ) / 450000000000000000000000000000000 * s ^ 2
    - (1558717261330501529698481708022473 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (41359131072660196556684831 : ℝ) / 36000000000000000000000000 * s ^ 4
    + (2522476255505367497973407 : ℝ) / 150000000000000000000000000 * s ^ 5
    + (103114570655133187 : ℝ) / 3600000000000000000 * s ^ 6 + (5125790119408877 : ℝ)
    / 3000000000000000000 * s ^ 7

private theorem fmScTailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH0B3Low s ≤ fmScTailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH0B3Exact s - fmScTailH0B3Low s =
      (829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (179692553576087498273771 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (15245071928709711391567 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (501862615451237 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (1627230810641233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (1262351 : ℝ) / 36000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH0B3Exact fmScTailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (179692553576087498273771 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (15245071928709711391567 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (501862615451237 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (1627230810641233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (1262351 : ℝ) / 36000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH0B3Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH0B3Low s =
      (18495637012739421740091486372378804884519 : ℝ) / 2343750000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (3662766216332875000709879837445579251080073 : ℝ)
      / 27343750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (198535187237532203379990067644944461037959547 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (36290128089727549685544935245049772816306347 : ℝ)
      / 16406250000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (142200757309855145718307828465050783168518233 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (16111956178602842604525488181066754812574091 : ℝ)
      / 9843750000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (70385360739355976103769027294202914857716617 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (959968508334099182589743510452821159163743 : ℝ) / 27343750000000000000000000000000000000000
      * s ^ 7 := by
    unfold fmScTailH0B3Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B3_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ fmScTailH0B3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH0B3Low s =
      (959968508334099182589743510452821159163743 : ℝ) / 27343750000000000000000000000000000000000
      * ((8 : ℝ) - s) ^ 7 + (50570671310740520902538655022852551196915001 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (283910767893378333905754970898566688349542579 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (20173123396560083952531265488404922892407559 : ℝ)
      / 3281250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (302990758084096914981707466450014822868570859 : ℝ)
      / 16406250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (7140800781820212582571293251346913542125935307 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (5599442154423428391284433393450391055294910961 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (1739387364200793473333431234693120166852072879 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH0B3Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH0B3_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ fmScTailH0B3Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : fmScTailH0B3Low s =
      (1739387364200793473333431234693120166852072879 : ℝ)
      / 246093750000000000000000000000000000000000
      + (822033674372765740256198156175181264083699899 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (8 : ℝ))
      + (5755018573426460099923856468114337551 : ℝ) / 2250000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (574719140608282491823889040891977527 : ℝ)
      / 1125000000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (10375032132735774183519299381 : ℝ)
      / 180000000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (553204713590048275897973407 : ℝ)
      / 150000000000000000000000000 * (s - (8 : ℝ)) ^ 5 + (2237838333397048607 : ℝ)
      / 18000000000000000000 * (s - (8 : ℝ)) ^ 6 + (5125790119408877 : ℝ) / 3000000000000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold fmScTailH0B3Low
    ring
  rw [key]
  positivity

private theorem fmScTailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B3Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH0B3_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact fmScTailH0B3_iv1 h0.le h1
  exact fmScTailH0B3_tail h1.le

private theorem fmScTailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH0B3 s := by
  rw [fmScTailH0B3_eq]
  exact le_trans (fmScTailH0B3_low_nonneg hs) (fmScTailH0B3_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fmScTailH1B0 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M

private def fmScTailH1B0Exact (s : ℝ) : ℝ :=
  ((51446069188490576654823850703798713 : ℝ) / 1562500000000000000000000000000000
    + (-829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2)
    + ((8891836648208143764298280129 : ℝ) / 112500000000000000000000000
    + (-103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((43630796124648964601272411553 : ℝ) / 1125000000000000000000000000
    + (-179692553576087498273771 : ℝ) / 9000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-12819410327426843 : ℝ) / 30000000000000000 + (-15245071928709711391567 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-28083305698605531209 : ℝ) / 9000000000000000000 + (501862615451237 : ℝ) / 360000000000000
    * Real.sqrt 2) * s ^ 4 + ((-14837183959 : ℝ) / 30000000000 + (1627230810641233 : ℝ)
    / 4500000000000000 * Real.sqrt 2) * s ^ 5 + ((-18852204953 : ℝ) / 900000000000 + (1262351 : ℝ)
    / 36000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (761141 : ℝ) / 630000000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH1B0_eq (s : ℝ) : fmScTailH1B0 s = fmScTailH1B0Exact s := by
  simp only [fmScTailH1B0, fmScTailH1B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH1B0Low (s : ℝ) : ℝ :=
  (18495637012739421740091486372378804884519 : ℝ) / 2343750000000000000000000000000000000000
    + (807108447609683334475903168887991319566633 : ℝ) / 41015625000000000000000000000000000000000
    * s + (4746136133559700374692375299883251 : ℝ) / 450000000000000000000000000000000 * s ^ 2
    - (1558717261330501529698481708022473 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (41359131072660196556684831 : ℝ) / 36000000000000000000000000 * s ^ 4
    + (2522476255505367497973407 : ℝ) / 150000000000000000000000000 * s ^ 5
    + (103114570655133187 : ℝ) / 3600000000000000000 * s ^ 6 + (5125790119408877 : ℝ)
    / 3000000000000000000 * s ^ 7

private theorem fmScTailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH1B0Low s ≤ fmScTailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH1B0Exact s - fmScTailH1B0Low s =
      (829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (179692553576087498273771 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (15245071928709711391567 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (501862615451237 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (1627230810641233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (1262351 : ℝ) / 36000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH1B0Exact fmScTailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (829768124571709472480392034399 : ℝ) / 46875000000000000000000000000 * fsGapHi
      + (103295869668459390931407373347379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (179692553576087498273771 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (15245071928709711391567 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (501862615451237 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (1627230810641233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (1262351 : ℝ) / 36000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH1B0Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B0Low s =
      (18495637012739421740091486372378804884519 : ℝ) / 2343750000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (3662766216332875000709879837445579251080073 : ℝ)
      / 27343750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (198535187237532203379990067644944461037959547 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (36290128089727549685544935245049772816306347 : ℝ)
      / 16406250000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (142200757309855145718307828465050783168518233 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (16111956178602842604525488181066754812574091 : ℝ)
      / 9843750000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (70385360739355976103769027294202914857716617 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (959968508334099182589743510452821159163743 : ℝ) / 27343750000000000000000000000000000000000
      * s ^ 7 := by
    unfold fmScTailH1B0Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B0_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ fmScTailH1B0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B0Low s =
      (959968508334099182589743510452821159163743 : ℝ) / 27343750000000000000000000000000000000000
      * ((8 : ℝ) - s) ^ 7 + (50570671310740520902538655022852551196915001 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (283910767893378333905754970898566688349542579 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (20173123396560083952531265488404922892407559 : ℝ)
      / 3281250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (302990758084096914981707466450014822868570859 : ℝ)
      / 16406250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (7140800781820212582571293251346913542125935307 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (5599442154423428391284433393450391055294910961 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (1739387364200793473333431234693120166852072879 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH1B0Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B0_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ fmScTailH1B0Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : fmScTailH1B0Low s =
      (1739387364200793473333431234693120166852072879 : ℝ)
      / 246093750000000000000000000000000000000000
      + (822033674372765740256198156175181264083699899 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (8 : ℝ))
      + (5755018573426460099923856468114337551 : ℝ) / 2250000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (574719140608282491823889040891977527 : ℝ)
      / 1125000000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (10375032132735774183519299381 : ℝ)
      / 180000000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (553204713590048275897973407 : ℝ)
      / 150000000000000000000000000 * (s - (8 : ℝ)) ^ 5 + (2237838333397048607 : ℝ)
      / 18000000000000000000 * (s - (8 : ℝ)) ^ 6 + (5125790119408877 : ℝ) / 3000000000000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold fmScTailH1B0Low
    ring
  rw [key]
  positivity

private theorem fmScTailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B0Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH1B0_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact fmScTailH1B0_iv1 h0.le h1
  exact fmScTailH1B0_tail h1.le

private theorem fmScTailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B0 s := by
  rw [fmScTailH1B0_eq]
  exact le_trans (fmScTailH1B0_low_nonneg hs) (fmScTailH1B0_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fmScTailH1B1 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmScTailH1B1Exact (s : ℝ) : ℝ :=
  ((1329028484261700713244942110190065251 : ℝ) / 14062500000000000000000000000000000
    + (-7156935695715935142174543934591 : ℝ) / 140625000000000000000000000000 * Real.sqrt 2)
    + ((26480495095894130008144840387 : ℝ) / 112500000000000000000000000
    + (-102433326829885250830643076472379 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((21297107644153770634873847659 : ℝ) / 187500000000000000000000000
    + (-261393438957507468885889 : ℝ) / 4500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-557008131702706537 : ℝ) / 225000000000000000 + (-14529389931610313562583 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-14078669325886409093 : ℝ) / 1800000000000000000 + (1340888099784221 : ℝ) / 360000000000000
    * Real.sqrt 2) * s ^ 4 + ((-28317112127 : ℝ) / 30000000000 + (3472785794898689 : ℝ)
    / 4500000000000000 * Real.sqrt 2) * s ^ 5 + ((-2007510497 : ℝ) / 75000000000 + (73507 : ℝ)
    / 1500000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (44099 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH1B1_eq (s : ℝ) : fmScTailH1B1 s = fmScTailH1B1Exact s := by
  simp only [fmScTailH1B1, fmScTailH1B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH1B1Low (s : ℝ) : ℝ :=
  (17604718425855504391676264135616070509519 : ℝ) / 781250000000000000000000000000000000000
    + (7233651504755176772834879286638369610474697 : ℝ) / 123046875000000000000000000000000000000000
    * s + (7073221848441739210920112570637209 : ℝ) / 225000000000000000000000000000000 * s ^ 2
    - (806634447992100882721488891740459 : ℝ) / 187500000000000000000000000000000 * s ^ 3
    - (91943172884189860987463623 : ℝ) / 36000000000000000000000000 * s ^ 4
    + (22123131710053571464424431 : ℝ) / 150000000000000000000000000 * s ^ 5
    + (6380438638913159 : ℝ) / 150000000000000000 * s ^ 6 + (296978113747403 : ℝ)
    / 250000000000000000 * s ^ 7

private theorem fmScTailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH1B1Low s ≤ fmScTailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH1B1Exact s - fmScTailH1B1Low s =
      (7156935695715935142174543934591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (102433326829885250830643076472379 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (261393438957507468885889 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (14529389931610313562583 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (1340888099784221 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (3472785794898689 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (73507 : ℝ) / 1500000 * fsGapLo * s ^ 6 + (44099 : ℝ)
      / 52500000 * fsGapLo * s ^ 7 := by
    unfold fmScTailH1B1Exact fmScTailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (7156935695715935142174543934591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (102433326829885250830643076472379 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (261393438957507468885889 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (14529389931610313562583 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (1340888099784221 : ℝ) / 360000000000000 * fsGapLo * s ^ 4 + (3472785794898689 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (73507 : ℝ) / 1500000 * fsGapLo * s ^ 6 + (44099 : ℝ)
      / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH1B1Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B1Low s =
      (17604718425855504391676264135616070509519 : ℝ) / 781250000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (96687616167052801366325196712140392357286971 : ℝ)
      / 246093750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (587451866963013082838114663001893205223253641 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (322655963864598771093064221903265752424882123 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (431472071562102285632069917988804733208679699 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (54809146331113364847462492936320995947097273 : ℝ)
      / 9843750000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (368420026127845815057092017893636740276274851 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (43371306456152147504725664405778620594296061 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH1B1Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B1_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ fmScTailH1B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B1Low s =
      (43371306456152147504725664405778620594296061 : ℝ)
      / 246093750000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 7
      + (238778264258284250009067283787263948043870003 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (592378087060464730898413918769788145283002737 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (63347618600787287264117544165441386822293031 : ℝ)
      / 9843750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (300284714862809298077111102035952297965087577 : ℝ)
      / 16406250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (7658582791600652978503969894291918649737180921 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (2127566489430352106848983023848105063654285961 : ℝ)
      / 82031250000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (2046457726889711375574779403043949157978093637 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH1B1Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B1_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ fmScTailH1B1Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : fmScTailH1B1Low s =
      (2046457726889711375574779403043949157978093637 : ℝ)
      / 246093750000000000000000000000000000000000
      + (992813077492115413559563343720416114360474697 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (8 : ℝ))
      + (3525142356153786840655040836842559949 : ℝ) / 1125000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (345506130422684955652722356224778623 : ℝ)
      / 562500000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (11784190184504073760555054573 : ℝ)
      / 180000000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (567867337303790982664424431 : ℝ)
      / 150000000000000000000000000 * (s - (8 : ℝ)) ^ 5 + (81794516304129499 : ℝ)
      / 750000000000000000 * (s - (8 : ℝ)) ^ 6 + (296978113747403 : ℝ) / 250000000000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold fmScTailH1B1Low
    ring
  rw [key]
  positivity

private theorem fmScTailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B1Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH1B1_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact fmScTailH1B1_iv1 h0.le h1
  exact fmScTailH1B1_tail h1.le

private theorem fmScTailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B1 s := by
  rw [fmScTailH1B1_eq]
  exact le_trans (fmScTailH1B1_low_nonneg hs) (fmScTailH1B1_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fmScTailH1B2 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmScTailH1B2Exact (s : ℝ) : ℝ :=
  ((1268436638717061613620577751377565251 : ℝ) / 14062500000000000000000000000000000
    + (-6844306164392492453900559559591 : ℝ) / 140625000000000000000000000000 * Real.sqrt 2)
    + ((26272369786307578723394840387 : ℝ) / 112500000000000000000000000
    + (-304593849244394134142761338792137 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((124560523443219524904418937249 : ℝ) / 1125000000000000000000000000
    + (-506080074297336330722243 : ℝ) / 9000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1756042748926618213 : ℝ) / 450000000000000000 + (-10167320635881070075631 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-1192251005605996103 : ℝ) / 187500000000000000 + (149597730537919 : ℝ) / 45000000000000
    * Real.sqrt 2) * s ^ 4 + ((-1952349409 : ℝ) / 3750000000 + (47912840902433 : ℝ) / 93750000000000
    * Real.sqrt 2) * s ^ 5 + ((-26876623 : ℝ) / 3125000000 + (1457 : ℝ) / 93750 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (1273 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fmScTailH1B2_eq (s : ℝ) : fmScTailH1B2 s = fmScTailH1B2Exact s := by
  simp only [fmScTailH1B2, fmScTailH1B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH1B2Low (s : ℝ) : ℝ :=
  (50084263073428591240796654212185008403557 : ℝ) / 2343750000000000000000000000000000000000
    + (7197366822826349244172601652112942344849697 : ℝ) / 123046875000000000000000000000000000000000
    * s + (14038944141209255580982519332899083 : ℝ) / 450000000000000000000000000000000 * s ^ 2
    - (5109045009132998280583226626818089 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (828634465766014437372133 : ℝ) / 500000000000000000000000 * s ^ 4
    + (1895025419089681853024621 : ℝ) / 9375000000000000000000000 * s ^ 5 + (41807015679103 : ℝ)
    / 3125000000000000 * s ^ 6 + (8572827928081 : ℝ) / 31250000000000000 * s ^ 7

private theorem fmScTailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH1B2Low s ≤ fmScTailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH1B2Exact s - fmScTailH1B2Low s =
      (6844306164392492453900559559591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (304593849244394134142761338792137 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (506080074297336330722243 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (10167320635881070075631 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (149597730537919 : ℝ) / 45000000000000 * fsGapLo * s ^ 4 + (47912840902433 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (1457 : ℝ) / 93750 * fsGapLo * s ^ 6
      + (1273 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    unfold fmScTailH1B2Exact fmScTailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (6844306164392492453900559559591 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (304593849244394134142761338792137 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (506080074297336330722243 : ℝ) / 9000000000000000000000 * fsGapHi * s ^ 2
      + (10167320635881070075631 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (149597730537919 : ℝ) / 45000000000000 * fsGapLo * s ^ 4 + (47912840902433 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (1457 : ℝ) / 93750 * fsGapLo * s ^ 6
      + (1273 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH1B2Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B2Low s =
      (50084263073428591240796654212185008403557 : ℝ) / 2343750000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (94390867941580808515366354062859519935411971 : ℝ)
      / 246093750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (578750168808155793739838546002156152332628641 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (106028057438936995856697330034814308167669041 : ℝ)
      / 16406250000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (434706301520982018478392992218941491911804699 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (60443284224411486065451350569894852456472273 : ℝ)
      / 9843750000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (170840278656417036336510766939966370326466617 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (25091208473232274054503129258865564963723687 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH1B2Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fmScTailH1B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fmScTailH1B2Low s =
      (25091208473232274054503129258865564963723687 : ℝ) / 82031250000000000000000000000000000000000
      + (199924194008703418542130744670524350816633 : ℝ) / 13671875000000000000000000000000000000000
      * (s - (4 : ℝ)) + (9544699204807864578735487220861279 : ℝ)
      / 2250000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2
      + (23474526471224843312092708573181911 : ℝ) / 1125000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 3 + (46580483044244366687811941 : ℝ) / 7500000000000000000000000
      * (s - (4 : ℝ)) ^ 4 + (5769271603135662653024621 : ℝ) / 9375000000000000000000000
      * (s - (4 : ℝ)) ^ 5 + (329054669388649 : ℝ) / 15625000000000000 * (s - (4 : ℝ)) ^ 6
      + (8572827928081 : ℝ) / 31250000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH1B2Low
    ring
  rw [key]
  positivity

private theorem fmScTailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B2Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH1B2_iv0 hs h0
  exact fmScTailH1B2_tail h0.le

private theorem fmScTailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B2 s := by
  rw [fmScTailH1B2_eq]
  exact le_trans (fmScTailH1B2_low_nonneg hs) (fmScTailH1B2_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fmScTailH1B3 (q : ℝ) : ℝ :=
  let X := (5 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-5 : ℝ) / 4)
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmScTailH1B3Exact (s : ℝ) : ℝ :=
  ((402448089167479215269050297521688417 : ℝ) / 14062500000000000000000000000000000
    + (-2176831619735435729167191728197 : ℝ) / 140625000000000000000000000000 * Real.sqrt 2)
    + ((2894570446207197493182760043 : ℝ) / 37500000000000000000000000
    + (-100590835864604022582239482722379 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((631480446667415870257004107 : ℝ) / 17578125000000000000000000
    + (-40753962802102222806059 : ℝ) / 2250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-104289705054075973 : ℝ) / 56250000000000000 + (226017878039365353623 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3 + ((-116167252094619521 : ℝ) / 70312500000000000
    + (5571129843287 : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 4 + ((-66839597 : ℝ) / 937500000
    + (437735477597 : ℝ) / 4394531250000 * Real.sqrt 2) * s ^ 5 + ((-430946 : ℝ) / 439453125
    + (137 : ℝ) / 281250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (572 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem fmScTailH1B3_eq (s : ℝ) : fmScTailH1B3 s = fmScTailH1B3Exact s := by
  simp only [fmScTailH1B3, fmScTailH1B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmScTailH1B3Low (s : ℝ) : ℝ :=
  (15766268200455267950390598177715601759519 : ℝ) / 2343750000000000000000000000000000000000
    + (2384963060074190668300588122138546693074899 : ℝ) / 123046875000000000000000000000000000000000
    * s + (386578170966103998757055790958993 : ℝ) / 37500000000000000000000000000000 * s ^ 2
    - (228760507789054025715886238403349 : ℝ) / 140625000000000000000000000000000 * s ^ 3
    - (141461278546883357968981 : ℝ) / 562500000000000000000000 * s ^ 4
    + (3397120424563185524721 : ℝ) / 48828125000000000000000 * s ^ 5 - (8205818195531 : ℝ)
    / 28125000000000000 * s ^ 6 + (963012092471 : ℝ) / 5859375000000000 * s ^ 7

private theorem fmScTailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmScTailH1B3Low s ≤ fmScTailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmScTailH1B3Exact s - fmScTailH1B3Low s =
      (2176831619735435729167191728197 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (100590835864604022582239482722379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (40753962802102222806059 : ℝ) / 2250000000000000000000 * fsGapHi * s ^ 2
      + (226017878039365353623 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3 + (5571129843287 : ℝ)
      / 5625000000000 * fsGapLo * s ^ 4 + (437735477597 : ℝ) / 4394531250000 * fsGapLo * s ^ 5
      + (137 : ℝ) / 281250 * fsGapLo * s ^ 6 + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fmScTailH1B3Exact fmScTailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2176831619735435729167191728197 : ℝ) / 140625000000000000000000000000 * fsGapHi
      + (100590835864604022582239482722379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (40753962802102222806059 : ℝ) / 2250000000000000000000 * fsGapHi * s ^ 2
      + (226017878039365353623 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3 + (5571129843287 : ℝ)
      / 5625000000000 * fsGapLo * s ^ 4 + (437735477597 : ℝ) / 4394531250000 * fsGapLo * s ^ 5
      + (137 : ℝ) / 281250 * fsGapLo * s ^ 6 + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmScTailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fmScTailH1B3Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fmScTailH1B3Low s =
      (15766268200455267950390598177715601759519 : ℝ) / 2343750000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (30667911607928147289941794637729340837845657 : ℝ)
      / 246093750000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (21092617357445104197614484099467489794148283 : ℝ)
      / 27343750000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (104293793146081307676206210902405335327044041 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (145422766815241135145489044309502921071643233 : ℝ)
      / 49218750000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (2413962755136321996127117102659469453549899 : ℝ) / 1093750000000000000000000000000000000000
      * s ^ 5 * ((4 : ℝ) - s) ^ 2 + (213774985415430766462453143292042181560841617 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (37762012210850932591645537295287688729348687 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmScTailH1B3Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fmScTailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmScTailH1B3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fmScTailH1B3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fmScTailH1B3Low s =
      (37762012210850932591645537295287688729348687 : ℝ)
      / 246093750000000000000000000000000000000000
      + (6319887507565720209883202221871454943074899 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (4 : ℝ))
      + (849110537158054520292678913447127 : ℝ) / 62500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (925356353575693872199626561596651 : ℝ)
      / 140625000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (4044667301494448134633687 : ℝ)
      / 2812500000000000000000000 * (s - (4 : ℝ)) ^ 4 + (17254935576004581574163 : ℝ)
      / 146484375000000000000000 * (s - (4 : ℝ)) ^ 5 + (606115035162857 : ℝ) / 140625000000000000
      * (s - (4 : ℝ)) ^ 6 + (963012092471 : ℝ) / 5859375000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fmScTailH1B3Low
    ring
  rw [key]
  positivity

private theorem fmScTailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B3Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fmScTailH1B3_iv0 hs h0
  exact fmScTailH1B3_tail h0.le

private theorem fmScTailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmScTailH1B3 s := by
  rw [fmScTailH1B3_eq]
  exact le_trans (fmScTailH1B3_low_nonneg hs) (fmScTailH1B3_low_le hs)

/-- Spin-2 paired test polynomial -/
private def fmS2PairVal (s : ℝ) : ℝ :=
  let D := (63 : ℝ) / 20 + s
  let C2 := D * (D - 3) + (6 : ℝ)
  fmPair_c0 D 1 + fmPair_c1 D 1 * C2 + fmPair_c2 D 1 * C2 ^ 2 + fmPair_c3 D 1 * C2 ^ 3

private def fmS2PairValExact (s : ℝ) : ℝ :=
  ((25215615765439739873068084290736143251 : ℝ) / 2343750000000000000000000000000000
    + (-8915046523859756609679182442178831417 : ℝ) / 1171875000000000000000000000000000 * Real.sqrt
    2) + ((2987699569913253314729146089001423 : ℝ) / 1230468750000000000000000000000
    + (-2090907053669371160991513491559161 : ℝ) / 1230468750000000000000000000000 * Real.sqrt 2) * s
    + ((-30463158614584903618651171787 : ℝ) / 8789062500000000000000000
    + (43333884376179398748551070091 : ℝ) / 17578125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-257534144046928763739119 : ℝ) / 175781250000000000000 + (729637360677404614144607 : ℝ)
    / 703125000000000000000 * Real.sqrt 2) * s ^ 3 + ((-691213162884471521 : ℝ) / 3906250000000000
    + (2200322511510360313 : ℝ) / 17578125000000000 * Real.sqrt 2) * s ^ 4
    + ((-3110247793467 : ℝ) / 488281250000 + (415053540802 : ℝ) / 91552734375 * Real.sqrt 2) * s ^ 5
    + ((-9702176 : ℝ) / 146484375 + (21012227 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-4576 : ℝ) / 1640625 + (1144 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fmS2PairVal_eq (s : ℝ) : fmS2PairVal s = fmS2PairValExact s := by
  simp only [fmS2PairVal, fmS2PairValExact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, fmPhiA_c0,
    fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2PairValLow (s : ℝ) : ℝ :=
  (469657145464567331572581473301303982778459 : ℝ) / 19531250000000000000000000000000000000000000
    + (1535522846901103722445065057785493083301841 : ℝ) / 61523437500000000000000000000000000000000
    * s + (35704976579654543709078513526867007567 : ℝ) / 1757812500000000000000000000000000000
    * s ^ 2 + (172647489412188077884395579363859 : ℝ) / 70312500000000000000000000000000 * s ^ 3
    + (42223479528338096999940727 : ℝ) / 585937500000000000000000000 * s ^ 4
    + (63381420613601113679 : ℝ) / 1525878906250000000000 * s ^ 5 + (6769426655523311 : ℝ)
    / 4882812500000000000 * s ^ 6 + (3469761825673 : ℝ) / 20507812500000000 * s ^ 7

private theorem fmS2PairVal_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2PairValLow s ≤ fmS2PairValExact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2PairValExact s - fmS2PairValLow s =
      (8915046523859756609679182442178831417 : ℝ) / 1171875000000000000000000000000000 * fsGapHi
      + (2090907053669371160991513491559161 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43333884376179398748551070091 : ℝ) / 17578125000000000000000000 * fsGapLo * s ^ 2
      + (729637360677404614144607 : ℝ) / 703125000000000000000 * fsGapLo * s ^ 3
      + (2200322511510360313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (415053540802 : ℝ)
      / 91552734375 * fsGapLo * s ^ 5 + (21012227 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fmS2PairValExact fmS2PairValLow fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (8915046523859756609679182442178831417 : ℝ) / 1171875000000000000000000000000000 * fsGapHi
      + (2090907053669371160991513491559161 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43333884376179398748551070091 : ℝ) / 17578125000000000000000000 * fsGapLo * s ^ 2
      + (729637360677404614144607 : ℝ) / 703125000000000000000 * fsGapLo * s ^ 3
      + (2200322511510360313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (415053540802 : ℝ)
      / 91552734375 * fsGapLo * s ^ 5 + (21012227 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2PairVal_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmS2PairValLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmS2PairValLow s =
      (469657145464567331572581473301303982778459 : ℝ)
      / 19531250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (30917575739171948642124809585435736722442120419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (209877581637340249869433291692243700462336821257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (117936239433916936408877755893435871851415760419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (175470712477927068272660145206613158314352580419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (729658151618253631403771545326199798128768201257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (321892538088637727081926921043589701537126220419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (58896554174476864346264877022902281613851862917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2PairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmS2PairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2PairVal_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmS2PairValLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmS2PairValLow s =
      (58896554174476864346264877022902281613851862917 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (1506389018878338722365453635278771162663947 : ℝ)
      / 20507812500000000000000000000000000000000 * (s - (1 : ℝ))
      + (50186515357773457405389195065156432567 : ℝ) / 1757812500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (224486884500409231195650328323859 : ℝ)
      / 70312500000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (179570536912067195063620727 : ℝ)
      / 585937500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (5093474902832586519 : ℝ)
      / 95367431640625000000 * (s - (1 : ℝ)) ^ 5 + (37657089094934933 : ℝ) / 14648437500000000000
      * (s - (1 : ℝ)) ^ 6 + (3469761825673 : ℝ) / 20507812500000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmS2PairValLow
    ring
  rw [key]
  positivity

private theorem fmS2PairVal_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2PairValLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmS2PairVal_iv0 hs h0
  exact fmS2PairVal_tail h0.le

private theorem fmS2PairVal_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2PairVal s := by
  rw [fmS2PairVal_eq]
  exact le_trans (fmS2PairVal_low_nonneg hs) (fmS2PairVal_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fmS2TailH0B0 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L

private def fmS2TailH0B0Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 4687500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * Real.sqrt 2)
    + ((284997744521733582603292853287 : ℝ) / 5625000000000000000000000000
    + (-80343861637845279106717133816129 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-134826458032199109774954219871 : ℝ) / 562500000000000000000000000
    + (30001332732626653935349741 : ℝ) / 225000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1477578427678345171559 : ℝ) / 11250000000000000000 + (110545157569345529642161 : ℝ)
    / 1250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-60133529593174598753 : ℝ) / 2250000000000000000 + (108897354123565711 : ℝ)
    / 4500000000000000 * Real.sqrt 2) * s ^ 4 + ((-296363158351 : ℝ) / 125000000000
    + (3804705726777337 : ℝ) / 1125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-2877312217 : ℝ) / 37500000000 + (17782847 : ℝ) / 75000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (172649 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH0B0_eq (s : ℝ) : fmS2TailH0B0 s = fmS2TailH0B0Exact s := by
  simp only [fmS2TailH0B0, fmS2TailH0B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH0B0Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 117187500000000000000000000000000000000000
    + (553156722301772439808240065598577150418649 : ℝ) / 123046875000000000000000000000000000000000
    * s - (1150229157322401692085755105693315383 : ℝ) / 22500000000000000000000000000000000 * s ^ 2
    - (7056827787827116549692554760426587 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (3373705592140607581409189507 : ℝ) / 450000000000000000000000000 * s ^ 4
    + (90446600482543921951733623 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (1939411897095066739 : ℝ) / 7500000000000000000 * s ^ 6 + (1162678844426753 : ℝ)
    / 125000000000000000 * s ^ 7

private theorem fmS2TailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH0B0Low s ≤ fmS2TailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH0B0Exact s - fmS2TailH0B0Low s =
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (80343861637845279106717133816129 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (30001332732626653935349741 : ℝ) / 225000000000000000000000 * fsGapLo * s ^ 2
      + (110545157569345529642161 : ℝ) / 1250000000000000000000 * fsGapLo * s ^ 3
      + (108897354123565711 : ℝ) / 4500000000000000 * fsGapLo * s ^ 4 + (3804705726777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (17782847 : ℝ) / 75000000 * fsGapLo * s ^ 6
      + (172649 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH0B0Exact fmS2TailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (80343861637845279106717133816129 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (30001332732626653935349741 : ℝ) / 225000000000000000000000 * fsGapLo * s ^ 2
      + (110545157569345529642161 : ℝ) / 1250000000000000000000 * fsGapLo * s ^ 3
      + (108897354123565711 : ℝ) / 4500000000000000 * fsGapLo * s ^ 4 + (3804705726777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (17782847 : ℝ) / 75000000 * fsGapLo * s ^ 6
      + (172649 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH0B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH0B0Low s =
      (11974047356698196149361323555350373982417957 : ℝ)
      / 117187500000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (1782311230326705731548444165260448061432185639 : ℝ)
      / 2460937500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (4910087241327779147134803444912347962284294797 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (1298639614524901878521661570106015698903177559 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (89164864797633104969929145041906015706380391 : ℝ)
      / 54687500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (914765015627865051378943743903114780872508437 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (189039437798998723430217513633675001203415439 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (175656221619804955372724520400510187085023057 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH0B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH0B0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH0B0Low s =
      (175656221619804955372724520400510187085023057 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (8671284279496966368157117743082469236597883 : ℝ)
      / 41015625000000000000000000000000000000000 * (s - (2 : ℝ))
      + (7929849240799489768285379635455494177 : ℝ) / 22500000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (221358991540230178276571582979573413 : ℝ)
      / 1125000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (22381160754770285500017224267 : ℝ)
      / 450000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (236110821187802101891733623 : ℝ)
      / 37500000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (2916062126413539259 : ℝ)
      / 7500000000000000000 * (s - (2 : ℝ)) ^ 6 + (1162678844426753 : ℝ) / 125000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH0B0Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH0B0_iv0 hs h0
  exact fmS2TailH0B0_tail h0.le

private theorem fmS2TailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B0 s := by
  rw [fmS2TailH0B0_eq]
  exact le_trans (fmS2TailH0B0_low_nonneg hs) (fmS2TailH0B0_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fmS2TailH0B1 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmS2TailH0B1Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 1562500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * Real.sqrt 2)
    + ((632355571985986526831770070819 : ℝ) / 3750000000000000000000000000
    + (-2591773673562401894228801825797 : ℝ) / 25634765625000000000000000000 * Real.sqrt 2) * s
    + ((-242010638618121526840368155977 : ℝ) / 375000000000000000000000000
    + (54177788019302760868823287 : ℝ) / 150000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-3819203840003563714129 : ℝ) / 11250000000000000000 + (5126276558272964904726229 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-72791940762970000699 : ℝ) / 1125000000000000000 + (43602636690810293 : ℝ) / 750000000000000
    * Real.sqrt 2) * s ^ 4 + ((-1316377463101 : ℝ) / 250000000000 + (4183378592302103 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-3822400639 : ℝ) / 25000000000 + (70096987 : ℝ)
    / 150000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (594929 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH0B1_eq (s : ℝ) : fmS2TailH0B1 s = fmS2TailH0B1Exact s := by
  simp only [fmS2TailH0B1, fmS2TailH0B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH0B1Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
    + (32871084405078558259873971281491712989157 : ℝ) / 1281738281250000000000000000000000000000 * s
    - (2018529285114374696427244541251708981 : ℝ) / 15000000000000000000000000000000000 * s ^ 2
    - (38875784683809483548313203633359727 : ℝ) / 2250000000000000000000000000000000 * s ^ 3
    + (3940643896376707671818042323 : ℝ) / 225000000000000000000000000 * s ^ 4
    + (98478048326156764762422137 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (2539923528755785973 : ℝ) / 5000000000000000000 * s ^ 6 + (4006460287843913 : ℝ)
    / 250000000000000000 * s ^ 7

private theorem fmS2TailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH0B1Low s ≤ fmS2TailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH0B1Exact s - fmS2TailH0B1Low s =
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (2591773673562401894228801825797 : ℝ) / 25634765625000000000000000000 * fsGapHi * s
      + (54177788019302760868823287 : ℝ) / 150000000000000000000000 * fsGapLo * s ^ 2
      + (5126276558272964904726229 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (43602636690810293 : ℝ) / 750000000000000 * fsGapLo * s ^ 4 + (4183378592302103 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (70096987 : ℝ) / 150000000 * fsGapLo * s ^ 6
      + (594929 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH0B1Exact fmS2TailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (2591773673562401894228801825797 : ℝ) / 25634765625000000000000000000 * fsGapHi * s
      + (54177788019302760868823287 : ℝ) / 150000000000000000000000 * fsGapLo * s ^ 2
      + (5126276558272964904726229 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (43602636690810293 : ℝ) / 750000000000000 * fsGapLo * s ^ 4 + (4183378592302103 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (70096987 : ℝ) / 150000000 * fsGapLo * s ^ 6
      + (594929 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH0B1Low s =
      (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (1802259949473135388528753245876814368041560639 : ℝ)
      / 820312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (5091451531416138364460716043952559942409294797 : ℝ)
      / 820312500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (4266537310097434502282164500517485918850157677 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (1000642365879937583784896160757280503732423519 : ℝ)
      / 164062500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (1643302611249595523163393837267247197200633437 : ℝ)
      / 820312500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (1030014230975336197191299878460323454610246317 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (44893689355791054294376672627185567637716019 : ℝ)
      / 273437500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH0B1_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH0B1Low s =
      (44893689355791054294376672627185567637716019 : ℝ)
      / 273437500000000000000000000000000000000000
      + (11239301240246876395965190606577295666036643 : ℝ)
      / 30761718750000000000000000000000000000000 * (s - (2 : ℝ))
      + (3674783358040014551354703932737967313 : ℝ) / 5000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (317379137637676504210918813268880091 : ℝ)
      / 750000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (23625431215692807646408698763 : ℝ)
      / 225000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (238015306933583785447422137 : ℝ)
      / 18750000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (3661732409352081613 : ℝ)
      / 5000000000000000000 * (s - (2 : ℝ)) ^ 6 + (4006460287843913 : ℝ) / 250000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH0B1Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH0B1_iv0 hs h0
  exact fmS2TailH0B1_tail h0.le

private theorem fmS2TailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B1 s := by
  rw [fmS2TailH0B1_eq]
  exact le_trans (fmS2TailH0B1_low_nonneg hs) (fmS2TailH0B1_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fmS2TailH0B2 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmS2TailH0B2Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 1562500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * Real.sqrt 2)
    + ((86839456866063236057119304383 : ℝ) / 468750000000000000000000000
    + (-85529653470148442123926183034879 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-18008558278188884518994301851 : ℝ) / 31250000000000000000000000
    + (4066685548605579292433091 : ℝ) / 12500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-13066468157748082070477 : ℝ) / 45000000000000000000 + (1095497861555144742693941 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-463435282726800641789 : ℝ) / 9000000000000000000 + (829839397644431467 : ℝ)
    / 18000000000000000 * Real.sqrt 2) * s ^ 4 + ((-5718300625831 : ℝ) / 1500000000000
    + (24112200420948709 : ℝ) / 4500000000000000 * Real.sqrt 2) * s ^ 5
    + ((-14837183959 : ℝ) / 150000000000 + (89989729 : ℝ) / 300000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (672943 : ℝ) / 105000000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH0B2_eq (s : ℝ) : fmS2TailH0B2 s = fmS2TailH0B2Exact s := by
  simp only [fmS2TailH0B2, fmS2TailH0B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH0B2Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
    + (1550592679623255288823694096416892480887399 : ℝ) / 41015625000000000000000000000000000000000
    * s - (145226145454345973038841513241961433 : ℝ) / 1250000000000000000000000000000000 * s ^ 2
    - (8404058635989194404344966777539983 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (24669956528410512796139509679 : ℝ) / 1800000000000000000000000000 * s ^ 4
    + (188276655293292081443805337 : ℝ) / 50000000000000000000000000 * s ^ 5
    + (9759032730780089773 : ℝ) / 30000000000000000000 * s ^ 6 + (4531833891914071 : ℝ)
    / 500000000000000000 * s ^ 7

private theorem fmS2TailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH0B2Low s ≤ fmS2TailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH0B2Exact s - fmS2TailH0B2Low s =
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (85529653470148442123926183034879 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (4066685548605579292433091 : ℝ) / 12500000000000000000000 * fsGapLo * s ^ 2
      + (1095497861555144742693941 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (829839397644431467 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (24112200420948709 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (89989729 : ℝ) / 300000000 * fsGapLo * s ^ 6
      + (672943 : ℝ) / 105000000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH0B2Exact fmS2TailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (85529653470148442123926183034879 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (4066685548605579292433091 : ℝ) / 12500000000000000000000 * fsGapLo * s ^ 2
      + (1095497861555144742693941 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (829839397644431467 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (24112200420948709 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (89989729 : ℝ) / 300000000 * fsGapLo * s ^ 6
      + (672943 : ℝ) / 105000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH0B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH0B2Low s =
      (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (1822208668619565045509062326493180674650935639 : ℝ)
      / 820312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (1757159498531942530653023766263140120011431599 : ℝ)
      / 273437500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (4636283943063377507333581878396370053490782677 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (3610144997621216515303414305703236223322270557 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (816313537489996861587457441627829662842919479 : ℝ)
      / 273437500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (1765406210516693834911615638806223468110246317 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (392919165648596981963451101565879968723819171 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH0B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH0B2_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH0B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH0B2Low s =
      (392919165648596981963451101565879968723819171 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (24625698725587125970813551803873407823912197 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (2 : ℝ))
      + (635642800372107348069828098374172127 : ℝ) / 1250000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (170127481111264658284716209069960017 : ℝ)
      / 562500000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (132150158827853368866709430999 : ℝ)
      / 1800000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (421524714600972073303805337 : ℝ)
      / 50000000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (13565773199987909413 : ℝ)
      / 30000000000000000000 * (s - (2 : ℝ)) ^ 6 + (4531833891914071 : ℝ) / 500000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH0B2Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH0B2_iv0 hs h0
  exact fmS2TailH0B2_tail h0.le

private theorem fmS2TailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B2 s := by
  rw [fmS2TailH0B2_eq]
  exact le_trans (fmS2TailH0B2_low_nonneg hs) (fmS2TailH0B2_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fmS2TailH0B3 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmS2TailH0B3Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 4687500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * Real.sqrt 2)
    + ((757075737871025250082138799309 : ℝ) / 11250000000000000000000000000
    + (-44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * Real.sqrt 2) * s
    + ((-191929098224833481712598838447 : ℝ) / 1125000000000000000000000000
    + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1232351889046857883399 : ℝ) / 15000000000000000000 + (1243670722396021099608433 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-121104631121805531209 : ℝ) / 9000000000000000000 + (217326520496747279 : ℝ)
    / 18000000000000000 * Real.sqrt 2) * s ^ 4 + ((-2699328517709 : ℝ) / 3000000000000
    + (5696119918391233 : ℝ) / 4500000000000000 * Real.sqrt 2) * s ^ 5
    + ((-18852204953 : ℝ) / 900000000000 + (113482223 : ℝ) / 1800000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (761141 : ℝ) / 630000000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH0B3_eq (s : ℝ) : fmS2TailH0B3 s = fmS2TailH0B3Exact s := by
  simp only [fmS2TailH0B3, fmS2TailH0B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH0B3Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 117187500000000000000000000000000000000000
    + (1024655329141998356665710555913025073060887 : ℝ) / 61523437500000000000000000000000000000000
    * s - (1473011695658134324288071064342115411 : ℝ) / 45000000000000000000000000000000000 * s ^ 2
    - (2990394361177949463585778499217793 : ℝ) / 750000000000000000000000000000000 * s ^ 3
    + (6513685050557072901419429123 : ℝ) / 1800000000000000000000000000 * s ^ 4
    + (44517080721236436670074469 : ℝ) / 50000000000000000000000000 * s ^ 5
    + (12278368894849674851 : ℝ) / 180000000000000000000 * s ^ 6 + (5125790119408877 : ℝ)
    / 3000000000000000000 * s ^ 7

private theorem fmS2TailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH0B3Low s ≤ fmS2TailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH0B3Exact s - fmS2TailH0B3Low s =
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * fsGapLo * s ^ 2
      + (1243670722396021099608433 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (217326520496747279 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (5696119918391233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (113482223 : ℝ) / 1800000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH0B3Exact fmS2TailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * fsGapLo * s ^ 2
      + (1243670722396021099608433 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (217326520496747279 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (5696119918391233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (113482223 : ℝ) / 1800000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH0B3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH0B3Low s =
      (11974047356698196149361323555350373982417957 : ℝ)
      / 117187500000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (1842157387765994702489371407109546981260310639 : ℝ)
      / 2460937500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (5450168133866846829629869209422929215159294797 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (1668181361607313321434044213609899833543802559 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (1409331140421090796421519503808548853482423519 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (3314516066715361951883298113001840154856883437 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (905354527870721084450080773979575014703415439 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (156591303778298685866244708946720047069398057 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH0B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH0B3_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH0B3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH0B3Low s =
      (156591303778298685866244708946720047069398057 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (794935827405707152556800786031105478259879 : ℝ) / 20507812500000000000000000000000000000000
      * (s - (2 : ℝ)) + (5352257274675693021138067917739479109 : ℝ)
      / 45000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (54335327453371181557190333310782207 : ℝ) / 750000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (30767988187172686349246237963 : ℝ) / 1800000000000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (277863249613723341920223407 : ℝ) / 150000000000000000000000000
      * (s - (2 : ℝ)) ^ 5 + (16584032595153131531 : ℝ) / 180000000000000000000 * (s - (2 : ℝ)) ^ 6
      + (5125790119408877 : ℝ) / 3000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH0B3Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH0B3_iv0 hs h0
  exact fmS2TailH0B3_tail h0.le

private theorem fmS2TailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH0B3 s := by
  rw [fmS2TailH0B3_eq]
  exact le_trans (fmS2TailH0B3_low_nonneg hs) (fmS2TailH0B3_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fmS2TailH1B0 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M

private def fmS2TailH1B0Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 4687500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * Real.sqrt 2)
    + ((757075737871025250082138799309 : ℝ) / 11250000000000000000000000000
    + (-44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * Real.sqrt 2) * s
    + ((-191929098224833481712598838447 : ℝ) / 1125000000000000000000000000
    + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1232351889046857883399 : ℝ) / 15000000000000000000 + (1243670722396021099608433 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-121104631121805531209 : ℝ) / 9000000000000000000 + (217326520496747279 : ℝ)
    / 18000000000000000 * Real.sqrt 2) * s ^ 4 + ((-2699328517709 : ℝ) / 3000000000000
    + (5696119918391233 : ℝ) / 4500000000000000 * Real.sqrt 2) * s ^ 5
    + ((-18852204953 : ℝ) / 900000000000 + (113482223 : ℝ) / 1800000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (761141 : ℝ) / 630000000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH1B0_eq (s : ℝ) : fmS2TailH1B0 s = fmS2TailH1B0Exact s := by
  simp only [fmS2TailH1B0, fmS2TailH1B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH1B0Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 117187500000000000000000000000000000000000
    + (1024655329141998356665710555913025073060887 : ℝ) / 61523437500000000000000000000000000000000
    * s - (1473011695658134324288071064342115411 : ℝ) / 45000000000000000000000000000000000 * s ^ 2
    - (2990394361177949463585778499217793 : ℝ) / 750000000000000000000000000000000 * s ^ 3
    + (6513685050557072901419429123 : ℝ) / 1800000000000000000000000000 * s ^ 4
    + (44517080721236436670074469 : ℝ) / 50000000000000000000000000 * s ^ 5
    + (12278368894849674851 : ℝ) / 180000000000000000000 * s ^ 6 + (5125790119408877 : ℝ)
    / 3000000000000000000 * s ^ 7

private theorem fmS2TailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH1B0Low s ≤ fmS2TailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH1B0Exact s - fmS2TailH1B0Low s =
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * fsGapLo * s ^ 2
      + (1243670722396021099608433 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (217326520496747279 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (5696119918391233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (113482223 : ℝ) / 1800000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH1B0Exact fmS2TailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (44061274693150011816265353822127 : ℝ) / 1230468750000000000000000000000 * fsGapHi * s
      + (43869981157145879791820897 : ℝ) / 450000000000000000000000 * fsGapLo * s ^ 2
      + (1243670722396021099608433 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (217326520496747279 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (5696119918391233 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (113482223 : ℝ) / 1800000000 * fsGapLo * s ^ 6
      + (761141 : ℝ) / 630000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH1B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH1B0Low s =
      (11974047356698196149361323555350373982417957 : ℝ)
      / 117187500000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (1842157387765994702489371407109546981260310639 : ℝ)
      / 2460937500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (5450168133866846829629869209422929215159294797 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (1668181361607313321434044213609899833543802559 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (1409331140421090796421519503808548853482423519 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (3314516066715361951883298113001840154856883437 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (905354527870721084450080773979575014703415439 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (156591303778298685866244708946720047069398057 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH1B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH1B0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH1B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH1B0Low s =
      (156591303778298685866244708946720047069398057 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (794935827405707152556800786031105478259879 : ℝ) / 20507812500000000000000000000000000000000
      * (s - (2 : ℝ)) + (5352257274675693021138067917739479109 : ℝ)
      / 45000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (54335327453371181557190333310782207 : ℝ) / 750000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (30767988187172686349246237963 : ℝ) / 1800000000000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (277863249613723341920223407 : ℝ) / 150000000000000000000000000
      * (s - (2 : ℝ)) ^ 5 + (16584032595153131531 : ℝ) / 180000000000000000000 * (s - (2 : ℝ)) ^ 6
      + (5125790119408877 : ℝ) / 3000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH1B0Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH1B0_iv0 hs h0
  exact fmS2TailH1B0_tail h0.le

private theorem fmS2TailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B0 s := by
  rw [fmS2TailH1B0_eq]
  exact le_trans (fmS2TailH1B0_low_nonneg hs) (fmS2TailH1B0_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fmS2TailH1B1 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmS2TailH1B1Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 1562500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * Real.sqrt 2)
    + ((409717910406772305853661581777 : ℝ) / 1875000000000000000000000000
    + (-90715445302451605141135232253629 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-83877748555700174598633027341 : ℝ) / 187500000000000000000000000
    + (19469867865512404037222351 : ℝ) / 75000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1823173169019071966141 : ℝ) / 9000000000000000000 + (1540016444077773813437417 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-52638500800806509093 : ℝ) / 1800000000000000000 + (474119725336052207 : ℝ)
    / 18000000000000000 * Real.sqrt 2) * s ^ 4 + ((-37182576989 : ℝ) / 23437500000
    + (10064519089398689 : ℝ) / 4500000000000000 * Real.sqrt 2) * s ^ 5
    + ((-2007510497 : ℝ) / 75000000000 + (11746247 : ℝ) / 150000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (44099 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH1B1_eq (s : ℝ) : fmS2TailH1B1 s = fmS2TailH1B1Exact s := by
  simp only [fmS2TailH1B1, fmS2TailH1B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH1B1Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
    + (2548028636944738137839148127235207811356149 : ℝ) / 41015625000000000000000000000000000000000
    * s - (601654822932058486055021984890346813 : ℝ) / 7500000000000000000000000000000000 * s ^ 2
    - (10105431978623156363582072937880171 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (14412153774931924612377065059 : ℝ) / 1800000000000000000000000000 * s ^ 4
    + (78825829034126538576641477 : ℝ) / 50000000000000000000000000 * s ^ 5
    + (1259668082034792539 : ℝ) / 15000000000000000000 * s ^ 6 + (296978113747403 : ℝ)
    / 250000000000000000 * s ^ 7

private theorem fmS2TailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH1B1Low s ≤ fmS2TailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH1B1Exact s - fmS2TailH1B1Low s =
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (90715445302451605141135232253629 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (19469867865512404037222351 : ℝ) / 75000000000000000000000 * fsGapLo * s ^ 2
      + (1540016444077773813437417 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (474119725336052207 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (10064519089398689 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (11746247 : ℝ) / 150000000 * fsGapLo * s ^ 6
      + (44099 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH1B1Exact fmS2TailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (90715445302451605141135232253629 : ℝ) / 820312500000000000000000000000 * fsGapHi * s
      + (19469867865512404037222351 : ℝ) / 75000000000000000000000 * fsGapLo * s ^ 2
      + (1540016444077773813437417 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (474119725336052207 : ℝ) / 18000000000000000 * fsGapLo * s ^ 4 + (10064519089398689 : ℝ)
      / 4500000000000000 * fsGapLo * s ^ 5 + (11746247 : ℝ) / 150000000 * fsGapLo * s ^ 6
      + (44099 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH1B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH1B1Low s =
      (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (1862106106912424359469680487725913287869685639 : ℝ)
      / 820312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (5628857772137866067300667120056438070284294797 : ℝ)
      / 820312500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (5372804226580502421270683403263028947772032677 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (4845841844905328263225702717148056897572270557 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (4180091520960733319004223901120191321185008437 : ℝ)
      / 820312500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (3666720956707632671788869005071226620110246317 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (546628657021195133234017152114440313692569171 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH1B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH1B1_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH1B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH1B1Low s =
      (546628657021195133234017152114440313692569171 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (3991991061018331521231276493246389393443447 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (2 : ℝ))
      + (1538400472443048932719099327494446347 : ℝ) / 7500000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (148762984857811317445280581657119829 : ℝ)
      / 1125000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (52457770295182749228767996779 : ℝ)
      / 1800000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (134201784626474610536641477 : ℝ)
      / 50000000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (1509129697582611059 : ℝ)
      / 15000000000000000000 * (s - (2 : ℝ)) ^ 6 + (296978113747403 : ℝ) / 250000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH1B1Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH1B1_iv0 hs h0
  exact fmS2TailH1B1_tail h0.le

private theorem fmS2TailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B1 s := by
  rw [fmS2TailH1B1_eq]
  exact le_trans (fmS2TailH1B1_low_nonneg hs) (fmS2TailH1B1_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fmS2TailH1B2 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmS2TailH1B2Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 1562500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * Real.sqrt 2)
    + ((881795903756063973332507527799 : ℝ) / 3750000000000000000000000000
    + (-23327085304650796662434939215751 : ℝ) / 205078125000000000000000000000 * Real.sqrt 2) * s
    + ((-48438744721462998926345673639 : ℝ) / 125000000000000000000000000
    + (11485602104939491333106169 : ℝ) / 50000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1843902683677202594243 : ℝ) / 11250000000000000000 + (2522359442142902216924369 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-1262847004570998701 : ℝ) / 62500000000000000 + (327171812463563 : ℝ) / 17578125000000
    * Real.sqrt 2) * s ^ 4 + ((-38157293173 : ℝ) / 46875000000 + (111909709902433 : ℝ)
    / 93750000000000 * Real.sqrt 2) * s ^ 5 + ((-26876623 : ℝ) / 3125000000 + (449969 : ℝ)
    / 18750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (1273 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH1B2_eq (s : ℝ) : fmS2TailH1B2 s = fmS2TailH1B2Exact s := by
  simp only [fmS2TailH1B2, fmS2TailH1B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH1B2Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
    + (761686653901369890586718785661091369147631 : ℝ) / 10253906250000000000000000000000000000000
    * s - (313240361979435095905045387668673947 : ℝ) / 5000000000000000000000000000000000 * s ^ 2
    - (12065043510388553767881761164560547 : ℝ) / 2250000000000000000000000000000000 * s ^ 3
    + (3583836479185053713222477 : ℝ) / 585937500000000000000000 * s ^ 4
    + (8194964315891303806024621 : ℝ) / 9375000000000000000000000 * s ^ 5 + (15836417481535551 : ℝ)
    / 625000000000000000 * s ^ 6 + (8572827928081 : ℝ) / 31250000000000000 * s ^ 7

private theorem fmS2TailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH1B2Low s ≤ fmS2TailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH1B2Exact s - fmS2TailH1B2Low s =
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (23327085304650796662434939215751 : ℝ) / 205078125000000000000000000000 * fsGapHi * s
      + (11485602104939491333106169 : ℝ) / 50000000000000000000000 * fsGapLo * s ^ 2
      + (2522359442142902216924369 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (327171812463563 : ℝ) / 17578125000000 * fsGapLo * s ^ 4 + (111909709902433 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (449969 : ℝ) / 18750000 * fsGapLo * s ^ 6
      + (1273 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH1B2Exact fmS2TailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 781250000000000000000000000000 * fsGapHi
      + (23327085304650796662434939215751 : ℝ) / 205078125000000000000000000000 * fsGapHi * s
      + (11485602104939491333106169 : ℝ) / 50000000000000000000000 * fsGapLo * s ^ 2
      + (2522359442142902216924369 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (327171812463563 : ℝ) / 17578125000000 * fsGapLo * s ^ 4 + (111909709902433 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (449969 : ℝ) / 18750000 * fsGapLo * s ^ 6
      + (1273 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH1B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH1B2Low s =
      (11974047356698196149361323555350373982417957 : ℝ) / 39062500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (1882054826058854016449989568342279594479060639 : ℝ)
      / 820312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (1935403361500071771714635895495531787636431599 : ℝ)
      / 273437500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (5739577877131684330156367550250803707412657677 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (5473320792208036247199265305161482859697270557 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (1701868142743693663882365663246883954171044479 : ℝ)
      / 273437500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (4832643723357213870945806610990329758610246317 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (711462186947315791190522154741790798676944171 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH1B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH1B2_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH1B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH1B2Low s =
      (711462186947315791190522154741790798676944171 : ℝ)
      / 2460937500000000000000000000000000000000000
      + (76870617330206597597837745938648870900189 : ℝ) / 2563476562500000000000000000000000000000
      * (s - (2 : ℝ)) + (1922524754961663031264634747211556279 : ℝ)
      / 15000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (186169503454157516136149093875439453 : ℝ) / 2250000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (25710653350869116228634307 : ℝ) / 1562500000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (11261554726355344186024621 : ℝ) / 9375000000000000000000000
      * (s - (2 : ℝ)) ^ 5 + (18236809301398231 : ℝ) / 625000000000000000 * (s - (2 : ℝ)) ^ 6
      + (8572827928081 : ℝ) / 31250000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH1B2Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH1B2_iv0 hs h0
  exact fmS2TailH1B2_tail h0.le

private theorem fmS2TailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B2 s := by
  rw [fmS2TailH1B2_eq]
  exact le_trans (fmS2TailH1B2_low_nonneg hs) (fmS2TailH1B2_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fmS2TailH1B3 (q : ℝ) : ℝ :=
  let X := (103 : ℝ) / 20 + q
  let L := (2589 : ℝ) / 400
  let U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmS2TailH1B3Exact (s : ℝ) : ℝ :=
  ((1723600178312250619410166520347146139 : ℝ) / 4687500000000000000000000000000000
    + (-440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * Real.sqrt 2)
    + ((236038996674645833739422973011 : ℝ) / 2812500000000000000000000000
    + (-95901237134754768158344281472379 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-1947051709121866007154870893 : ℝ) / 17578125000000000000000000
    + (3802649113565859695805289 : ℝ) / 56250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-61059053607730935827 : ℝ) / 1406250000000000000 + (42758767161472699353623 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3 + ((-306506655484869521 : ℝ) / 70312500000000000
    + (598372797350653 : ℝ) / 140625000000000 * Real.sqrt 2) * s ^ 4
    + ((-2566925383 : ℝ) / 23437500000 + (815812727597 : ℝ) / 4394531250000 * Real.sqrt 2) * s ^ 5
    + ((-430946 : ℝ) / 439453125 + (14233 : ℝ) / 7031250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (572 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem fmS2TailH1B3_eq (s : ℝ) : fmS2TailH1B3 s = fmS2TailH1B3Exact s := by
  simp only [fmS2TailH1B3, fmS2TailH1B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmS2TailH1B3Low (s : ℝ) : ℝ :=
  (11974047356698196149361323555350373982417957 : ℝ) / 117187500000000000000000000000000000000000
    + (3545464594266220986854602158053523141824899 : ℝ) / 123046875000000000000000000000000000000000
    * s - (85280751985087408887918455502262507 : ℝ) / 5625000000000000000000000000000000 * s ^ 2
    - (58902517775525665861282080403349 : ℝ) / 140625000000000000000000000000000 * s ^ 3
    + (23321361439683003517572761 : ℝ) / 14062500000000000000000000 * s ^ 4
    + (22414497146974659324163 : ℝ) / 146484375000000000000000 * s ^ 5 + (1323336563321221 : ℝ)
    / 703125000000000000 * s ^ 6 + (963012092471 : ℝ) / 5859375000000000 * s ^ 7

private theorem fmS2TailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmS2TailH1B3Low s ≤ fmS2TailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmS2TailH1B3Exact s - fmS2TailH1B3Low s =
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (95901237134754768158344281472379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (3802649113565859695805289 : ℝ) / 56250000000000000000000 * fsGapLo * s ^ 2
      + (42758767161472699353623 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (598372797350653 : ℝ) / 140625000000000 * fsGapLo * s ^ 4 + (815812727597 : ℝ)
      / 4394531250000 * fsGapLo * s ^ 5 + (14233 : ℝ) / 7031250 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fmS2TailH1B3Exact fmS2TailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (440046085383915922503343054855597 : ℝ) / 2343750000000000000000000000000 * fsGapHi
      + (95901237134754768158344281472379 : ℝ) / 2460937500000000000000000000000 * fsGapHi * s
      + (3802649113565859695805289 : ℝ) / 56250000000000000000000 * fsGapLo * s ^ 2
      + (42758767161472699353623 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (598372797350653 : ℝ) / 140625000000000 * fsGapLo * s ^ 4 + (815812727597 : ℝ)
      / 4394531250000 * fsGapLo * s ^ 5 + (14233 : ℝ) / 7031250 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmS2TailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmS2TailH1B3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmS2TailH1B3Low s =
      (11974047356698196149361323555350373982417957 : ℝ)
      / 117187500000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (1902003545205283673430298648958645901088435639 : ℝ)
      / 2460937500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (5982225070953894573159590908713401093034294797 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (226083347363884852020077069580297177020491951 : ℝ)
      / 54687500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (2035439544984787868138513466821974815607423519 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (6073891835952716685519336285113221778841258437 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (2052200405050667006906565879898678153203415439 : ℝ)
      / 2460937500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (104494651472145193667402950733023510684591019 : ℝ)
      / 820312500000000000000000000000000000000000 * s ^ 7 := by
    unfold fmS2TailH1B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmS2TailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmS2TailH1B3_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmS2TailH1B3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmS2TailH1B3Low s =
      (104494651472145193667402950733023510684591019 : ℝ)
      / 820312500000000000000000000000000000000000
      + (3554681896609551502722402137370389279324899 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (2 : ℝ))
      + (196487113367921054357901086800933733 : ℝ) / 5625000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (2722812740392030845592397999596651 : ℝ)
      / 140625000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (47074426702904653668769241 : ℝ)
      / 14062500000000000000000000 * (s - (2 : ℝ)) ^ 4 + (27745163949466811824163 : ℝ)
      / 146484375000000000000000 * (s - (2 : ℝ)) ^ 5 + (2941196878672501 : ℝ) / 703125000000000000
      * (s - (2 : ℝ)) ^ 6 + (963012092471 : ℝ) / 5859375000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmS2TailH1B3Low
    ring
  rw [key]
  positivity

private theorem fmS2TailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmS2TailH1B3_iv0 hs h0
  exact fmS2TailH1B3_tail h0.le

private theorem fmS2TailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmS2TailH1B3 s := by
  rw [fmS2TailH1B3_eq]
  exact le_trans (fmS2TailH1B3_low_nonneg hs) (fmS2TailH1B3_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 0. -/
private def fmSLPairH0B0 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  bernB0 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) L

private def fmSLPairH0B0Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 2343750000000000000000000000000000
    + (-4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((-781691118347167849706574974164577 : ℝ) / 1230468750000000000000000000000
    + (245239765298586948740151250461613 : ℝ) / 410156250000000000000000000000 * Real.sqrt 2) * s
    + ((-65390783430034713277785444287 : ℝ) / 8789062500000000000000000
    + (10400286772590636539007810149 : ℝ) / 1953125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-402974483063530187232119 : ℝ) / 175781250000000000000 + (381174666891979620930869 : ℝ)
    / 234375000000000000000 * Real.sqrt 2) * s ^ 3 + ((-2643866639885088563 : ℝ) / 11718750000000000
    + (2810221309744212313 : ℝ) / 17578125000000000 * Real.sqrt 2) * s ^ 4
    + ((-3617861805467 : ℝ) / 488281250000 + (161515300559 : ℝ) / 30517578125 * Real.sqrt 2) * s ^ 5
    + ((-14993176 : ℝ) / 146484375 + (32916977 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-4576 : ℝ) / 1640625 + (1144 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH0B0_eq (s : ℝ) : fmSLPairH0B0 s = fmSLPairH0B0Exact s := by
  simp only [fmSLPairH0B0, fmSLPairH0B0Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH0B0Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 58593750000000000000000000000000000000000000
    + (25877308800592421680841867593920648299890843 : ℝ)
    / 123046875000000000000000000000000000000000 * s + (159247259694552100625421533062937443817 : ℝ)
    / 1757812500000000000000000000000000000 * s ^ 2 + (528921839739303816578339196939859 : ℝ)
    / 70312500000000000000000000000000 * s ^ 3 + (93923663042409379526082909 : ℝ)
    / 195312500000000000000000000 * s ^ 4 + (230076573911714236483 : ℝ) / 3051757812500000000000
    * s ^ 5 + (52403576854045183 : ℝ) / 14648437500000000000 * s ^ 6 + (3469761825673 : ℝ)
    / 20507812500000000 * s ^ 7

private theorem fmSLPairH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH0B0Low s ≤ fmSLPairH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH0B0Exact s - fmSLPairH0B0Low s =
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (245239765298586948740151250461613 : ℝ) / 410156250000000000000000000000 * fsGapLo * s
      + (10400286772590636539007810149 : ℝ) / 1953125000000000000000000 * fsGapLo * s ^ 2
      + (381174666891979620930869 : ℝ) / 234375000000000000000 * fsGapLo * s ^ 3
      + (2810221309744212313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (161515300559 : ℝ)
      / 30517578125 * fsGapLo * s ^ 5 + (32916977 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH0B0Exact fmSLPairH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (245239765298586948740151250461613 : ℝ) / 410156250000000000000000000000 * fsGapLo * s
      + (10400286772590636539007810149 : ℝ) / 1953125000000000000000000 * fsGapLo * s ^ 2
      + (381174666891979620930869 : ℝ) / 234375000000000000000 * fsGapLo * s ^ 3
      + (2810221309744212313 : ℝ) / 17578125000000000 * fsGapLo * s ^ 4 + (161515300559 : ℝ)
      / 30517578125 * fsGapLo * s ^ 5 + (32916977 : ℝ) / 439453125 * fsGapLo * s ^ 6
      + (1144 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH0B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH0B0Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 58593750000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (270867164870850180107658718882760491085440049419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (1700393840416509661186027257609957132924945438257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (901737649107972647520315331094519174255156909419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1277655842032779460658804506210990387425965339419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (5090014085824235487595869527618106570962221308257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2161087635494314566927926066264964089439482199419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (54559874755985737319986463543641338597595727131 : ℝ)
      / 175781250000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH0B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH0B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH0B0Low s =
      (54559874755985737319986463543641338597595727131 : ℝ)
      / 175781250000000000000000000000000000000000000
      + (51234622754898656175141064737346150184270843 : ℝ)
      / 123046875000000000000000000000000000000000 * (s - (1 : ℝ))
      + (205414088554644960094747529919426868817 : ℝ) / 1757812500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (722628671946701380749581785899859 : ℝ)
      / 70312500000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (537556408020573915401928727 : ℝ)
      / 585937500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (306424050684498840233 : ℝ)
      / 3051757812500000000000 * (s - (1 : ℝ)) ^ 5 + (23250795327470061 : ℝ) / 4882812500000000000
      * (s - (1 : ℝ)) ^ 6 + (3469761825673 : ℝ) / 20507812500000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH0B0Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH0B0_iv0 hs h0
  exact fmSLPairH0B0_tail h0.le

private theorem fmSLPairH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B0 s := by
  rw [fmSLPairH0B0_eq]
  exact le_trans (fmSLPairH0B0_low_nonneg hs) (fmSLPairH0B0_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 1. -/
private def fmSLPairH0B1 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB1 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) L M

private def fmSLPairH0B1Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 781250000000000000000000000000000
    + (-14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((-425079110651405009312994389107279 : ℝ) / 820312500000000000000000000000
    + (51036409362035939646876210482369 : ℝ) / 68359375000000000000000000000 * Real.sqrt 2) * s
    + ((-2906250229076368743472752880483 : ℝ) / 187500000000000000000000000
    + (1045840457847635485628144685161 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-10604471062138630272787817 : ℝ) / 2812500000000000000000 + (30354269422994672284670951 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-17875470630040296097 : ℝ) / 93750000000000000 + (19456733690571159847 : ℝ)
    / 140625000000000000 * Real.sqrt 2) * s ^ 4 + ((83972947883801 : ℝ) / 11718750000000
    + (-226434338000153 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5 + ((264866343 : ℝ) / 1562500000
    + (-264763843 : ℝ) / 2343750000 * Real.sqrt 2) * s ^ 6 + ((-6606 : ℝ) / 546875 + (9909 : ℝ)
    / 1093750 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH0B1_eq (s : ℝ) : fmSLPairH0B1 s = fmSLPairH0B1Exact s := by
  simp only [fmSLPairH0B1, fmSLPairH0B1Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH0B1Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 19531250000000000000000000000000000000000000
    + (11025936922052414340368877912921124870056359 : ℝ) / 20507812500000000000000000000000000000000
    * s + (2591664502519203107502699209381988699157 : ℝ) / 9375000000000000000000000000000000000
    * s ^ 2 + (50953524527753879408394435696571387 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (23425690652219770056952471913 : ℝ) / 4687500000000000000000000000 * s ^ 4
    + (261087995780843681415931 : ℝ) / 781250000000000000000000 * s ^ 5 + (1143344845077548683 : ℝ)
    / 117187500000000000000 * s ^ 6 + (80144218952433 : ℝ) / 109375000000000000 * s ^ 7

private theorem fmSLPairH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH0B1Low s ≤ fmSLPairH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH0B1Exact s - fmSLPairH0B1Low s =
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (51036409362035939646876210482369 : ℝ) / 68359375000000000000000000000 * fsGapLo * s
      + (1045840457847635485628144685161 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (30354269422994672284670951 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (19456733690571159847 : ℝ) / 140625000000000000 * fsGapLo * s ^ 4 + (226434338000153 : ℝ)
      / 46875000000000 * fsGapHi * s ^ 5 + (264763843 : ℝ) / 2343750000 * fsGapHi * s ^ 6
      + (9909 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH0B1Exact fmSLPairH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (51036409362035939646876210482369 : ℝ) / 68359375000000000000000000000 * fsGapLo * s
      + (1045840457847635485628144685161 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (30354269422994672284670951 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (19456733690571159847 : ℝ) / 140625000000000000 * fsGapLo * s ^ 4 + (226434338000153 : ℝ)
      / 46875000000000 * fsGapHi * s ^ 5 + (264763843 : ℝ) / 2343750000 * fsGapHi * s ^ 6
      + (9909 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH0B1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH0B1Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 19531250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (232612815305974250106617601201976505487658799419 : ℝ)
      / 410156250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (1472779983226282746695228568791659014254476688257 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2372252926010304040144433707196475508540345728257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (3408633206519674329716044506404436490226833518257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (1531887892320369265106456874183343983406730019419 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (5948603185817003354918369944093184379426665348257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (152742734094739157960928264399882627933724681393 : ℝ)
      / 175781250000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH0B1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH0B1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH0B1Low s =
      (152742734094739157960928264399882627933724681393 : ℝ)
      / 175781250000000000000000000000000000000000000
      + (12798256540210128209725958429175536577715367 : ℝ)
      / 10253906250000000000000000000000000000000 * (s - (1 : ℝ))
      + (4179457736441596012985501484752273374157 : ℝ) / 9375000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (77450228822206772902594215133051387 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (32064553761120259209230401913 : ℝ)
      / 4687500000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (318843422426810578735931 : ℝ)
      / 781250000000000000000000 * (s - (1 : ℝ)) ^ 5 + (1744426487220796183 : ℝ)
      / 117187500000000000000 * (s - (1 : ℝ)) ^ 6 + (80144218952433 : ℝ) / 109375000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH0B1Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH0B1_iv0 hs h0
  exact fmSLPairH0B1_tail h0.le

private theorem fmSLPairH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B1 s := by
  rw [fmSLPairH0B1_eq]
  exact le_trans (fmSLPairH0B1_low_nonneg hs) (fmSLPairH0B1_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 2. -/
private def fmSLPairH0B2 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB2 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) L M

private def fmSLPairH0B2Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 781250000000000000000000000000000
    + (-14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((178306003847881420196790292528649 : ℝ) / 205078125000000000000000000000
    + (-41094127850443190152646408532137 : ℝ) / 136718750000000000000000000000 * Real.sqrt 2) * s
    + ((-330545515291399951627102054433 : ℝ) / 31250000000000000000000000
    + (359263624114176738377144854433 : ℝ) / 46875000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1394630604645808635521293 : ℝ) / 703125000000000000000 + (8122690461283404001683383 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-1489045337673827589 : ℝ) / 100000000000000000 + (829812759689467863 : ℝ)
    / 50000000000000000 * Real.sqrt 2) * s ^ 4 + ((844836622124011 : ℝ) / 187500000000000
    + (-658575442796511 : ℝ) / 250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-9724816291 : ℝ) / 12500000000 + (10933923791 : ℝ) / 18750000000 * Real.sqrt 2) * s ^ 6
    + ((-76579 : ℝ) / 2187500 + (229737 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH0B2_eq (s : ℝ) : fmSLPairH0B2 s = fmSLPairH0B2Exact s := by
  simp only [fmSLPairH0B2, fmSLPairH0B2Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH0B2Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 19531250000000000000000000000000000000000000
    + (9113219443746976648541157243652955977369091 : ℝ) / 20507812500000000000000000000000000000000
    * s + (408573891712219778649214517590267216207 : ℝ) / 1562500000000000000000000000000000000
    * s ^ 2 + (33017417611395225121022654926309771 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (42900979014360928700286111531 : ℝ) / 5000000000000000000000000000 * s ^ 4
    + (29262375966816240388271573 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (29189295955073511489 : ℝ) / 625000000000000000000 * s ^ 6 + (1858118117819669 : ℝ)
    / 875000000000000000 * s ^ 7

private theorem fmSLPairH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH0B2Low s ≤ fmSLPairH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH0B2Exact s - fmSLPairH0B2Low s =
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (41094127850443190152646408532137 : ℝ) / 136718750000000000000000000000 * fsGapHi * s
      + (359263624114176738377144854433 : ℝ) / 46875000000000000000000000 * fsGapLo * s ^ 2
      + (8122690461283404001683383 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (829812759689467863 : ℝ) / 50000000000000000 * fsGapLo * s ^ 4 + (658575442796511 : ℝ)
      / 250000000000000 * fsGapHi * s ^ 5 + (10933923791 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (229737 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH0B2Exact fmSLPairH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (41094127850443190152646408532137 : ℝ) / 136718750000000000000000000000 * fsGapHi * s
      + (359263624114176738377144854433 : ℝ) / 46875000000000000000000000 * fsGapLo * s ^ 2
      + (8122690461283404001683383 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (829812759689467863 : ℝ) / 50000000000000000 * fsGapLo * s ^ 4 + (658575442796511 : ℝ)
      / 250000000000000 * fsGapHi * s ^ 5 + (10933923791 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (229737 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH0B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH0B2Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 19531250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (194358465739865496270063187816613127633913439419 : ℝ)
      / 410156250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (412373070139624259872692602978820628599407759419 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2012858790397592173311832276820790057761543738257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (2926850789921603157841367585685000829854201698257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (1332694483851584783581770760497625013129565719419 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (5248354131322443102755999526669484929927530118257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (957531797093113991392417215418697378754742939751 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH0B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH0B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH0B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH0B2Low s =
      (957531797093113991392417215418697378754742939751 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (24239474138822580616515349687689945355927841 : ℝ)
      / 20507812500000000000000000000000000000000 * (s - (1 : ℝ))
      + (2332545926419040971202671269540420923621 : ℝ) / 4687500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (57279429547722344853694141065259771 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (198850706391233532413441480593 : ℝ)
      / 15000000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (41442828816680406624311573 : ℝ)
      / 37500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (38479886544171856489 : ℝ)
      / 625000000000000000000 * (s - (1 : ℝ)) ^ 6 + (1858118117819669 : ℝ) / 875000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH0B2Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH0B2_iv0 hs h0
  exact fmSLPairH0B2_tail h0.le

private theorem fmSLPairH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B2 s := by
  rw [fmSLPairH0B2_eq]
  exact le_trans (fmSLPairH0B2_low_nonneg hs) (fmSLPairH0B2_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 3. -/
private def fmSLPairH0B3 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB3 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) L M

private def fmSLPairH0B3Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 2343750000000000000000000000000000
    + (-4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((1851527141434456370887316729336471 : ℝ) / 2460937500000000000000000000000
    + (-46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * Real.sqrt 2) * s
    + ((-1416078727538314548647846772713 : ℝ) / 562500000000000000000000000
    + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1201607552699806015011259 : ℝ) / 2812500000000000000000 + (3556846467190407523377527 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-7974095281101337449 : ℝ) / 500000000000000000 + (30532606487696672347 : ℝ)
    / 2250000000000000000 * Real.sqrt 2) * s ^ 4 + ((-857051615559883 : ℝ) / 187500000000000
    + (2596544224800899 : ℝ) / 750000000000000 * Real.sqrt 2) * s ^ 5
    + ((-32678156543 : ℝ) / 50000000000 + (35804041543 : ℝ) / 75000000000 * Real.sqrt 2) * s ^ 6
    + ((-131377 : ℝ) / 8750000 + (394131 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH0B3_eq (s : ℝ) : fmSLPairH0B3 s = fmSLPairH0B3Exact s := by
  simp only [fmSLPairH0B3, fmSLPairH0B3Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH0B3Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 58593750000000000000000000000000000000000000
    + (1800125491322107432156832188861039613308679 : ℝ) / 15380859375000000000000000000000000000000
    * s + (2127292698375180303184508217485842895327 : ℝ) / 28125000000000000000000000000000000000
    * s ^ 2 + (22371030236927148868274551307085899 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (243206580815028868511517959413 : ℝ) / 75000000000000000000000000000 * s ^ 4
    + (24386159576739747876857063 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (53910877442316717897 : ℝ) / 2500000000000000000000 * s ^ 6 + (3187740555045047 : ℝ)
    / 3500000000000000000 * s ^ 7

private theorem fmSLPairH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH0B3Low s ≤ fmSLPairH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH0B3Exact s - fmSLPairH0B3Low s =
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * fsGapHi * s
      + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (3556846467190407523377527 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (30532606487696672347 : ℝ) / 2250000000000000000 * fsGapLo * s ^ 4 + (2596544224800899 : ℝ)
      / 750000000000000 * fsGapLo * s ^ 5 + (35804041543 : ℝ) / 75000000000 * fsGapLo * s ^ 6
      + (394131 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH0B3Exact fmSLPairH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * fsGapHi * s
      + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (3556846467190407523377527 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (30532606487696672347 : ℝ) / 2250000000000000000 * fsGapLo * s ^ 4 + (2596544224800899 : ℝ)
      / 750000000000000 * fsGapLo * s ^ 5 + (35804041543 : ℝ) / 75000000000 * fsGapLo * s ^ 6
      + (394131 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH0B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH0B3Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 58593750000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (156104116170694557871786618052437177151225939419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (993411521983303595597321813998966665318317028257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (60231879244497077677348562320403798039713425491 : ℝ)
      / 27343750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (88293890916271020761401607011902445062380155491 : ℝ)
      / 27343750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (3286303670980328194187848804321419382873072158257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (484056625592085704571227468257476019234159596473 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (267692982794822273815126036864056423028862229917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH0B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH0B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH0B3Low s =
      (267692982794822273815126036864056423028862229917 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (21084050139374940149609992663798345174977841 : ℝ)
      / 61523437500000000000000000000000000000000 * (s - (1 : ℝ))
      + (4453418263178360274820597710446535320327 : ℝ) / 28125000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (41142409000564950400317188321865899 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (391788078964053916199453274413 : ℝ) / 75000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (35524600766127028248317063 : ℝ) / 75000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (69849580217541952897 : ℝ) / 2500000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (3187740555045047 : ℝ) / 3500000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH0B3Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH0B3_iv0 hs h0
  exact fmSLPairH0B3_tail h0.le

private theorem fmSLPairH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH0B3 s := by
  rw [fmSLPairH0B3_eq]
  exact le_trans (fmSLPairH0B3_low_nonneg hs) (fmSLPairH0B3_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 0. -/
private def fmSLPairH1B0 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB0 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) M

private def fmSLPairH1B0Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 2343750000000000000000000000000000
    + (-4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((1851527141434456370887316729336471 : ℝ) / 2460937500000000000000000000000
    + (-46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * Real.sqrt 2) * s
    + ((-1416078727538314548647846772713 : ℝ) / 562500000000000000000000000
    + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1201607552699806015011259 : ℝ) / 2812500000000000000000 + (3556846467190407523377527 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-7974095281101337449 : ℝ) / 500000000000000000 + (30532606487696672347 : ℝ)
    / 2250000000000000000 * Real.sqrt 2) * s ^ 4 + ((-857051615559883 : ℝ) / 187500000000000
    + (2596544224800899 : ℝ) / 750000000000000 * Real.sqrt 2) * s ^ 5
    + ((-32678156543 : ℝ) / 50000000000 + (35804041543 : ℝ) / 75000000000 * Real.sqrt 2) * s ^ 6
    + ((-131377 : ℝ) / 8750000 + (394131 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH1B0_eq (s : ℝ) : fmSLPairH1B0 s = fmSLPairH1B0Exact s := by
  simp only [fmSLPairH1B0, fmSLPairH1B0Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH1B0Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 58593750000000000000000000000000000000000000
    + (1800125491322107432156832188861039613308679 : ℝ) / 15380859375000000000000000000000000000000
    * s + (2127292698375180303184508217485842895327 : ℝ) / 28125000000000000000000000000000000000
    * s ^ 2 + (22371030236927148868274551307085899 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (243206580815028868511517959413 : ℝ) / 75000000000000000000000000000 * s ^ 4
    + (24386159576739747876857063 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (53910877442316717897 : ℝ) / 2500000000000000000000 * s ^ 6 + (3187740555045047 : ℝ)
    / 3500000000000000000 * s ^ 7

private theorem fmSLPairH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH1B0Low s ≤ fmSLPairH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH1B0Exact s - fmSLPairH1B0Low s =
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * fsGapHi * s
      + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (3556846467190407523377527 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (30532606487696672347 : ℝ) / 2250000000000000000 * fsGapLo * s ^ 4 + (2596544224800899 : ℝ)
      / 750000000000000 * fsGapLo * s ^ 5 + (35804041543 : ℝ) / 75000000000 * fsGapLo * s ^ 6
      + (394131 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH1B0Exact fmSLPairH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (46065268606239564899761309507253 : ℝ) / 102539062500000000000000000000 * fsGapHi * s
      + (171900555465068544998519910857 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (3556846467190407523377527 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (30532606487696672347 : ℝ) / 2250000000000000000 * fsGapLo * s ^ 4 + (2596544224800899 : ℝ)
      / 750000000000000 * fsGapLo * s ^ 5 + (35804041543 : ℝ) / 75000000000 * fsGapLo * s ^ 6
      + (394131 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH1B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH1B0Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 58593750000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (156104116170694557871786618052437177151225939419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (993411521983303595597321813998966665318317028257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (60231879244497077677348562320403798039713425491 : ℝ)
      / 27343750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (88293890916271020761401607011902445062380155491 : ℝ)
      / 27343750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (3286303670980328194187848804321419382873072158257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (484056625592085704571227468257476019234159596473 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (267692982794822273815126036864056423028862229917 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH1B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH1B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH1B0Low s =
      (267692982794822273815126036864056423028862229917 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (21084050139374940149609992663798345174977841 : ℝ)
      / 61523437500000000000000000000000000000000 * (s - (1 : ℝ))
      + (4453418263178360274820597710446535320327 : ℝ) / 28125000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (41142409000564950400317188321865899 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (391788078964053916199453274413 : ℝ) / 75000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (35524600766127028248317063 : ℝ) / 75000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (69849580217541952897 : ℝ) / 2500000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (3187740555045047 : ℝ) / 3500000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH1B0Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH1B0_iv0 hs h0
  exact fmSLPairH1B0_tail h0.le

private theorem fmSLPairH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B0 s := by
  rw [fmSLPairH1B0_eq]
  exact le_trans (fmSLPairH1B0_low_nonneg hs) (fmSLPairH1B0_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 1. -/
private def fmSLPairH1B1 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB1 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) M U

private def fmSLPairH1B1Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 781250000000000000000000000000000
    + (-14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((1494915133738693530493736144279173 : ℝ) / 410156250000000000000000000000
    + (-327428020999473329045444067525887 : ℝ) / 136718750000000000000000000000 * Real.sqrt 2) * s
    + ((-212221090832057346883270304707 : ℝ) / 46875000000000000000000000
    + (78219021140514448309207439069 : ℝ) / 23437500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-815561448807800773991191 : ℝ) / 1406250000000000000000 + (1273924470143909284224599 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-40399344998238886749 : ℝ) / 500000000000000000 + (48618021580051326749 : ℝ)
    / 750000000000000000 * Real.sqrt 2) * s ^ 4 + ((-5987146315483309 : ℝ) / 187500000000000
    + (5851663892398309 : ℝ) / 250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-78584837047 : ℝ) / 25000000000 + (85544277047 : ℝ) / 37500000000 * Real.sqrt 2) * s ^ 6
    + ((-240973 : ℝ) / 4375000 + (722919 : ℝ) / 17500000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH1B1_eq (s : ℝ) : fmSLPairH1B1 s = fmSLPairH1B1Exact s := by
  simp only [fmSLPairH1B1, fmSLPairH1B1Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH1B1Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 19531250000000000000000000000000000000000000
    + (5287784486829882808713500267235360929100341 : ℝ) / 20507812500000000000000000000000000000000
    * s + (450785511619260483618432332357520623353 : ℝ) / 2343750000000000000000000000000000000
    * s ^ 2 + (17047836549693110741900499497473963 : ℝ) / 281250000000000000000000000000000 * s ^ 3
    + (271908266558253093521605361171 : ℝ) / 25000000000000000000000000000 * s ^ 4
    + (87792205524830280156209699 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (103354040416803130713 : ℝ) / 1250000000000000000000 * s ^ 6 + (5846985429495803 : ℝ)
    / 1750000000000000000 * s ^ 7

private theorem fmSLPairH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH1B1Low s ≤ fmSLPairH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH1B1Exact s - fmSLPairH1B1Low s =
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (327428020999473329045444067525887 : ℝ) / 136718750000000000000000000000 * fsGapHi * s
      + (78219021140514448309207439069 : ℝ) / 23437500000000000000000000 * fsGapLo * s ^ 2
      + (1273924470143909284224599 : ℝ) / 2812500000000000000000 * fsGapLo * s ^ 3
      + (48618021580051326749 : ℝ) / 750000000000000000 * fsGapLo * s ^ 4 + (5851663892398309 : ℝ)
      / 250000000000000 * fsGapLo * s ^ 5 + (85544277047 : ℝ) / 37500000000 * fsGapLo * s ^ 6
      + (722919 : ℝ) / 17500000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH1B1Exact fmSLPairH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (327428020999473329045444067525887 : ℝ) / 136718750000000000000000000000 * fsGapHi * s
      + (78219021140514448309207439069 : ℝ) / 23437500000000000000000000 * fsGapLo * s ^ 2
      + (1273924470143909284224599 : ℝ) / 2812500000000000000000 * fsGapLo * s ^ 3
      + (48618021580051326749 : ℝ) / 750000000000000000 * fsGapLo * s ^ 4 + (5851663892398309 : ℝ)
      / 250000000000000 * fsGapLo * s ^ 5 + (85544277047 : ℝ) / 37500000000 * fsGapLo * s ^ 6
      + (722919 : ℝ) / 17500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH1B1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH1B1Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 19531250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (117849766601523619473510048288261226668538439419 : ℝ)
      / 410156250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (749703833547734411576565819061471444838410778257 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (1239662688805250021264990088481015036382981238257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1841019319557031963274319192957731203514326698257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (2574523890405891232877026946891369976357447158257 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3464665129335034751005944620413520916287342618257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (648626099675787237238263864989859909418430439751 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH1B1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH1B1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH1B1Low s =
      (648626099675787237238263864989859909418430439751 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (5976208713308199498121680191752769164675947 : ℝ) / 6835937500000000000000000000000000000000
      * (s - (1 : ℝ)) + (353478722793014079110447163796852399451 : ℝ)
      / 781250000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (33073898726912163436314104462668963 : ℝ) / 281250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 3 + (1356474941818277203487564578513 : ℝ) / 75000000000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (130261946961425629912889699 : ℝ) / 75000000000000000000000000
      * (s - (1 : ℝ)) ^ 5 + (132588967564282145713 : ℝ) / 1250000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (5846985429495803 : ℝ) / 1750000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH1B1Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH1B1_iv0 hs h0
  exact fmSLPairH1B1_tail h0.le

private theorem fmSLPairH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B1 s := by
  rw [fmSLPairH1B1_eq]
  exact le_trans (fmSLPairH1B1_low_nonneg hs) (fmSLPairH1B1_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 2. -/
private def fmSLPairH1B2 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB2 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) M U

private def fmSLPairH1B2Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 781250000000000000000000000000000
    + (-14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((4128133393520317751087627847780221 : ℝ) / 820312500000000000000000000000
    + (-235297483786994199245921448511381 : ℝ) / 68359375000000000000000000000 * Real.sqrt 2) * s
    + ((-212490924078676033004563554981 : ℝ) / 62500000000000000000000000
    + (234538130515044118593224779981 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-2709672020203364284582237 : ℝ) / 2812500000000000000000 + (8054903339012330551734211 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-60466529992482903797 : ℝ) / 187500000000000000 + (66041590019674301297 : ℝ)
    / 281250000000000000 * Real.sqrt 2) * s ^ 4 + ((-385012459658557 : ℝ) / 5859375000000
    + (4429810825395809 : ℝ) / 93750000000000 * Real.sqrt 2) * s ^ 5
    + ((-57016273721 : ℝ) / 12500000000 + (61558318721 : ℝ) / 18750000000 * Real.sqrt 2) * s ^ 6
    + ((-114239 : ℝ) / 2187500 + (342717 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH1B2_eq (s : ℝ) : fmSLPairH1B2 s = fmSLPairH1B2Exact s := by
  simp only [fmSLPairH1B2, fmSLPairH1B2Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH1B2Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 19531250000000000000000000000000000000000000
    + (1687533504185667944399835889513281702482983 : ℝ) / 10253906250000000000000000000000000000000
    * s + (431687298308883210886527885719649030499 : ℝ) / 3125000000000000000000000000000000000
    * s ^ 2 + (55266546479717864859507811971124007 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (89903909919275877629036046463 : ℝ) / 9375000000000000000000000000 * s ^ 4
    + (10449919347128511115810733 : ℝ) / 9375000000000000000000000 * s ^ 5
    + (51073287681109070959 : ℝ) / 625000000000000000000 * s ^ 6 + (2771902945475929 : ℝ)
    / 875000000000000000 * s ^ 7

private theorem fmSLPairH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH1B2Low s ≤ fmSLPairH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH1B2Exact s - fmSLPairH1B2Low s =
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (235297483786994199245921448511381 : ℝ) / 68359375000000000000000000000 * fsGapHi * s
      + (234538130515044118593224779981 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (8054903339012330551734211 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (66041590019674301297 : ℝ) / 281250000000000000 * fsGapLo * s ^ 4 + (4429810825395809 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (61558318721 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (342717 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH1B2Exact fmSLPairH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14033659567301492095749910882263948417 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (235297483786994199245921448511381 : ℝ) / 68359375000000000000000000000 * fsGapHi * s
      + (234538130515044118593224779981 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (8054903339012330551734211 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (66041590019674301297 : ℝ) / 281250000000000000 * fsGapLo * s ^ 4 + (4429810825395809 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (61558318721 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (342717 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH1B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH1B2Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 19531250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (79595417032352681075233478524085276185850939419 : ℝ)
      / 410156250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (165983076500793039327512509104851189369501509419 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (825860722853179397106248737926238619443699988257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1236970265827278155322613597495648109094389198257 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (582848184903104177168830183966507637863940719419 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2381225181897296584526584213621757659467248868257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (451387743837703151607108127688878674750274189751 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH1B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH1B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH1B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH1B2Low s =
      (451387743837703151607108127688878674750274189751 : ℝ)
      / 1230468750000000000000000000000000000000000000
      + (12974817082777091278719544670006551063077841 : ℝ)
      / 20507812500000000000000000000000000000000 * (s - (1 : ℝ))
      + (3332763377797518256070377565215047266497 : ℝ) / 9375000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (112923700446590842819941993873364007 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (154684459987721447548864711463 : ℝ) / 9375000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (15670193401160411527120733 : ℝ) / 9375000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (64932802408488715959 : ℝ) / 625000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (2771902945475929 : ℝ) / 875000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH1B2Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH1B2_iv0 hs h0
  exact fmSLPairH1B2_tail h0.le

private theorem fmSLPairH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B2 s := by
  rw [fmSLPairH1B2_eq]
  exact le_trans (fmSLPairH1B2_low_nonneg hs) (fmSLPairH1B2_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 3. -/
private def fmSLPairH1B3 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB3 (fmPair_c0 X 1) (fmPair_c1 X 1) (fmPair_c2 X 1) (fmPair_c3 X 1) M U

private def fmSLPairH1B3Exact (s : ℝ) : ℝ :=
  ((39696474285072592609500804751508205251 : ℝ) / 2343750000000000000000000000000000
    + (-4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * Real.sqrt
    2) + ((329152282472703027574236462937631 : ℝ) / 153808593750000000000000000000
    + (-613761914148503467938241726519637 : ℝ) / 410156250000000000000000000000 * Real.sqrt 2) * s
    + ((-390921977130855341544837555529 : ℝ) / 281250000000000000000000000
    + (46781300709027435177457467281 : ℝ) / 46875000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-343353523754381250268519 : ℝ) / 468750000000000000000 + (2942701441215175469106671 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-83908924185500145619 : ℝ) / 375000000000000000 + (89450426402121775619 : ℝ)
    / 562500000000000000 * Real.sqrt 2) * s ^ 4 + ((-1539841536848537 : ℝ) / 46875000000000
    + (1454996689118537 : ℝ) / 62500000000000 * Real.sqrt 2) * s ^ 5
    + ((-31409653123 : ℝ) / 18750000000 + (33347563123 : ℝ) / 28125000000 * Real.sqrt 2) * s ^ 6
    + ((-4777 : ℝ) / 3281250 + (4777 : ℝ) / 4375000 * Real.sqrt 2) * s ^ 7

private theorem fmSLPairH1B3_eq (s : ℝ) : fmSLPairH1B3 s = fmSLPairH1B3Exact s := by
  simp only [fmSLPairH1B3, fmSLPairH1B3Exact, fmPair_c0, fmPair_c1, fmPair_c2, fmPair_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLPairH1B3Low (s : ℝ) : ℝ :=
  (82272631734190226525442469003768762493412377 : ℝ) / 58593750000000000000000000000000000000000000
    + (1462349529912788968885843290817765880831591 : ℝ) / 61523437500000000000000000000000000000000
    * s + (301526121862001698871035600336218344791 : ℝ) / 14062500000000000000000000000000000000
    * s ^ 2 + (1378866770655714621591769214719009 : ℝ) / 187500000000000000000000000000000 * s ^ 3
    + (7095776660110222179953353967 : ℝ) / 6250000000000000000000000000 * s ^ 4
    + (1366200547049687791795807 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (1536545201209082717 : ℝ) / 937500000000000000000 * s ^ 6 + (115909456232447 : ℝ)
    / 1312500000000000000 * s ^ 7

private theorem fmSLPairH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLPairH1B3Low s ≤ fmSLPairH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLPairH1B3Exact s - fmSLPairH1B3Low s =
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (613761914148503467938241726519637 : ℝ) / 410156250000000000000000000000 * fsGapHi * s
      + (46781300709027435177457467281 : ℝ) / 46875000000000000000000000 * fsGapLo * s ^ 2
      + (2942701441215175469106671 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (89450426402121775619 : ℝ) / 562500000000000000 * fsGapLo * s ^ 4 + (1454996689118537 : ℝ)
      / 62500000000000 * fsGapLo * s ^ 5 + (33347563123 : ℝ) / 28125000000 * fsGapLo * s ^ 6
      + (4777 : ℝ) / 4375000 * fsGapLo * s ^ 7 := by
    unfold fmSLPairH1B3Exact fmSLPairH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4677886522433830698583303627421316139 : ℝ) / 390625000000000000000000000000000 * fsGapHi
      + (613761914148503467938241726519637 : ℝ) / 410156250000000000000000000000 * fsGapHi * s
      + (46781300709027435177457467281 : ℝ) / 46875000000000000000000000 * fsGapLo * s ^ 2
      + (2942701441215175469106671 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (89450426402121775619 : ℝ) / 562500000000000000 * fsGapLo * s ^ 4 + (1454996689118537 : ℝ)
      / 62500000000000 * fsGapLo * s ^ 5 + (33347563123 : ℝ) / 28125000000 * fsGapLo * s ^ 6
      + (4777 : ℝ) / 4375000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLPairH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLPairH1B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLPairH1B3Low s =
      (82272631734190226525442469003768762493412377 : ℝ)
      / 58593750000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (41341067463181742676956908759909325703163439419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (238147709847237714815236938758213035128598278257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (128028346959104075524445452516357765418139579419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (189367557335733719874231187957538911141483899419 : ℝ)
      / 246093750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (797395925293212566037176728720878194576197158257 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (360061225126053350057177466730664800882385039419 : ℝ)
      / 1230468750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (7543980892397576731478470784786132040078442213 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLPairH1B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLPairH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLPairH1B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLPairH1B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLPairH1B3Low s =
      (7543980892397576731478470784786132040078442213 : ℝ)
      / 136718750000000000000000000000000000000000000
      + (5760478554749699201298309635543075882127841 : ℝ)
      / 61523437500000000000000000000000000000000 * (s - (1 : ℝ))
      + (718182436571822490783347504702495369791 : ℝ) / 14062500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (2373705752659908628233752390759009 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (9545750334686017937979698967 : ℝ)
      / 6250000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (1585358808064511817835807 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (705364160790439239 : ℝ)
      / 312500000000000000000 * (s - (1 : ℝ)) ^ 6 + (115909456232447 : ℝ) / 1312500000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLPairH1B3Low
    ring
  rw [key]
  positivity

private theorem fmSLPairH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLPairH1B3_iv0 hs h0
  exact fmSLPairH1B3_tail h0.le

private theorem fmSLPairH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLPairH1B3 s := by
  rw [fmSLPairH1B3_eq]
  exact le_trans (fmSLPairH1B3_low_nonneg hs) (fmSLPairH1B3_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fmSLTailH0B0 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L

private def fmSLTailH0B0Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 4687500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * Real.sqrt 2)
    + ((-31792582489202315638912039097 : ℝ) / 281250000000000000000000000
    + (134337334455850562826701798527621 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-428214919191577312559701719871 : ℝ) / 562500000000000000000000000
    + (4677827318787776981368429 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-178954902522165691271 : ℝ) / 562500000000000000 + (903615052462112621926483 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-110157965254395098753 : ℝ) / 2250000000000000000 + (12437857430441359 : ℝ)
    / 225000000000000 * Real.sqrt 2) * s ^ 4 + ((-20141185519 : ℝ) / 6250000000
    + (6852717375777337 : ℝ) / 1125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-2877312217 : ℝ) / 37500000000 + (1208543 : ℝ) / 3750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (172649 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem fmSLTailH0B0_eq (s : ℝ) : fmSLTailH0B0 s = fmSLTailH0B0Exact s := by
  simp only [fmSLTailH0B0, fmSLTailH0B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH0B0Low (s : ℝ) : ℝ :=
  (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
    - (1260048806577452741385155637790244067839689 : ℝ) / 35156250000000000000000000000000000000000
    * s - (194885154717697853635990330387958327 : ℝ) / 1125000000000000000000000000000000 * s ^ 2
    + (25461593661748236611237748702573413 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (657399013951513891747406083 : ℝ) / 22500000000000000000000000 * s ^ 4
    + (202193081949762190222733623 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (142140667960732691 : ℝ) / 375000000000000000 * s ^ 6 + (1162678844426753 : ℝ)
    / 125000000000000000 * s ^ 7

private theorem fmSLTailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH0B0Low s ≤ fmSLTailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH0B0Exact s - fmSLTailH0B0Low s =
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (134337334455850562826701798527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (4677827318787776981368429 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 2
      + (903615052462112621926483 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (12437857430441359 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (6852717375777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (1208543 : ℝ) / 3750000 * fsGapLo * s ^ 6
      + (172649 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH0B0Exact fmSLTailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (134337334455850562826701798527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (4677827318787776981368429 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 2
      + (903615052462112621926483 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (12437857430441359 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (6852717375777337 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (1208543 : ℝ) / 3750000 * fsGapLo * s ^ 6
      + (172649 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmSLTailH0B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmSLTailH0B0Low s =
      (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (14198495988457681784367751888289863569046151 : ℝ)
      / 4394531250000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (30884296654380741467201632019372047037506949 : ℝ)
      / 3515625000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (2373894667353522873207346908105328112666957 : ℝ) / 195312500000000000000000000000000000000
      * s ^ 3 * ((2 : ℝ) - s) ^ 4 + (32842850095439745599309039419051272497665537 : ℝ)
      / 3515625000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (10029962372842621405699280312243942423684693 : ℝ)
      / 2197265625000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (3718622598677093021680762474639773694387351 : ℝ) / 1953125000000000000000000000000000000000
      * s ^ 6 * ((2 : ℝ) - s) + (108149951216600888331003804720536441558169 : ℝ)
      / 195312500000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH0B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmSLTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH0B0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmSLTailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmSLTailH0B0Low s =
      (108149951216600888331003804720536441558169 : ℝ) / 195312500000000000000000000000000000000
      + (3851873986484969161489503855797777214684479 : ℝ) / 3906250000000000000000000000000000000000
      * (s - (2 : ℝ)) + (1341399783256858032326884156627482151 : ℝ)
      / 1125000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (201713439859710316125826843167524471 : ℝ) / 375000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (2440862924067833071883807821 : ℝ) / 22500000000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (402061390382195595022733623 : ℝ) / 37500000000000000000000000
      * (s - (2 : ℝ)) ^ 5 + (190973179426656317 : ℝ) / 375000000000000000 * (s - (2 : ℝ)) ^ 6
      + (1162678844426753 : ℝ) / 125000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmSLTailH0B0Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmSLTailH0B0_iv0 hs h0
  exact fmSLTailH0B0_tail h0.le

private theorem fmSLTailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B0 s := by
  rw [fmSLTailH0B0_eq]
  exact le_trans (fmSLTailH0B0_low_nonneg hs) (fmSLTailH0B0_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fmSLTailH0B1 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmSLTailH0B1Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 1562500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * Real.sqrt 2)
    + ((-4504039375793820396003634679 : ℝ) / 31250000000000000000000000
    + (150998468113044491612303048527621 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-427475124058076892312464654159 : ℝ) / 281250000000000000000000000
    + (1181270634125793331231039 : ℝ) / 1406250000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-159407911036190165171 : ℝ) / 281250000000000000 + (2243248374283712102193941 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-169541199675927706537 : ℝ) / 2250000000000000000 + (16838686977381539 : ℝ)
    / 225000000000000 * Real.sqrt 2) * s ^ 4 + ((-25643528247 : ℝ) / 6250000000
    + (7265946728376401 : ℝ) / 1125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-472544211 : ℝ) / 6250000000 + (229211 : ℝ) / 937500 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (38491 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem fmSLTailH0B1_eq (s : ℝ) : fmSLTailH0B1 s = fmSLTailH0B1Exact s := by
  simp only [fmSLTailH0B1, fmSLTailH0B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH0B1Low (s : ℝ) : ℝ :=
  (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
    + (453871656609398652163072708830989894053437 : ℝ) / 3906250000000000000000000000000000000000
    * s - (46680666868027738389968622908859757 : ℝ) / 140625000000000000000000000000000 * s ^ 2
    - (1572594604732371430882520576039983 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (685937952832330323016308743 : ℝ) / 22500000000000000000000000 * s ^ 4
    + (188658844075594560814987679 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (8442389106479669 : ℝ) / 31250000000000000 * s ^ 6 + (259211877281827 : ℝ) / 62500000000000000
    * s ^ 7

private theorem fmSLTailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH0B1Low s ≤ fmSLTailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH0B1Exact s - fmSLTailH0B1Low s =
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (150998468113044491612303048527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (1181270634125793331231039 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 2
      + (2243248374283712102193941 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (16838686977381539 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (7265946728376401 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (229211 : ℝ) / 937500 * fsGapLo * s ^ 6 + (38491 : ℝ)
      / 13125000 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH0B1Exact fmSLTailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (150998468113044491612303048527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (1181270634125793331231039 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 2
      + (2243248374283712102193941 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (16838686977381539 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (7265946728376401 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (229211 : ℝ) / 937500 * fsGapLo * s ^ 6 + (38491 : ℝ)
      / 13125000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmSLTailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmSLTailH0B1Low s =
      (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (4951303977519697986278781776453555668848717 : ℝ)
      / 488281250000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (104731006173313455386305416708198172175020847 : ℝ)
      / 3515625000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (81498834922713907739221507614026972260757839 : ℝ)
      / 1757812500000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (145221137012269504245834751924196977617996611 : ℝ)
      / 3515625000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (47068662266381436672611222756234020161679079 : ℝ)
      / 2197265625000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (112083270524643841469131546234033173810958477 : ℝ)
      / 17578125000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1694902728570173564220117147823176265820563 : ℝ) / 1757812500000000000000000000000000000000
      * s ^ 7 := by
    unfold fmSLTailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmSLTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH0B1_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmSLTailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmSLTailH0B1Low s =
      (1694902728570173564220117147823176265820563 : ℝ) / 1757812500000000000000000000000000000000
      + (2186640158422769342092218037863054932160311 : ℝ)
      / 11718750000000000000000000000000000000000 * (s - (2 : ℝ))
      + (239916991931699572209300422754160537 : ℝ) / 281250000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (30492312321694698273485759491551113 : ℝ)
      / 62500000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (2208730783915827550306234817 : ℝ)
      / 22500000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (323293525823905875214987679 : ℝ)
      / 37500000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (5128436123726229 : ℝ) / 15625000000000000
      * (s - (2 : ℝ)) ^ 6 + (259211877281827 : ℝ) / 62500000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmSLTailH0B1Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmSLTailH0B1_iv0 hs h0
  exact fmSLTailH0B1_tail h0.le

private theorem fmSLTailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B1 s := by
  rw [fmSLTailH0B1_eq]
  exact le_trans (fmSLTailH0B1_low_nonneg hs) (fmSLTailH0B1_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fmSLTailH0B2 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmSLTailH0B2Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 1562500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * Real.sqrt 2)
    + ((4768346234439393262890231023 : ℝ) / 93750000000000000000000000
    + (167659601770238420397904298527621 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-175087644993006893942251152341 : ℝ) / 187500000000000000000000000
    + (2081662983344824251863779 : ℝ) / 3750000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-11517108491161656629 : ℝ) / 37500000000000000 + (787676928851899870479139 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-3136331541015018019 : ℝ) / 93750000000000000 + (574135942373107 : ℝ) / 18750000000000
    * Real.sqrt 2) * s ^ 4 + ((-2086028603 : ℝ) / 1562500000 + (28775347706443 : ℝ) / 15625000000000
    * Real.sqrt 2) * s ^ 5 + ((-66839597 : ℝ) / 4687500000 + (2863 : ℝ) / 78125 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (43 : ℝ) / 1093750 * Real.sqrt 2) * s ^ 7

private theorem fmSLTailH0B2_eq (s : ℝ) : fmSLTailH0B2 s = fmSLTailH0B2Exact s := by
  simp only [fmSLTailH0B2, fmSLTailH0B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH0B2Low (s : ℝ) : ℝ :=
  (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
    + (3983278746233844654363591890776183432160311 : ℝ) / 11718750000000000000000000000000000000000
    * s - (55783687653029199551517803525960377 : ℝ) / 375000000000000000000000000000000 * s ^ 2
    - (3776745356785931292715523603960057 : ℝ) / 375000000000000000000000000000000 * s ^ 3
    + (18468452814512507835518359 : ℝ) / 1875000000000000000000000 * s ^ 4
    + (1983420095836416403134991 : ℝ) / 1562500000000000000000000 * s ^ 5 + (880470043719593 : ℝ)
    / 23437500000000000 * s ^ 6 + (868731188313 : ℝ) / 15625000000000000 * s ^ 7

private theorem fmSLTailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH0B2Low s ≤ fmSLTailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH0B2Exact s - fmSLTailH0B2Low s =
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (167659601770238420397904298527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (2081662983344824251863779 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 2
      + (787676928851899870479139 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (574135942373107 : ℝ) / 18750000000000 * fsGapLo * s ^ 4 + (28775347706443 : ℝ)
      / 15625000000000 * fsGapLo * s ^ 5 + (2863 : ℝ) / 78125 * fsGapLo * s ^ 6
      + (43 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH0B2Exact fmSLTailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (167659601770238420397904298527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (2081662983344824251863779 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 2
      + (787676928851899870479139 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (574135942373107 : ℝ) / 18750000000000 * fsGapLo * s ^ 4 + (28775347706443 : ℝ)
      / 15625000000000 * fsGapLo * s ^ 5 + (2863 : ℝ) / 78125 * fsGapLo * s ^ 6
      + (43 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fmSLTailH0B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fmSLTailH0B2Low s =
      (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (15509327876660506133304938770431470444046151 : ℝ)
      / 1464843750000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (38915058056062656518156035639426734412506949 : ℝ)
      / 1171875000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (11070494981145956764609864675467787275500871 : ℝ) / 195312500000000000000000000000000000000
      * s ^ 3 * ((2 : ℝ) - s) ^ 4 + (66821196781181440501454436542913379247665537 : ℝ)
      / 1171875000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (24902774250959594675811381349724571017434693 : ℝ) / 732421875000000000000000000000000000000
      * s ^ 5 * ((2 : ℝ) - s) ^ 2 + (65893306433723786898910790821764152624486159 : ℝ)
      / 5859375000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (316456687394356966093100011049096512174507 : ℝ) / 195312500000000000000000000000000000000
      * s ^ 7 := by
    unfold fmSLTailH0B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fmSLTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH0B2_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fmSLTailH0B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fmSLTailH0B2Low s =
      (316456687394356966093100011049096512174507 : ℝ) / 195312500000000000000000000000000000000
      + (562597919091175980640211498546114932160311 : ℝ) / 11718750000000000000000000000000000000000
      * (s - (2 : ℝ)) + (51681095420462794426869005250279281 : ℝ)
      / 375000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2
      + (47079291125556763514209764396039943 : ℝ) / 375000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 + (46524939542330867873138251 : ℝ) / 1875000000000000000000000
      * (s - (2 : ℝ)) ^ 4 + (2695093472793920003134991 : ℝ) / 1562500000000000000000000
      * (s - (2 : ℝ)) ^ 5 + (449356699337083 : ℝ) / 11718750000000000 * (s - (2 : ℝ)) ^ 6
      + (868731188313 : ℝ) / 15625000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fmSLTailH0B2Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fmSLTailH0B2_iv0 hs h0
  exact fmSLTailH0B2_tail h0.le

private theorem fmSLTailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B2 s := by
  rw [fmSLTailH0B2_eq]
  exact le_trans (fmSLTailH0B2_low_nonneg hs) (fmSLTailH0B2_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fmSLTailH0B3 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) L M

private def fmSLTailH0B3Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 4687500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * Real.sqrt 2)
    + ((23048810596260247713791366083 : ℝ) / 281250000000000000000000000
    + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-1026329229733793851682561131 : ℝ) / 5859375000000000000000000
    + (736325597907951543555727 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-798571865678061399 : ℝ) / 15625000000000000 + (18480639807275553034541 : ℝ)
    / 468750000000000000000 * Real.sqrt 2) * s ^ 3 + ((-302126299488369521 : ℝ) / 70312500000000000
    + (62436910096069 : ℝ) / 14062500000000 * Real.sqrt 2) * s ^ 4 + ((-255679879 : ℝ) / 2343750000
    + (834905008847 : ℝ) / 4394531250000 * Real.sqrt 2) * s ^ 5 + ((-430946 : ℝ) / 439453125
    + (2699 : ℝ) / 703125 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (572 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem fmSLTailH0B3_eq (s : ℝ) : fmSLTailH0B3 s = fmSLTailH0B3Exact s := by
  simp only [fmSLTailH0B3, fmSLTailH0B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH0B3Low (s : ℝ) : ℝ :=
  (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
    + (6604942522639493352237965655059397182160311 : ℝ) / 35156250000000000000000000000000000000000
    * s + (1868186211239409138200873717506433 : ℝ) / 187500000000000000000000000000000 * s ^ 2
    + (72613849546071604373003042260739 : ℝ) / 15625000000000000000000000000000 * s ^ 3
    + (2787386515266325522332353 : ℝ) / 1406250000000000000000000 * s ^ 4
    + (23377807122569074542913 : ℝ) / 146484375000000000000000 * s ^ 5 + (312744880483663 : ℝ)
    / 70312500000000000 * s ^ 6 + (963012092471 : ℝ) / 5859375000000000 * s ^ 7

private theorem fmSLTailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH0B3Low s ≤ fmSLTailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH0B3Exact s - fmSLTailH0B3Low s =
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (736325597907951543555727 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 2
      + (18480639807275553034541 : ℝ) / 468750000000000000000 * fsGapLo * s ^ 3
      + (62436910096069 : ℝ) / 14062500000000 * fsGapLo * s ^ 4 + (834905008847 : ℝ) / 4394531250000
      * fsGapLo * s ^ 5 + (2699 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH0B3Exact fmSLTailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (736325597907951543555727 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 2
      + (18480639807275553034541 : ℝ) / 468750000000000000000 * fsGapLo * s ^ 3
      + (62436910096069 : ℝ) / 14062500000000 * fsGapLo * s ^ 4 + (834905008847 : ℝ) / 4394531250000
      * fsGapLo * s ^ 5 + (2699 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLTailH0B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLTailH0B3Low s =
      (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (122713008043455853109950292036958793870208897 : ℝ)
      / 35156250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (5393113008512408730555242179140097629786217 : ℝ) / 488281250000000000000000000000000000000
      * s ^ 2 * ((1 : ℝ) - s) ^ 5 + (45435284745212653749935579512709125657343173 : ℝ)
      / 2343750000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (4779101576744945736965752796242374266389661 : ℝ) / 234375000000000000000000000000000000000
      * s ^ 4 * ((1 : ℝ) - s) ^ 3 + (150698711726447243113977956285811228723850141 : ℝ)
      / 11718750000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (39590775396027239944753997879441177929627613 : ℝ)
      / 8789062500000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (7926977529601060242870561250102333786936703 : ℝ)
      / 11718750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH0B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLTailH0B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLTailH0B3Low s =
      (7926977529601060242870561250102333786936703 : ℝ) / 11718750000000000000000000000000000000000
      + (8103426537513305321265794734384297807160311 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2341528959208472833214717346297679 : ℝ) / 62500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (668741641924953307967311126782217 : ℝ)
      / 46875000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (4011434022871496400392177 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (9264233159054045680971 : ℝ)
      / 48828125000000000000000 * (s - (1 : ℝ)) ^ 5 + (393637896251227 : ℝ) / 70312500000000000
      * (s - (1 : ℝ)) ^ 6 + (963012092471 : ℝ) / 5859375000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLTailH0B3Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLTailH0B3_iv0 hs h0
  exact fmSLTailH0B3_tail h0.le

private theorem fmSLTailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH0B3 s := by
  rw [fmSLTailH0B3_eq]
  exact le_trans (fmSLTailH0B3_low_nonneg hs) (fmSLTailH0B3_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fmSLTailH1B0 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB0 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M

private def fmSLTailH1B0Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 4687500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * Real.sqrt 2)
    + ((23048810596260247713791366083 : ℝ) / 281250000000000000000000000
    + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-1026329229733793851682561131 : ℝ) / 5859375000000000000000000
    + (736325597907951543555727 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-798571865678061399 : ℝ) / 15625000000000000 + (18480639807275553034541 : ℝ)
    / 468750000000000000000 * Real.sqrt 2) * s ^ 3 + ((-302126299488369521 : ℝ) / 70312500000000000
    + (62436910096069 : ℝ) / 14062500000000 * Real.sqrt 2) * s ^ 4 + ((-255679879 : ℝ) / 2343750000
    + (834905008847 : ℝ) / 4394531250000 * Real.sqrt 2) * s ^ 5 + ((-430946 : ℝ) / 439453125
    + (2699 : ℝ) / 703125 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (572 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem fmSLTailH1B0_eq (s : ℝ) : fmSLTailH1B0 s = fmSLTailH1B0Exact s := by
  simp only [fmSLTailH1B0, fmSLTailH1B0Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB0,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH1B0Low (s : ℝ) : ℝ :=
  (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
    + (6604942522639493352237965655059397182160311 : ℝ) / 35156250000000000000000000000000000000000
    * s + (1868186211239409138200873717506433 : ℝ) / 187500000000000000000000000000000 * s ^ 2
    + (72613849546071604373003042260739 : ℝ) / 15625000000000000000000000000000 * s ^ 3
    + (2787386515266325522332353 : ℝ) / 1406250000000000000000000 * s ^ 4
    + (23377807122569074542913 : ℝ) / 146484375000000000000000 * s ^ 5 + (312744880483663 : ℝ)
    / 70312500000000000 * s ^ 6 + (963012092471 : ℝ) / 5859375000000000 * s ^ 7

private theorem fmSLTailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH1B0Low s ≤ fmSLTailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH1B0Exact s - fmSLTailH1B0Low s =
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (736325597907951543555727 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 2
      + (18480639807275553034541 : ℝ) / 468750000000000000000 * fsGapLo * s ^ 3
      + (62436910096069 : ℝ) / 14062500000000 * fsGapLo * s ^ 4 + (834905008847 : ℝ) / 4394531250000
      * fsGapLo * s ^ 5 + (2699 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH1B0Exact fmSLTailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (184320735427432349183505548527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (736325597907951543555727 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 2
      + (18480639807275553034541 : ℝ) / 468750000000000000000 * fsGapLo * s ^ 3
      + (62436910096069 : ℝ) / 14062500000000 * fsGapLo * s ^ 4 + (834905008847 : ℝ) / 4394531250000
      * fsGapLo * s ^ 5 + (2699 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (572 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLTailH1B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLTailH1B0Low s =
      (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (122713008043455853109950292036958793870208897 : ℝ)
      / 35156250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (5393113008512408730555242179140097629786217 : ℝ) / 488281250000000000000000000000000000000
      * s ^ 2 * ((1 : ℝ) - s) ^ 5 + (45435284745212653749935579512709125657343173 : ℝ)
      / 2343750000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (4779101576744945736965752796242374266389661 : ℝ) / 234375000000000000000000000000000000000
      * s ^ 4 * ((1 : ℝ) - s) ^ 3 + (150698711726447243113977956285811228723850141 : ℝ)
      / 11718750000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (39590775396027239944753997879441177929627613 : ℝ)
      / 8789062500000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (7926977529601060242870561250102333786936703 : ℝ)
      / 11718750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH1B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLTailH1B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLTailH1B0Low s =
      (7926977529601060242870561250102333786936703 : ℝ) / 11718750000000000000000000000000000000000
      + (8103426537513305321265794734384297807160311 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2341528959208472833214717346297679 : ℝ) / 62500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (668741641924953307967311126782217 : ℝ)
      / 46875000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (4011434022871496400392177 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (9264233159054045680971 : ℝ)
      / 48828125000000000000000 * (s - (1 : ℝ)) ^ 5 + (393637896251227 : ℝ) / 70312500000000000
      * (s - (1 : ℝ)) ^ 6 + (963012092471 : ℝ) / 5859375000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLTailH1B0Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLTailH1B0_iv0 hs h0
  exact fmSLTailH1B0_tail h0.le

private theorem fmSLTailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B0 s := by
  rw [fmSLTailH1B0_eq]
  exact le_trans (fmSLTailH1B0_low_nonneg hs) (fmSLTailH1B0_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fmSLTailH1B1 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB1 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmSLTailH1B1Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 1562500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * Real.sqrt 2)
    + ((13776424986027034054897500381 : ℝ) / 31250000000000000000000000
    + (200981869084626277969106798527621 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-21967567115881525580800584811 : ℝ) / 187500000000000000000000000
    + (287879802762327307453043 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((88368126987862417 : ℝ) / 187500000000000000 + (99393781897326675178829 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((239773715036020617 : ℝ) / 31250000000000000
    + (-14928132320911 : ℝ) / 3750000000000 * Real.sqrt 2) * s ^ 4 + ((1063309087 : ℝ) / 1562500000
    + (-32892122553121 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5 + ((13086351 : ℝ) / 1562500000
    + (-3191 : ℝ) / 234375 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (2159 : ℝ) / 3281250 * Real.sqrt
    2) * s ^ 7

private theorem fmSLTailH1B1_eq (s : ℝ) : fmSLTailH1B1 s = fmSLTailH1B1Exact s := by
  simp only [fmSLTailH1B1, fmSLTailH1B1Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB1,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH1B1Low (s : ℝ) : ℝ :=
  (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
    + (3075535433015047350037446473114203644053437 : ℝ) / 3906250000000000000000000000000000000000
    * s + (78201922187902109209928288136037573 : ℝ) / 375000000000000000000000000000000 * s ^ 2
    + (14233139691420242322427961689506473 : ℝ) / 375000000000000000000000000000000 * s ^ 3
    + (383063930754345568153591 : ℝ) / 187500000000000000000000 * s ^ 4
    - (730860660004439509859399 : ℝ) / 2343750000000000000000000 * s ^ 5 - (127490141377729 : ℝ)
    / 11718750000000000 * s ^ 6 + (14539462291223 : ℝ) / 15625000000000000 * s ^ 7

private theorem fmSLTailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH1B1Low s ≤ fmSLTailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH1B1Exact s - fmSLTailH1B1Low s =
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (200981869084626277969106798527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (287879802762327307453043 : ℝ) / 1250000000000000000000 * fsGapLo * s ^ 2
      + (99393781897326675178829 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (14928132320911 : ℝ) / 3750000000000 * fsGapHi * s ^ 4 + (32892122553121 : ℝ)
      / 46875000000000 * fsGapHi * s ^ 5 + (3191 : ℝ) / 234375 * fsGapHi * s ^ 6
      + (2159 : ℝ) / 3281250 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH1B1Exact fmSLTailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (200981869084626277969106798527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (287879802762327307453043 : ℝ) / 1250000000000000000000 * fsGapLo * s ^ 2
      + (99393781897326675178829 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (14928132320911 : ℝ) / 3750000000000 * fsGapHi * s ^ 4 + (32892122553121 : ℝ)
      / 46875000000000 * fsGapHi * s ^ 5 + (3191 : ℝ) / 234375 * fsGapHi * s ^ 6
      + (2159 : ℝ) / 3281250 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (16 : ℝ)) :
    0 ≤ fmSLTailH1B1Low s := by
  have hz : 0 ≤ (16 : ℝ) - s := by linarith
  have key : (268435456 : ℝ) * fmSLTailH1B1Low s =
      (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
      * ((16 : ℝ) - s) ^ 7 + (43955627717589772093251626181896861933768927 : ℝ)
      / 1953125000000000000000000000000000000000 * s * ((16 : ℝ) - s) ^ 6
      + (929846889386999794881673934245444711775767807 : ℝ)
      / 5859375000000000000000000000000000000000 * s ^ 2 * ((16 : ℝ) - s) ^ 5
      + (774484460739279127648343371425005507115871757 : ℝ)
      / 1171875000000000000000000000000000000000 * s ^ 3 * ((16 : ℝ) - s) ^ 4
      + (372912110014153190157179968360189049954630849 : ℝ)
      / 234375000000000000000000000000000000000 * s ^ 4 * ((16 : ℝ) - s) ^ 3
      + (10312594805180760267869358223545950958891310199 : ℝ)
      / 5859375000000000000000000000000000000000 * s ^ 5 * ((16 : ℝ) - s) ^ 2
      + (3160918573424474059076389685433803571087719221 : ℝ)
      / 5859375000000000000000000000000000000000 * s ^ 6 * ((16 : ℝ) - s)
      + (568567850689084319344569464208869694077857387 : ℝ)
      / 5859375000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH1B1Low
    ring
  have hprod : 0 ≤ (268435456 : ℝ) * fmSLTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH1B1_tail {s : ℝ} (hS : (16 : ℝ) ≤ s) : 0 ≤ fmSLTailH1B1Low s := by
  have hy : 0 ≤ s - (16 : ℝ) := by linarith
  have key : fmSLTailH1B1Low s =
      (568567850689084319344569464208869694077857387 : ℝ) / 5859375000000000000000000000000000000000
      + (34127349224963174013983190167845178644053437 : ℝ)
      / 3906250000000000000000000000000000000000 * (s - (16 : ℝ))
      + (821752057276171654911744714832348277 : ℝ) / 375000000000000000000000000000000
      * (s - (16 : ℝ)) ^ 2 + (230097928879700185567677779289506473 : ℝ)
      / 375000000000000000000000000000000 * (s - (16 : ℝ)) ^ 3 + (64425445946575071525267187 : ℝ)
      / 937500000000000000000000 * (s - (16 : ℝ)) ^ 4 + (8545951017185390890140601 : ℝ)
      / 2343750000000000000000000 * (s - (16 : ℝ)) ^ 5 + (1093824691085003 : ℝ) / 11718750000000000
      * (s - (16 : ℝ)) ^ 6 + (14539462291223 : ℝ) / 15625000000000000 * (s - (16 : ℝ)) ^ 7 := by
    unfold fmSLTailH1B1Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B1Low s := by
  rcases le_or_gt s ((16 : ℝ)) with h0 | h0
  · exact fmSLTailH1B1_iv0 hs h0
  exact fmSLTailH1B1_tail h0.le

private theorem fmSLTailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B1 s := by
  rw [fmSLTailH1B1_eq]
  exact le_trans (fmSLTailH1B1_low_nonneg hs) (fmSLTailH1B1_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fmSLTailH1B2 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB2 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmSLTailH1B2Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 1562500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * Real.sqrt 2)
    + ((59609739319901956615593636203 : ℝ) / 93750000000000000000000000
    + (217643002741820206754708048527621 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((31885109573299212771887048431 : ℝ) / 281250000000000000000000000
    + (535505905664823168205103 : ℝ) / 2812500000000000000000 * Real.sqrt 2) * s ^ 2
    + ((2722764142439654303 : ℝ) / 56250000000000000 + (178398933419992516293011 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((15530129257980127223 : ℝ) / 2250000000000000000 + (1268048481917651 : ℝ) / 225000000000000
    * Real.sqrt 2) * s ^ 4 + ((-448826727 : ℝ) / 6250000000 + (1543474776098801 : ℝ)
    / 1125000000000000 * Real.sqrt 2) * s ^ 5 + ((-568843433 : ℝ) / 18750000000 + (134971 : ℝ)
    / 937500 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (54731 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem fmSLTailH1B2_eq (s : ℝ) : fmSLTailH1B2 s = fmSLTailH1B2Exact s := by
  simp only [fmSLTailH1B2, fmSLTailH1B2Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB2,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH1B2Low (s : ℝ) : ℝ :=
  (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
    + (11848270075450790747986713183625824682160311 : ℝ) / 11718750000000000000000000000000000000000
    * s + (107617081025341486362231891675277411 : ℝ) / 281250000000000000000000000000000 * s ^ 2
    + (52457060539886149414547935304359607 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (334630428666864447199239287 : ℝ) / 22500000000000000000000000 * s ^ 4
    + (70067138355830783109857279 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (16243564707664127 : ℝ) / 93750000000000000 * s ^ 6 + (368577726105107 : ℝ)
    / 62500000000000000 * s ^ 7

private theorem fmSLTailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH1B2Low s ≤ fmSLTailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH1B2Exact s - fmSLTailH1B2Low s =
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (217643002741820206754708048527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (535505905664823168205103 : ℝ) / 2812500000000000000000 * fsGapLo * s ^ 2
      + (178398933419992516293011 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (1268048481917651 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (1543474776098801 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (134971 : ℝ) / 937500 * fsGapLo * s ^ 6 + (54731 : ℝ)
      / 13125000 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH1B2Exact fmSLTailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 39062500000000000000000000000 * fsGapHi
      + (217643002741820206754708048527621 : ℝ) / 820312500000000000000000000000 * fsGapLo * s
      + (535505905664823168205103 : ℝ) / 2812500000000000000000 * fsGapLo * s ^ 2
      + (178398933419992516293011 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (1268048481917651 : ℝ) / 225000000000000 * fsGapLo * s ^ 4 + (1543474776098801 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (134971 : ℝ) / 937500 * fsGapLo * s ^ 6 + (54731 : ℝ)
      / 13125000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLTailH1B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLTailH1B2Low s =
      (2764477750495627613278864913854747540191633 : ℝ) / 1953125000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (127956335596267150505699039565525221370208897 : ℝ)
      / 11718750000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (158961698271703644634806345150221136355790359 : ℝ)
      / 4394531250000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (156355491875474152889326077816348261222029519 : ℝ)
      / 2343750000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (17337837758671554748333755643681097311668983 : ℝ) / 234375000000000000000000000000000000000
      * s ^ 4 * ((1 : ℝ) - s) ^ 3 + (1733971760143351503917470296390363297264651269 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (53639503837660980244094345760836568164002613 : ℝ)
      / 2929687500000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (11403439755102346071654971444577231286936703 : ℝ)
      / 3906250000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH1B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLTailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH1B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLTailH1B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLTailH1B2Low s =
      (11403439755102346071654971444577231286936703 : ℝ) / 3906250000000000000000000000000000000000
      + (24914219506505346528377017292775584369660311 : ℝ)
      / 11718750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (434841560737669342167472074163633643 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (98495503908590015545950455854359607 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (151988189007718000482202781 : ℝ)
      / 5625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (113695773003149036109857279 : ℝ)
      / 37500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (40227261663535501 : ℝ)
      / 187500000000000000 * (s - (1 : ℝ)) ^ 6 + (368577726105107 : ℝ) / 62500000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLTailH1B2Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLTailH1B2_iv0 hs h0
  exact fmSLTailH1B2_tail h0.le

private theorem fmSLTailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B2 s := by
  rw [fmSLTailH1B2_eq]
  exact le_trans (fmSLTailH1B2_low_nonneg hs) (fmSLTailH1B2_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fmSLTailH1B3 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB3 (fmTail_c0 X) (fmTail_c1 X) (fmTail_c2 X) (fmTail_c3 X) M U

private def fmSLTailH1B3Exact (s : ℝ) : ℝ :=
  ((3472064696942164680421427836536396139 : ℝ) / 4687500000000000000000000000000000
    + (-22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * Real.sqrt 2)
    + ((77890203681722811066494771263 : ℝ) / 281250000000000000000000000
    + (234304136399014135540309298527621 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((31145314439798792524649982719 : ℝ) / 562500000000000000000000000
    + (1023756593614249992854479 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((157404702121516361 : ℝ) / 37500000000000000 + (358308036522618279878519 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-5180938829041181873 : ℝ) / 2250000000000000000 + (334583156541883 : ℝ) / 45000000000000
    * Real.sqrt 2) * s ^ 4 + ((-9671752237 : ℝ) / 18750000000 + (1101761399638537 : ℝ)
    / 1125000000000000 * Real.sqrt 2) * s ^ 5 + ((-2845631041 : ℝ) / 112500000000 + (571819 : ℝ)
    / 11250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (4777 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem fmSLTailH1B3_eq (s : ℝ) : fmSLTailH1B3 s = fmSLTailH1B3Exact s := by
  simp only [fmSLTailH1B3, fmSLTailH1B3Exact, fmTail_c0, fmTail_c1, fmTail_c2, fmTail_c3, bernB3,
    fmPhiA_c0, fmPhiA_c1, fmPhiA_c2, fmPhiA_c3, fmPhiB_c0, fmPhiB_c1, fmPhiB_c2, fmPhiB_c3]
  ring

private def fmSLTailH1B3Low (s : ℝ) : ℝ :=
  (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
    + (14469933851856439445861086947909038432160311 : ℝ) / 35156250000000000000000000000000000000000
    * s + (207071674805096072648347944598035523 : ℝ) / 1125000000000000000000000000000000 * s ^ 2
    + (18464849846430232432222734860991001 : ℝ) / 375000000000000000000000000000000 * s ^ 3
    + (36955326114127209007774271 : ℝ) / 4500000000000000000000000 * s ^ 4
    + (32594025988152421370168423 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (52411108092085103 : ℝ) / 1125000000000000000 * s ^ 6 + (32169991368769 : ℝ)
    / 375000000000000000 * s ^ 7

private theorem fmSLTailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fmSLTailH1B3Low s ≤ fmSLTailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fmSLTailH1B3Exact s - fmSLTailH1B3Low s =
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (234304136399014135540309298527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (1023756593614249992854479 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 2
      + (358308036522618279878519 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (334583156541883 : ℝ) / 45000000000000 * fsGapLo * s ^ 4 + (1101761399638537 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (571819 : ℝ) / 11250000 * fsGapLo * s ^ 6 + (4777 : ℝ)
      / 78750000 * fsGapLo * s ^ 7 := by
    unfold fmSLTailH1B3Exact fmSLTailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (22282393021750879940078712990793 : ℝ) / 117187500000000000000000000000 * fsGapHi
      + (234304136399014135540309298527621 : ℝ) / 2460937500000000000000000000000 * fsGapLo * s
      + (1023756593614249992854479 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 2
      + (358308036522618279878519 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (334583156541883 : ℝ) / 45000000000000 * fsGapLo * s ^ 4 + (1101761399638537 : ℝ)
      / 1125000000000000 * fsGapLo * s ^ 5 + (571819 : ℝ) / 11250000 * fsGapLo * s ^ 6 + (4777 : ℝ)
      / 78750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fmSLTailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fmSLTailH1B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fmSLTailH1B3Low s =
      (921492583498542537759621637951582513397211 : ℝ) / 1953125000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (130577999372672799203573413329808435120208897 : ℝ)
      / 35156250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (55201848688905871027320546762730128843857203 : ℝ)
      / 4394531250000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (166335072848665497223660636772958703347029519 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (18837238703909621327816977312392459567918983 : ℝ) / 703125000000000000000000000000000000000
      * s ^ 4 * ((1 : ℝ) - s) ^ 3 + (641366278110668948762941546783652305546550423 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (60783957153579528714231066313838950781190113 : ℝ)
      / 8789062500000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (13193260371095790627762100160564680036936703 : ℝ)
      / 11718750000000000000000000000000000000000 * s ^ 7 := by
    unfold fmSLTailH1B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fmSLTailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fmSLTailH1B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fmSLTailH1B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fmSLTailH1B3Low s =
      (13193260371095790627762100160564680036936703 : ℝ) / 11718750000000000000000000000000000000000
      + (33922639178693488326079838116502477650910311 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (1 : ℝ))
      + (109813678430360553363266122936738633 : ℝ) / 281250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (11464409273422117280054778053663667 : ℝ)
      / 125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (18646849871537078434336039 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (14381268196147952290056141 : ℝ)
      / 12500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (13271669477707313 : ℝ)
      / 281250000000000000 * (s - (1 : ℝ)) ^ 6 + (32169991368769 : ℝ) / 375000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fmSLTailH1B3Low
    ring
  rw [key]
  positivity

private theorem fmSLTailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fmSLTailH1B3_iv0 hs h0
  exact fmSLTailH1B3_tail h0.le

private theorem fmSLTailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fmSLTailH1B3 s := by
  rw [fmSLTailH1B3_eq]
  exact le_trans (fmSLTailH1B3_low_nonneg hs) (fmSLTailH1B3_low_le hs)

end fmCases


/-! ## F. Block positivity for `ising3dDualAlpha7Spin2` -/

section fmBlocks

/-- Every scalar block with `Δ ≥ 1/2` pairs nonnegatively with `ising3dDualAlpha7Spin2`. -/
theorem ising3dDualAlpha7Spin2_scalar_nonneg {Δ : ℝ} (h12 : 1 / 2 < Δ) (_hΔ : (1 : ℝ) / 2 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2 j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inl ⟨rfl, h12⟩)
  · rw [fmRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (1 : ℝ) / 2 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (1 : ℝ) / 2 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((1 : ℝ) / 2 + s) * ((1 : ℝ) / 2 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hDs]
    exact fmScPairVal_nonneg hs
  · intro t ht
    rw [fmRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (1 : ℝ) / 2 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (5 : ℝ) / 2 + q := by linarith
    have hDs : Δ = (1 : ℝ) / 2 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((1 : ℝ) / 2 + s) * ((1 : ℝ) / 2 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hp]
    refine fsCubic_halves_nonneg (L := (-9 : ℝ) / 4) (U := q ^ 2 + ((-5 : ℝ) / 4)) ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nlinarith [sq_nonneg ((1 : ℝ) / 2 + s - 3 / 2)]
    · rw [hq_def]; nlinarith [mul_nonneg hs ht, sq_nonneg t]
    · exact fmScTailH0B0_nonneg hq
    · exact fmScTailH0B1_nonneg hq
    · exact fmScTailH0B2_nonneg hq
    · exact fmScTailH0B3_nonneg hq
    · exact fmScTailH1B0_nonneg hq
    · exact fmScTailH1B1_nonneg hq
    · exact fmScTailH1B2_nonneg hq
    · exact fmScTailH1B3_nonneg hq

/-- Every spin-2 block with `Δ ≥ 63/20` pairs nonnegatively with `ising3dDualAlpha7Spin2`. -/
theorem ising3dDualAlpha7Spin2_spin2_nonneg {Δ : ℝ} (hΔ : (63 : ℝ) / 20 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 2) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2 j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by norm_num, by push_cast; linarith⟩)
  · rw [fmRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (63 : ℝ) / 20 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (63 : ℝ) / 20 + s := by linarith
    have hC2 : casimir3d Δ 2 = ((63 : ℝ) / 20 + s) * ((63 : ℝ) / 20 + s - 3) + 6 := by
      unfold casimir3d; rw [hDs]; push_cast; ring
    rw [hC2, hDs]
    exact fmS2PairVal_nonneg hs
  · intro t ht
    rw [fmRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (63 : ℝ) / 20 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (103 : ℝ) / 20 + q := by linarith
    have hDs : Δ = (63 : ℝ) / 20 + s := by linarith
    have hC2 : casimir3d Δ 2 = ((63 : ℝ) / 20 + s) * ((63 : ℝ) / 20 + s - 3) + 6 := by
      unfold casimir3d; rw [hDs]; push_cast; ring
    rw [hC2, hp]
    refine fsCubic_halves_nonneg (L := (2589 : ℝ) / 400)
      (U := ((63 : ℝ) / 20 + q) * ((63 : ℝ) / 20 + q - 3) + 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nlinarith [sq_nonneg s]
    · rw [hq_def]; nlinarith [mul_nonneg hs ht, sq_nonneg t]
    · exact fmS2TailH0B0_nonneg hq
    · exact fmS2TailH0B1_nonneg hq
    · exact fmS2TailH0B2_nonneg hq
    · exact fmS2TailH0B3_nonneg hq
    · exact fmS2TailH1B0_nonneg hq
    · exact fmS2TailH1B1_nonneg hq
    · exact fmS2TailH1B2_nonneg hq
    · exact fmS2TailH1B3_nonneg hq

/-- Every unitary block of spin `ℓ ≥ 4` (even, `Δ ≥ ℓ + 1`) pairs nonnegatively with
`ising3dDualAlpha7Spin2`. -/
theorem ising3dDualAlpha7Spin2_spin4_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2 j * B.crossingVec j := by
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [fmRadialBasisVec3D7_pair_eq]
    set m : ℝ := (ℓ : ℝ) - 4 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 5 + x := by linarith
    have hℓm : (ℓ : ℝ) = 4 + m := by linarith
    have hC2_lo : 30 + 7 * x + x ^ 2 ≤ casimir3d (5 + x) ℓ := by
      unfold casimir3d
      rw [hℓm, hx_def]
      nlinarith [sq_nonneg m]
    have hC2_hi : casimir3d (5 + x) ℓ ≤ 30 + 16 * x + 2 * x ^ 2 := by
      unfold casimir3d
      rw [hℓm, hx_def]
      nlinarith [mul_nonneg hm hs, sq_nonneg s]
    rw [hDx]
    refine fsCubic_halves_nonneg (L := 30 + 7 * x + x ^ 2) (U := 30 + 16 * x + 2 * x ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fmSLPairH0B0_nonneg hx
    · exact fmSLPairH0B1_nonneg hx
    · exact fmSLPairH0B2_nonneg hx
    · exact fmSLPairH0B3_nonneg hx
    · exact fmSLPairH1B0_nonneg hx
    · exact fmSLPairH1B1_nonneg hx
    · exact fmSLPairH1B2_nonneg hx
    · exact fmSLPairH1B3_nonneg hx
  · intro t ht
    rw [fmRadialBasisVec3D7_tail_eq]
    set m : ℝ := (ℓ : ℝ) - 4 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 7 + q := by linarith
    have hℓm : (ℓ : ℝ) = 4 + m := by linarith
    have hΔms : Δ = 5 + m + s := by linarith
    have hC2_lo : (30 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      rw [hℓm, hΔms]
      nlinarith [mul_nonneg hm hs, sq_nonneg m, sq_nonneg s]
    have hC2_hi : casimir3d Δ ℓ ≤ 30 + 16 * q + 2 * q ^ 2 := by
      unfold casimir3d
      rw [hℓm, hΔms, hq_def]
      nlinarith [mul_nonneg hm hs, mul_nonneg hm ht, mul_nonneg hs ht, sq_nonneg s,
        sq_nonneg t]
    rw [hp]
    refine fsCubic_halves_nonneg (L := (30 : ℝ)) (U := 30 + 16 * q + 2 * q ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fmSLTailH0B0_nonneg hq
    · exact fmSLTailH0B1_nonneg hq
    · exact fmSLTailH0B2_nonneg hq
    · exact fmSLTailH0B3_nonneg hq
    · exact fmSLTailH1B0_nonneg hq
    · exact fmSLTailH1B1_nonneg hq
    · exact fmSLTailH1B2_nonneg hq
    · exact fmSLTailH1B3_nonneg hq

end fmBlocks

/-! ## G. The first-spin-2 functional given `Δ_ε ≥ 7 / 5` -/

section fbPhi

/-- The first-spin-2 functional given `Δ_ε ≥ 7 / 5` (`α₀ = 1`, six-decimal rational entries). -/
def ising3dDualAlpha7Spin2Gap : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (389393 : ℝ) / 1000000
  | ⟨2, _⟩ => (3091 : ℝ) / 1000000
  | ⟨3, _⟩ => (3229 : ℝ) / 1000000
  | ⟨4, _⟩ => (-183943 : ℝ) / 500000
  | ⟨5, _⟩ => (4501 : ℝ) / 250000
  | ⟨6, _⟩ => (921 : ℝ) / 1000000
  | ⟨7, _⟩ => (-53183 : ℝ) / 1000000
  | ⟨8, _⟩ => (369 : ℝ) / 500000
  | ⟨9, _⟩ => (-10309 : ℝ) / 1000000

/-- Exact `C_2^0` coefficient of `fbPhiA` at `Δ_σ = 51815 / 100000`. -/
def fbPhiA_c0 (p : ℝ) : ℝ :=
  (294975994136055579272167738439 : ℝ) / 6250000000000000000000000000000000
    - (6923174098304168567387897273 : ℝ) / 562500000000000000000000000 * p ^ 2
    + (3751966839708446263 : ℝ) / 1125000000000000000 * p ^ 4 - (559649063 : ℝ) / 12500000000
    * p ^ 6

/-- Exact `C_2^0` coefficient of `fbPhiB` at `Δ_σ = 51815 / 100000`. -/
def fbPhiB_c0 (p : ℝ) : ℝ :=
  (42954412415507475558284269958303 : ℝ) / 4375000000000000000000000000000 * p
    - (3506240135382068957221 : ℝ) / 2250000000000000000000 * p ^ 3 - (177122191471733 : ℝ)
    / 562500000000000 * p ^ 5 + (45859 : ℝ) / 8750000 * p ^ 7

/-- Exact `C_2^1` coefficient of `fbPhiA` at `Δ_σ = 51815 / 100000`. -/
def fbPhiA_c1 (p : ℝ) : ℝ :=
  (1974962976936969087961467191 : ℝ) / 562500000000000000000000000 - (1962193647598002593 : ℝ)
    / 562500000000000000 * p ^ 2 + (888632311 : ℝ) / 7500000000 * p ^ 4

/-- Exact `C_2^1` coefficient of `fbPhiB` at `Δ_σ = 51815 / 100000`. -/
def fbPhiB_c1 (p : ℝ) : ℝ :=
  (10593330585459824769443 : ℝ) / 11250000000000000000000 * p + (5107502202379 : ℝ) / 11250000000000
    * p ^ 3 - (58937 : ℝ) / 3750000 * p ^ 5

/-- Exact `C_2^2` coefficient of `fbPhiA` at `Δ_σ = 51815 / 100000`. -/
def fbPhiA_c2 (p : ℝ) : ℝ :=
  (675448115554888271 : ℝ) / 1125000000000000000 - (727324531 : ℝ) / 7500000000 * p ^ 2

/-- Exact `C_2^2` coefficient of `fbPhiB` at `Δ_σ = 51815 / 100000`. -/
def fbPhiB_c2 (p : ℝ) : ℝ :=
  (-14014980486401 : ℝ) / 112500000000000 * p + (2357 : ℝ) / 150000 * p ^ 3

/-- Exact `C_2^3` coefficient of `fbPhiA` at `Δ_σ = 51815 / 100000`. -/
def fbPhiA_c3 (_p : ℝ) : ℝ :=
  (416102167 : ℝ) / 22500000000

/-- Exact `C_2^3` coefficient of `fbPhiB` at `Δ_σ = 51815 / 100000`. -/
def fbPhiB_c3 (p : ℝ) : ℝ :=
  (-10309 : ℝ) / 2250000 * p

/-- Rational part `A(C_2, p)` of `ising3dDualAlpha7Spin2Gap · radialBasisVec3D7 = A + B √2`. -/
def fbPhiA (C2 p : ℝ) : ℝ :=
  fbPhiA_c0 p + fbPhiA_c1 p * C2 + fbPhiA_c2 p * C2 ^ 2 + fbPhiA_c3 p * C2 ^ 3

/-- `√2` part `B(C_2, p)` of `ising3dDualAlpha7Spin2Gap · radialBasisVec3D7 = A + B √2`. -/
def fbPhiB (C2 p : ℝ) : ℝ :=
  fbPhiB_c0 p + fbPhiB_c1 p * C2 + fbPhiB_c2 p * C2 ^ 2 + fbPhiB_c3 p * C2 ^ 3

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7Spin2Gap · radialBasisVec3D7` at
`Δ_σ = 51815 / 100000`. -/
theorem fbRadialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      fbPhiA C2 p + fbPhiB C2 p * Real.sqrt 2 := by
  rw [fsSum_fin10]
  rw [fsRadialBasisVec3D7_eq_0, fsRadialBasisVec3D7_eq_1, fsRadialBasisVec3D7_eq_2,
    fsRadialBasisVec3D7_eq_3, fsRadialBasisVec3D7_eq_4, fsRadialBasisVec3D7_eq_5,
    fsRadialBasisVec3D7_eq_6, fsRadialBasisVec3D7_eq_7, fsRadialBasisVec3D7_eq_8,
    fsRadialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7Spin2Gap, ising3dDeltaSigma, fbPhiA, fbPhiB,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3,
    fsBasisA_0, fsBasisA_1, fsBasisA_2, fsBasisA_3, fsBasisA_4,
    fsBasisA_5, fsBasisA_6, fsBasisA_7, fsBasisA_8, fsBasisA_9,
    fsBasisB_0, fsBasisB_1, fsBasisB_2, fsBasisB_3, fsBasisB_4,
    fsBasisB_5, fsBasisB_6, fsBasisB_7, fsBasisB_8, fsBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fbPair_c0 (D b2_lo : ℝ) : ℝ :=
  (fbPhiA_c0 D + b2_lo * (17 * fbPhiA_c0 (D + 2) - 24 * fbPhiB_c0 (D + 2))) +
  (fbPhiB_c0 D + b2_lo * (17 * fbPhiB_c0 (D + 2) - 12 * fbPhiA_c0 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fbPair_c1 (D b2_lo : ℝ) : ℝ :=
  (fbPhiA_c1 D + b2_lo * (17 * fbPhiA_c1 (D + 2) - 24 * fbPhiB_c1 (D + 2))) +
  (fbPhiB_c1 D + b2_lo * (17 * fbPhiB_c1 (D + 2) - 12 * fbPhiA_c1 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fbPair_c2 (D b2_lo : ℝ) : ℝ :=
  (fbPhiA_c2 D + b2_lo * (17 * fbPhiA_c2 (D + 2) - 24 * fbPhiB_c2 (D + 2))) +
  (fbPhiB_c2 D + b2_lo * (17 * fbPhiB_c2 (D + 2) - 12 * fbPhiA_c2 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def fbPair_c3 (D b2_lo : ℝ) : ℝ :=
  (fbPhiA_c3 D + b2_lo * (17 * fbPhiA_c3 (D + 2) - 24 * fbPhiB_c3 (D + 2))) +
  (fbPhiB_c3 D + b2_lo * (17 * fbPhiB_c3 (D + 2) - 12 * fbPhiA_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem fbRadialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          ising3dDualAlpha7Spin2Gap j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    fbPair_c0 D b2_lo + fbPair_c1 D b2_lo * C2 +
      fbPair_c2 D b2_lo * C2 ^ 2 + fbPair_c3 D b2_lo * C2 ^ 3 := by
  rw [fbRadialBasisVec3D7_dot_eq, fbRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold fbPhiA fbPhiB fbPair_c0 fbPair_c1 fbPair_c2 fbPair_c3
  linear_combination
    -12 * b2_lo * (fbPhiB_c0 (D + 2) + fbPhiB_c1 (D + 2) * C2 +
      fbPhiB_c2 (D + 2) * C2 ^ 2 + fbPhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def fbTail_c0 (p : ℝ) : ℝ := fbPhiA_c0 p + fbPhiB_c0 p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def fbTail_c1 (p : ℝ) : ℝ := fbPhiA_c1 p + fbPhiB_c1 p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def fbTail_c2 (p : ℝ) : ℝ := fbPhiA_c2 p + fbPhiB_c2 p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def fbTail_c3 (p : ℝ) : ℝ := fbPhiA_c3 p + fbPhiB_c3 p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem fbRadialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      fbTail_c0 p + fbTail_c1 p * C2 + fbTail_c2 p * C2 ^ 2 + fbTail_c3 p * C2 ^ 3 := by
  rw [fbRadialBasisVec3D7_dot_eq]
  unfold fbPhiA fbPhiB fbTail_c0 fbTail_c1 fbTail_c2 fbTail_c3
  ring

end fbPhi



section fbIdentity

/-- **Identity positivity:** the identity pairing is an explicit positive rational
at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha7Spin2Gap_identity_eq :
    (∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * identity3dCrossingVec7 ising3dDeltaSigma j) =
      (294975994136055579272167738439 : ℝ) / 6250000000000000000000000000000000 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, fbRadialBasisVec3D7_dot_eq]
  unfold fbPhiA fbPhiB fbPhiA_c0 fbPhiA_c1 fbPhiA_c2 fbPhiA_c3
    fbPhiB_c0 fbPhiB_c1 fbPhiB_c2 fbPhiB_c3
  norm_num

theorem ising3dDualAlpha7Spin2Gap_identity_pos :
    0 < ∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * identity3dCrossingVec7 ising3dDeltaSigma j := by
  rw [ising3dDualAlpha7Spin2Gap_identity_eq]
  norm_num

end fbIdentity


/-! ## H. The `34` test polynomials for `ising3dDualAlpha7Spin2Gap` and their certificates -/

section fbCases

/-- Scalar paired test polynomial -/
private def fbScPairVal (s : ℝ) : ℝ :=
  let D := (7 : ℝ) / 5 + s
  let C2 := D * (D - 3)
  fbPair_c0 D 1 + fbPair_c1 D 1 * C2 + fbPair_c2 D 1 * C2 ^ 2 + fbPair_c3 D 1 * C2 ^ 3

private def fbScPairValExact (s : ℝ) : ℝ :=
  ((83356799002762190489675074030098241853 : ℝ) / 9375000000000000000000000000000000
    + (-88413230985196412186386474449918709853 : ℝ) / 14062500000000000000000000000000000
    * Real.sqrt 2) + ((17600633111757571991210484666593773 : ℝ) / 1640625000000000000000000000000
    + (-149327338024010986031961945417645457 : ℝ) / 19687500000000000000000000000000 * Real.sqrt
    2) * s + ((490958637162499155235627084631 : ℝ) / 140625000000000000000000000
    + (-173388237013924721504465462377 : ℝ) / 70312500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((145282000844448731633993 : ℝ) / 703125000000000000000 + (-45265833772478370144331 : ℝ)
    / 312500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-281911774281183663 : ℝ) / 15625000000000000
    + (889103160140511989 : ℝ) / 70312500000000000 * Real.sqrt 2) * s ^ 4
    + ((3050566141697 : ℝ) / 5859375000000 + (-2681049502197 : ℝ) / 7812500000000 * Real.sqrt
    2) * s ^ 5 + ((-152957881 : ℝ) / 1171875000 + (157168381 : ℝ) / 1757812500 * Real.sqrt
    2) * s ^ 6 + ((-25832 : ℝ) / 1640625 + (6458 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fbScPairVal_eq (s : ℝ) : fbScPairVal s = fbScPairValExact s := by
  simp only [fbScPairVal, fbScPairValExact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, fbPhiA_c0,
    fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScPairValLow (s : ℝ) : ℝ :=
  (407552143530620407523693948660843763193493 : ℝ) / 703125000000000000000000000000000000000000000
    + (1342533671592868100424631472088867210344617 : ℝ) / 984375000000000000000000000000000000000000
    * s + (4522037316655392563900794827482790379 : ℝ) / 1171875000000000000000000000000000000
    * s ^ 2 + (249399953824848717308839777659499 : ℝ) / 140625000000000000000000000000000 * s ^ 3
    - (374041228286281126020524869 : ℝ) / 2343750000000000000000000000 * s ^ 4
    + (41376743226528249017671 : ℝ) / 1171875000000000000000000 * s ^ 5 - (238905517135485901 : ℝ)
    / 58593750000000000000 * s ^ 6 + (78348677867819 : ℝ) / 82031250000000000 * s ^ 7

private theorem fbScPairVal_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScPairValLow s ≤ fbScPairValExact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScPairValExact s - fbScPairValLow s =
      (88413230985196412186386474449918709853 : ℝ) / 14062500000000000000000000000000000 * fsGapHi
      + (149327338024010986031961945417645457 : ℝ) / 19687500000000000000000000000000 * fsGapHi * s
      + (173388237013924721504465462377 : ℝ) / 70312500000000000000000000 * fsGapHi * s ^ 2
      + (45265833772478370144331 : ℝ) / 312500000000000000000 * fsGapHi * s ^ 3
      + (889103160140511989 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (2681049502197 : ℝ)
      / 7812500000000 * fsGapHi * s ^ 5 + (157168381 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fbScPairValExact fbScPairValLow fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (88413230985196412186386474449918709853 : ℝ) / 14062500000000000000000000000000000 * fsGapHi
      + (149327338024010986031961945417645457 : ℝ) / 19687500000000000000000000000000 * fsGapHi * s
      + (173388237013924721504465462377 : ℝ) / 70312500000000000000000000 * fsGapHi * s ^ 2
      + (45265833772478370144331 : ℝ) / 312500000000000000000 * fsGapHi * s ^ 3
      + (889103160140511989 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (2681049502197 : ℝ)
      / 7812500000000 * fsGapHi * s ^ 5 + (157168381 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScPairVal_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScPairValLow s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScPairValLow s =
      (407552143530620407523693948660843763193493 : ℝ)
      / 703125000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (4481768923653893801404991908124351149280883719 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (17398017486720186922101913826388450557896273719 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (130232604536821166655535985816793220021934991157 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (259013803361051218074342809166508602492581161157 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (149776870111807696804765681879294481028542443719 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (79098381104600212089813213757867742866785944573 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (151541014376832459817016818226499896376988524451 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScPairValLow
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScPairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScPairVal_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fbScPairValLow s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fbScPairValLow s =
      (151541014376832459817016818226499896376988524451 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (34890167069642530991079880376468958883784617 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (15419080551865444913710165282457740379 : ℝ) / 1171875000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (251943543907849026119808640539499 : ℝ)
      / 140625000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (506909818061669691932895131 : ℝ)
      / 2343750000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (78057832555394432777671 : ℝ)
      / 1171875000000000000000000 * (s - (2 : ℝ)) ^ 5 + (544581261542704099 : ℝ)
      / 58593750000000000000 * (s - (2 : ℝ)) ^ 6 + (78348677867819 : ℝ) / 82031250000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScPairValLow
    ring
  rw [key]
  positivity

private theorem fbScPairVal_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScPairValLow s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScPairVal_iv0 hs h0
  exact fbScPairVal_tail h0.le

private theorem fbScPairVal_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScPairVal s := by
  rw [fbScPairVal_eq]
  exact le_trans (fbScPairVal_low_nonneg hs) (fbScPairVal_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fbScTailH0B0 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L

private def fbScTailH0B0Exact (s : ℝ) : ℝ :=
  ((5223682840602081085620063027982215317 : ℝ) / 18750000000000000000000000000000000
    + (-1626879923103650181072258543875221 : ℝ) / 9375000000000000000000000000000 * Real.sqrt 2)
    + ((459424561623934974641415746359 : ℝ) / 1406250000000000000000000000
    + (-8256214420057534217127230095375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((66450973350827851167702102727 : ℝ) / 562500000000000000000000000
    + (-960290046879262333218271 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((9192903153339086471 : ℝ) / 1406250000000000000 + (-7724831731293986052407 : ℝ)
    / 750000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-5281829842432053737 : ℝ) / 1125000000000000000 + (1382568588480539 : ℝ) / 562500000000000
    * Real.sqrt 2) * s ^ 4 + ((-28542102213 : ℝ) / 31250000000 + (558444600028267 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-559649063 : ℝ) / 12500000000 + (779603 : ℝ)
    / 6250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (45859 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH0B0_eq (s : ℝ) : fbScTailH0B0 s = fbScTailH0B0Exact s := by
  simp only [fbScTailH0B0, fbScTailH0B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH0B0Low (s : ℝ) : ℝ :=
  (5184762811402115904241678507748997298003567 : ℝ) / 156250000000000000000000000000000000000000
    + (19797288645124801669956606919489800128416171 : ℝ)
    / 656250000000000000000000000000000000000000 * s - (1451787054931088132655979323712249 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 - (903252017957772723656680526547299 : ℝ)
    / 112500000000000000000000000000000 * s ^ 3 - (68566767248010126389228257 : ℝ)
    / 56250000000000000000000000 * s ^ 4 + (9200069578608842558917093 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (82270060436433911 : ℝ) / 625000000000000000 * s ^ 6
    + (926491710810369 : ℝ) / 125000000000000000 * s ^ 7

private theorem fbScTailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH0B0Low s ≤ fbScTailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH0B0Exact s - fbScTailH0B0Low s =
      (1626879923103650181072258543875221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8256214420057534217127230095375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (960290046879262333218271 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 2
      + (7724831731293986052407 : ℝ) / 750000000000000000000 * fsGapHi * s ^ 3
      + (1382568588480539 : ℝ) / 562500000000000 * fsGapLo * s ^ 4 + (558444600028267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (779603 : ℝ) / 6250000 * fsGapLo * s ^ 6 + (45859 : ℝ)
      / 8750000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH0B0Exact fbScTailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (1626879923103650181072258543875221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8256214420057534217127230095375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (960290046879262333218271 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 2
      + (7724831731293986052407 : ℝ) / 750000000000000000000 * fsGapHi * s ^ 3
      + (1382568588480539 : ℝ) / 562500000000000 * fsGapLo * s ^ 4 + (558444600028267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (779603 : ℝ) / 6250000 * fsGapLo * s ^ 6 + (45859 : ℝ)
      / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH0B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH0B0Low s =
      (5184762811402115904241678507748997298003567 : ℝ) / 156250000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (960133019727359054623092809834000604090686059 : ℝ)
      / 3281250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (10321328061762287472618011358600230018373629921 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (3840156001530300913468821018294910529977028437 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (3914686329837718579567827028149881523829513567 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (10536911999954096453895259845025103383045996091 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (2628850950321050372292568195793747481534483827 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (241498688047554379128297075129914103626709851 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH0B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ fbScTailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH0B0Low s =
      (241498688047554379128297075129914103626709851 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((5 : ℝ) / 2 - s) ^ 7
      + (2911801565671676448598914716876623072700180479 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((5 : ℝ) / 2 - s) ^ 6
      + (1826818584852769822733568075450549479407317283 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (1966168888670752109538306195347481717177665609 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (759856697070335838112854994152550436739454087 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (3350955797809083601137532851595149524965452217 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (32629872252588760399647123478890487024224721 : ℝ)
      / 820312500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((5 : ℝ) / 2 - s)
      + (8706105939583707631022142291302333033851363 : ℝ)
      / 2187500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B0_iv2 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH0B0Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH0B0Low s =
      (8706105939583707631022142291302333033851363 : ℝ)
      / 2187500000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (52308735720902818652876494201787045613979739 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (535368679388803575091900861899253035580362997 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (14389365523510098082178655648426146878030297 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (110707005043418937991405899837576197529202043 : ℝ)
      / 1312500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (1047556698124287394793414214504707853333273041 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (146636233218245222084062217457355473146121251 : ℝ)
      / 2187500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (558555912317791166944743633376926147753307 : ℝ) / 34179687500000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold fbScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B0_iv3 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH0B0Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH0B0Low s =
      (558555912317791166944743633376926147753307 : ℝ) / 34179687500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (228713339859310442102805504171938898144101053 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (5419236215211716200345931540950044419084728063 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (668100784913204590481474042871227107738821623 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (795265016555417108496075483112159618464636431 : ℝ)
      / 164062500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (43689003903998527885732974109235198708005639211 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1195743529587242438233403756999939926690451239 : ℝ)
      / 546875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (491859415162449392774660031672585635275466109 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH0B0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH0B0Low s =
      (491859415162449392774660031672585635275466109 : ℝ)
      / 1093750000000000000000000000000000000000000
      + (210305769392532174591162541541643918709472057 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (429150409958815988053492247963449811 : ℝ) / 562500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (32160929306099580798848424529452701 : ℝ)
      / 112500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (3194374357392344856745797323 : ℝ)
      / 56250000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (115129695317683856078917093 : ℝ)
      / 18750000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (211978899949885571 : ℝ)
      / 625000000000000000 * (s - (4 : ℝ)) ^ 6 + (926491710810369 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH0B0Low
    ring
  rw [key]
  positivity

private theorem fbScTailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH0B0_iv0 hs h0
  rcases le_or_gt s ((5 : ℝ) / 2) with h1 | h1
  · exact fbScTailH0B0_iv1 h0.le h1
  rcases le_or_gt s ((3 : ℝ)) with h2 | h2
  · exact fbScTailH0B0_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact fbScTailH0B0_iv3 h2.le h3
  exact fbScTailH0B0_tail h3.le

private theorem fbScTailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B0 s := by
  rw [fbScTailH0B0_eq]
  exact le_trans (fbScTailH0B0_low_nonneg hs) (fbScTailH0B0_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fbScTailH0B1 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbScTailH0B1Exact (s : ℝ) : ℝ :=
  ((15669327559591173022360710995145145951 : ℝ) / 18750000000000000000000000000000000
    + (-4880040006029571705090875189125663 : ℝ) / 9375000000000000000000000000000 * Real.sqrt 2)
    + ((1378258739050560446203842239077 : ℝ) / 1406250000000000000000000000
    + (-24767811687302024131473225033625819 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((388409126251180064983414083553 : ℝ) / 1125000000000000000000000000
    + (-9363420343665683651822533 : ℝ) / 37500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((10438182959013894949 : ℝ) / 562500000000000000 + (-71986408826454551105243 : ℝ)
    / 2500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-3234719847406603451 : ℝ) / 281250000000000000 + (194954065655459 : ℝ) / 31250000000000
    * Real.sqrt 2) * s ^ 4 + ((-90672586741 : ℝ) / 46875000000 + (318026543723569 : ℝ)
    / 140625000000000 * Real.sqrt 2) * s ^ 5 + ((-5630521579 : ℝ) / 75000000000 + (9023209 : ℝ)
    / 37500000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (412903 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH0B1_eq (s : ℝ) : fbScTailH0B1 s = fbScTailH0B1Exact s := by
  simp only [fbScTailH0B1, fbScTailH0B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH0B1Low (s : ℝ) : ℝ :=
  (46662250915579461524906905736360643339532103 : ℝ) / 468750000000000000000000000000000000000000
    + (59404491579321638929201794029410587067748513 : ℝ)
    / 656250000000000000000000000000000000000000 * s - (44235774785621226833240378257766281 : ℝ)
    / 5625000000000000000000000000000000 * s ^ 2 - (24935504133203724758669261196501253 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 3 - (75335969420450957815269953 : ℝ)
    / 28125000000000000000000000 * s ^ 4 + (1974885456716967555783317 : ℝ)
    / 1562500000000000000000000 * s ^ 5 + (994548375439904533 : ℝ) / 3750000000000000000 * s ^ 6
    + (2780633440682191 : ℝ) / 250000000000000000 * s ^ 7

private theorem fbScTailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH0B1Low s ≤ fbScTailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH0B1Exact s - fbScTailH0B1Low s =
      (4880040006029571705090875189125663 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (24767811687302024131473225033625819 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9363420343665683651822533 : ℝ) / 37500000000000000000000 * fsGapHi * s ^ 2
      + (71986408826454551105243 : ℝ) / 2500000000000000000000 * fsGapHi * s ^ 3
      + (194954065655459 : ℝ) / 31250000000000 * fsGapLo * s ^ 4 + (318026543723569 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (9023209 : ℝ) / 37500000 * fsGapLo * s ^ 6
      + (412903 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH0B1Exact fbScTailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4880040006029571705090875189125663 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (24767811687302024131473225033625819 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9363420343665683651822533 : ℝ) / 37500000000000000000000 * fsGapHi * s ^ 2
      + (71986408826454551105243 : ℝ) / 2500000000000000000000 * fsGapHi * s ^ 3
      + (194954065655459 : ℝ) / 31250000000000 * fsGapLo * s ^ 4 + (318026543723569 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (9023209 : ℝ) / 37500000 * fsGapLo * s ^ 6
      + (412903 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH0B1Low s =
      (46662250915579461524906905736360643339532103 : ℝ)
      / 468750000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (2880495210656610004012456321375777394314558177 : ℝ)
      / 3281250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (30961210714549088951907585707224585417928389763 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (3849002548454975871111808100445528632669528437 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (1320869389988862964529064906311276324115671189 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (32873150515336794341606218059195641963220488273 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (968853305670322129840681099832972174233994609 : ℝ)
      / 1093750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (288086767572588679541324293395479815054209851 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH0B1Low s =
      (288086767572588679541324293395479815054209851 : ℝ)
      / 3281250000000000000000000000000000000000000 * ((5 : ℝ) / 2 - s) ^ 7
      + (3588238474014818697212153484671438502097680479 : ℝ)
      / 6562500000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((5 : ℝ) / 2 - s) ^ 6
      + (7031856778474280923819002600067933238450701849 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (7960303488042564099399563559845469369012996827 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (3276355437843695881934496272235885680670862261 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (15587341453816318316163254213114292990198856651 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (492716467838451750182575368741059872124897489 : ℝ)
      / 2460937500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((5 : ℝ) / 2 - s)
      + (407661235144910670739342882200992286278986801 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_iv2 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (11 : ℝ) / 4) :
    0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (11 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 16384 * fbScTailH0B1Low s =
      (407661235144910670739342882200992286278986801 : ℝ)
      / 19687500000000000000000000000000000000000000 * ((11 : ℝ) / 4 - s) ^ 7
      + (4619154195335510084065597576292359034859542909 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((11 : ℝ) / 4 - s) ^ 6
      + (2710517940933422882451025731298651688867765453 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((11 : ℝ) / 4 - s) ^ 5
      + (2707632468761025478730073795697429334251373299 : ℝ)
      / 7875000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((11 : ℝ) / 4 - s) ^ 4
      + (958550703951851923460782779870523978797862997 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((11 : ℝ) / 4 - s) ^ 3
      + (3782981343597285681586821502176056766929611067 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5
      * ((11 : ℝ) / 4 - s) ^ 2 + (10547283691668043207070784637150910122874047 : ℝ)
      / 546875000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((11 : ℝ) / 4 - s)
      + (20669281111513503447971607967591598936192099 : ℝ)
      / 13125000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_iv3 {s : ℝ} (hl : (11 : ℝ) / 4 ≤ s) (hh : s ≤ (23 : ℝ) / 8) :
    0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (11 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (23 : ℝ) / 8 - s := by linarith
  have key : (1 : ℝ) / 2097152 * fbScTailH0B1Low s =
      (20669281111513503447971607967591598936192099 : ℝ)
      / 13125000000000000000000000000000000000000000 * ((23 : ℝ) / 8 - s) ^ 7
      + (60306698247250178479234978675933911570352317 : ℝ)
      / 8750000000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) * ((23 : ℝ) / 8 - s) ^ 6
      + (114574004338978633763936645628307115281610393 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 2
      * ((23 : ℝ) / 8 - s) ^ 5 + (161851379128408414573298832447547415286719993 : ℝ)
      / 15750000000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 3
      * ((23 : ℝ) / 8 - s) ^ 4 + (58678058933842935690709870772606770176864469 : ℝ)
      / 7875000000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 4
      * ((23 : ℝ) / 8 - s) ^ 3 + (533663697301209681444589291033766398195807399 : ℝ)
      / 78750000000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 5
      * ((23 : ℝ) / 8 - s) ^ 2 + (87376269563969881393382084935317337391467957 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 6 * ((23 : ℝ) / 8 - s)
      + (91212512224377057231485816111335523207599039 : ℝ)
      / 78750000000000000000000000000000000000000000 * (s - (11 : ℝ) / 4) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_iv4 {s : ℝ} (hl : (23 : ℝ) / 8 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (23 : ℝ) / 8 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 2097152 * fbScTailH0B1Low s =
      (91212512224377057231485816111335523207599039 : ℝ)
      / 78750000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (463735046442699637833636542908713987670257359 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) * ((3 : ℝ) - s) ^ 6
      + (4001453785078328182007057767490718152843664739 : ℝ)
      / 78750000000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (465952755557323597397156116465469090218242527 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (2523950879538684486652159761104929691166541553 : ℝ)
      / 15750000000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (4981450206242594819397956497294240124631575747 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (1420607423247176008131087039284055703916592731 : ℝ)
      / 26250000000000000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 6 * ((3 : ℝ) - s)
      + (995855922706062863362017336498020637279763 : ℝ)
      / 102539062500000000000000000000000000000000 * (s - (23 : ℝ) / 8) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_iv5 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH0B1Low s =
      (995855922706062863362017336498020637279763 : ℝ) / 102539062500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (587038116928246724406739911095953900839409477 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (6092044744024122564347593286735797972426684189 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (8031028123894260926697008203920803512800683821 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (3563602325607309757945249686588699775829227879 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (70397248294100758261924941660575924681249417633 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (18290426469909342284411713043244226845674683453 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (7819197331677830683946782642570051186195084943 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH0B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH0B1Low s =
      (7819197331677830683946782642570051186195084943 : ℝ)
      / 9843750000000000000000000000000000000000000
      + (1210235225461742014586936827433460307467748513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (8637299783098911549638183220352158539 : ℝ) / 5625000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (216125998849577202152598695761166249 : ℝ)
      / 375000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (3126529497841397653666724167 : ℝ)
      / 28125000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (17759699436548613985783317 : ℝ)
      / 1562500000000000000000000 * (s - (4 : ℝ)) ^ 5 + (2162414420526424753 : ℝ)
      / 3750000000000000000 * (s - (4 : ℝ)) ^ 6 + (2780633440682191 : ℝ) / 250000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH0B1Low
    ring
  rw [key]
  positivity

private theorem fbScTailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH0B1_iv0 hs h0
  rcases le_or_gt s ((5 : ℝ) / 2) with h1 | h1
  · exact fbScTailH0B1_iv1 h0.le h1
  rcases le_or_gt s ((11 : ℝ) / 4) with h2 | h2
  · exact fbScTailH0B1_iv2 h1.le h2
  rcases le_or_gt s ((23 : ℝ) / 8) with h3 | h3
  · exact fbScTailH0B1_iv3 h2.le h3
  rcases le_or_gt s ((3 : ℝ)) with h4 | h4
  · exact fbScTailH0B1_iv4 h3.le h4
  rcases le_or_gt s ((4 : ℝ)) with h5 | h5
  · exact fbScTailH0B1_iv5 h4.le h5
  exact fbScTailH0B1_tail h5.le

private theorem fbScTailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B1 s := by
  rw [fbScTailH0B1_eq]
  exact le_trans (fbScTailH0B1_low_nonneg hs) (fbScTailH0B1_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fbScTailH0B2 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbScTailH0B2Exact (s : ℝ) : ℝ :=
  ((47002818884419430161569037469030937853 : ℝ) / 56250000000000000000000000000000000
    + (-14638320517880267061916174239876989 : ℝ) / 28125000000000000000000000000000 * Real.sqrt 2)
    + ((1378243770045846542858437239077 : ℝ) / 1406250000000000000000000000
    + (-8255659890065007247524503260375273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((15754532451433884318832106281 : ℝ) / 46875000000000000000000000
    + (-6842912978347687682846767 : ℝ) / 28125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((6151892160291772583 : ℝ) / 351562500000000000 + (-37529357771497473511109 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-40857426083981277317 : ℝ) / 4500000000000000000 + (11652656946850811 : ℝ)
    / 2250000000000000 * Real.sqrt 2) * s ^ 4 + ((-485068293323 : ℝ) / 375000000000
    + (3729540358882999 : ℝ) / 2250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-2003780901 : ℝ) / 50000000000 + (11032303 : ℝ) / 75000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (137721 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH0B2_eq (s : ℝ) : fbScTailH0B2 s = fbScTailH0B2Exact s := by
  simp only [fbScTailH0B2, fbScTailH0B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH0B2Low (s : ℝ) : ℝ :=
  (15553877974211200626923721854434686999010701 : ℝ) / 156250000000000000000000000000000000000000
    + (178251350625208199606490205878514071250745539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (11231043465254430644755510506791273 : ℝ)
    / 1406250000000000000000000000000000 * s ^ 2 - (474449301778264828488585756574657 : ℝ)
    / 23437500000000000000000000000000 * s ^ 3 - (394936755010922548126641793 : ℝ)
    / 225000000000000000000000000 * s ^ 4 + (26266186633340158775768307 : ℝ)
    / 25000000000000000000000000 * s ^ 5 + (419878705842507937 : ℝ) / 2500000000000000000 * s ^ 6
    + (2782384371759411 : ℝ) / 500000000000000000 * s ^ 7

private theorem fbScTailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH0B2Low s ≤ fbScTailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH0B2Exact s - fbScTailH0B2Low s =
      (14638320517880267061916174239876989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (8255659890065007247524503260375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (6842912978347687682846767 : ℝ) / 28125000000000000000000 * fsGapHi * s ^ 2
      + (37529357771497473511109 : ℝ) / 1406250000000000000000 * fsGapHi * s ^ 3
      + (11652656946850811 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (3729540358882999 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (11032303 : ℝ) / 75000000 * fsGapLo * s ^ 6
      + (137721 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH0B2Exact fbScTailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14638320517880267061916174239876989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (8255659890065007247524503260375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (6842912978347687682846767 : ℝ) / 28125000000000000000000 * fsGapHi * s ^ 2
      + (37529357771497473511109 : ℝ) / 1406250000000000000000 * fsGapHi * s ^ 3
      + (11652656946850811 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (3729540358882999 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (11032303 : ℝ) / 75000000 * fsGapLo * s ^ 6
      + (137721 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH0B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH0B2Low s =
      (15553877974211200626923721854434686999010701 : ℝ)
      / 156250000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (8641773692879221472538263396590837679071174531 : ℝ)
      / 9843750000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (30958392380366786347756342071937779530735889763 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (11573501557561267441870583591552793956086085311 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (12029764908699714328911612619873270512593540701 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (34107479825598737497040916003647560027302988273 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (9543746674613678517917823222302372941608451481 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1021108213186879686516325512433522829445129553 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH0B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ fbScTailH0B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH0B2Low s =
      (1021108213186879686516325512433522829445129553 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((5 : ℝ) / 2 - s) ^ 7
      + (1455280043718172806119642761826162560498393493 : ℝ)
      / 2187500000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((5 : ℝ) / 2 - s) ^ 6
      + (8871152859696881793143034792567995538679451849 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (1167348333895096562549448087170204981832555203 : ℝ)
      / 437500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (4577450351754934473694127488757583176123362261 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (23411487774992397887820785178348063030501356651 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (811098863862911926662243173551759423531772489 : ℝ)
      / 2460937500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((5 : ℝ) / 2 - s)
      + (750439955787883222805714990248684705643986801 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH0B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B2_iv2 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH0B2Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH0B2Low s =
      (750439955787883222805714990248684705643986801 : ℝ)
      / 19687500000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (2008684235063534852991032237533755245380817651 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (8582953130335043643925499698268673645546088991 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (456805359939210586449502543034599641442272673 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (966797476253568315111100869797292870522818387 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (508103981881364294392320779723236061164819123 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (11329679017354248787014168584924279530273777 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (47017550225873186986535351277455944779763 : ℝ) / 102539062500000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold fbScTailH0B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B2_iv3 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH0B2Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH0B2Low s =
      (47017550225873186986535351277455944779763 : ℝ) / 102539062500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (83457702238006096177841099590426905145728431 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (1340784068255661902043362748971233937599184189 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (2777242975391776659697760739274866366653183821 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (1532658328340539820587974450118196735476727879 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (34351267944089355358430784853470689488481917633 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (9676004523572219803502017418559336920707183453 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (4370371690194317909107589581712263969952584943 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH0B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH0B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH0B2Low s =
      (4370371690194317909107589581712263969952584943 : ℝ)
      / 9843750000000000000000000000000000000000000
      + (749372852281052383783272815657811596550248513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (1431002736471913401095136720959455687 : ℝ) / 1406250000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (27043190023360807814996771915276029 : ℝ)
      / 70312500000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (16207000331921963758711653467 : ℝ)
      / 225000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (173781133481100168455768307 : ℝ)
      / 25000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (809412517888825477 : ℝ)
      / 2500000000000000000 * (s - (4 : ℝ)) ^ 6 + (2782384371759411 : ℝ) / 500000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH0B2Low
    ring
  rw [key]
  positivity

private theorem fbScTailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH0B2_iv0 hs h0
  rcases le_or_gt s ((5 : ℝ) / 2) with h1 | h1
  · exact fbScTailH0B2_iv1 h0.le h1
  rcases le_or_gt s ((3 : ℝ)) with h2 | h2
  · exact fbScTailH0B2_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact fbScTailH0B2_iv3 h2.le h3
  exact fbScTailH0B2_tail h3.le

private theorem fbScTailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B2 s := by
  rw [fbScTailH0B2_eq]
  exact le_trans (fbScTailH0B2_low_nonneg hs) (fbScTailH0B2_low_le hs)

/-- Scalar tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fbScTailH0B3 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbScTailH0B3Exact (s : ℝ) : ℝ :=
  ((1740653858620242919837177063060238439 : ℝ) / 6250000000000000000000000000000000
    + (-1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * Real.sqrt 2)
    + ((459409592619221071296010746359 : ℝ) / 1406250000000000000000000000
    + (-8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((24520320013016084825792134529 : ℝ) / 225000000000000000000000000
    + (-8884291416906198108102179 : ℝ) / 112500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((5136676264647626287 : ℝ) / 937500000000000000 + (-184337000710563197802767 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-10228915818578587049 : ℝ) / 4500000000000000000 + (3146107133829919 : ℝ) / 2250000000000000
    * Real.sqrt 2) * s ^ 4 + ((-34064275317 : ℝ) / 125000000000 + (874855400668963 : ℝ)
    / 2250000000000000 * Real.sqrt 2) * s ^ 5 + ((-6716018971 : ℝ) / 900000000000 + (13170461 : ℝ)
    / 450000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (18607 : ℝ) / 25200000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH0B3_eq (s : ℝ) : fbScTailH0B3 s = fbScTailH0B3Exact s := by
  simp only [fbScTailH0B3, fbScTailH0B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH0B3Low (s : ℝ) : ℝ :=
  (15553671441053227204277930037690409551510701 : ℝ) / 468750000000000000000000000000000000000000
    + (6603304646780343971767828665139078936972057 : ℝ) / 218750000000000000000000000000000000000000
    * s - (15206270370846488593256582006521301 : ℝ) / 5625000000000000000000000000000000 * s ^ 2
    - (6870582805089357018638785384555273 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (66519053195801343382145197 : ℝ) / 225000000000000000000000000 * s ^ 4
    + (20802513901089594844124077 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (1526783508336515257 : ℝ) / 45000000000000000000 * s ^ 6 + (125306055976279 : ℝ)
    / 120000000000000000 * s ^ 7

private theorem fbScTailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH0B3Low s ≤ fbScTailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH0B3Exact s - fbScTailH0B3Low s =
      (1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (8884291416906198108102179 : ℝ) / 112500000000000000000000 * fsGapHi * s ^ 2
      + (184337000710563197802767 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (3146107133829919 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (874855400668963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (13170461 : ℝ) / 450000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH0B3Exact fbScTailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (8884291416906198108102179 : ℝ) / 112500000000000000000000 * fsGapHi * s ^ 2
      + (184337000710563197802767 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (3146107133829919 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (874855400668963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (13170461 : ℝ) / 450000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH0B3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH0B3Low s =
      (15553671441053227204277930037690409551510701 : ℝ)
      / 468750000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (960229040015018452162653431801002436133186059 : ℝ)
      / 3281250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (10318509722169933521688398551750924131181129921 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (3866649904598340852992430385698618588054528437 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (4056626284951481207442409577784165119382013567 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (11771227221234546886859701452289521447128496091 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (1150872545622081355662260083303956951678994609 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (397037733372145818367249545189497487909209851 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH0B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B3_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH0B3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH0B3Low s =
      (397037733372145818367249545189497487909209851 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (135699298998578281075707227751877121973789529 : ℝ)
      / 546875000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (6166060341244428338126955248672717817825862261 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (408640962209347791121993502258715979713924163 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (1206682156740920631676022920341440406519439217 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (1215251771668073563199628130940870511774772673 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (55387561599078763890559742983534666121880483 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (511427314872692560668952352410213750759921 : ℝ)
      / 102539062500000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B3_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH0B3Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH0B3Low s =
      (511427314872692560668952352410213750759921 : ℝ) / 102539062500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (62956752265729975508011424929171761974803159 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (286398378884516717726617894747980384257228063 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (140633840662154109032775069252535607833964869 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (243095922643927383526302613803475815041409293 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (5865345664915613377596424846192463515238139211 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1754537425210646133136625119877069415246561151 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (92130425629326802511265702375887055692966109 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH0B3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH0B3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH0B3Low s =
      (92130425629326802511265702375887055692966109 : ℝ)
      / 1093750000000000000000000000000000000000000
      + (459028392845259258387297801985349135632748513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (1270598289331785974049223518120162319 : ℝ) / 5625000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (97116707270637487360687383655444727 : ℝ)
      / 1125000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (3540057425973764455665299423 : ℝ)
      / 225000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (108188125989568795124124077 : ℝ)
      / 75000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (2842497096087444757 : ℝ)
      / 45000000000000000000 * (s - (4 : ℝ)) ^ 6 + (125306055976279 : ℝ) / 120000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH0B3Low
    ring
  rw [key]
  positivity

private theorem fbScTailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH0B3_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact fbScTailH0B3_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact fbScTailH0B3_iv2 h1.le h2
  exact fbScTailH0B3_tail h2.le

private theorem fbScTailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH0B3 s := by
  rw [fbScTailH0B3_eq]
  exact le_trans (fbScTailH0B3_low_nonneg hs) (fbScTailH0B3_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fbScTailH1B0 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M

private def fbScTailH1B0Exact (s : ℝ) : ℝ :=
  ((1740653858620242919837177063060238439 : ℝ) / 6250000000000000000000000000000000
    + (-1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * Real.sqrt 2)
    + ((459409592619221071296010746359 : ℝ) / 1406250000000000000000000000
    + (-8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((24520320013016084825792134529 : ℝ) / 225000000000000000000000000
    + (-8884291416906198108102179 : ℝ) / 112500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((5136676264647626287 : ℝ) / 937500000000000000 + (-184337000710563197802767 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-10228915818578587049 : ℝ) / 4500000000000000000 + (3146107133829919 : ℝ) / 2250000000000000
    * Real.sqrt 2) * s ^ 4 + ((-34064275317 : ℝ) / 125000000000 + (874855400668963 : ℝ)
    / 2250000000000000 * Real.sqrt 2) * s ^ 5 + ((-6716018971 : ℝ) / 900000000000 + (13170461 : ℝ)
    / 450000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (18607 : ℝ) / 25200000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH1B0_eq (s : ℝ) : fbScTailH1B0 s = fbScTailH1B0Exact s := by
  simp only [fbScTailH1B0, fbScTailH1B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH1B0Low (s : ℝ) : ℝ :=
  (15553671441053227204277930037690409551510701 : ℝ) / 468750000000000000000000000000000000000000
    + (6603304646780343971767828665139078936972057 : ℝ) / 218750000000000000000000000000000000000000
    * s - (15206270370846488593256582006521301 : ℝ) / 5625000000000000000000000000000000 * s ^ 2
    - (6870582805089357018638785384555273 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    - (66519053195801343382145197 : ℝ) / 225000000000000000000000000 * s ^ 4
    + (20802513901089594844124077 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (1526783508336515257 : ℝ) / 45000000000000000000 * s ^ 6 + (125306055976279 : ℝ)
    / 120000000000000000 * s ^ 7

private theorem fbScTailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH1B0Low s ≤ fbScTailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH1B0Exact s - fbScTailH1B0Low s =
      (1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (8884291416906198108102179 : ℝ) / 112500000000000000000000 * fsGapHi * s ^ 2
      + (184337000710563197802767 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (3146107133829919 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (874855400668963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (13170461 : ℝ) / 450000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH1B0Exact fbScTailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (1626280089719089684120108101375221 : ℝ) / 9375000000000000000000000000000 * fsGapHi
      + (8255382402973082765727514842875273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (8884291416906198108102179 : ℝ) / 112500000000000000000000 * fsGapHi * s ^ 2
      + (184337000710563197802767 : ℝ) / 22500000000000000000000 * fsGapHi * s ^ 3
      + (3146107133829919 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (874855400668963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (13170461 : ℝ) / 450000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH1B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH1B0Low s =
      (15553671441053227204277930037690409551510701 : ℝ)
      / 468750000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (960229040015018452162653431801002436133186059 : ℝ)
      / 3281250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (10318509722169933521688398551750924131181129921 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (3866649904598340852992430385698618588054528437 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (4056626284951481207442409577784165119382013567 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (11771227221234546886859701452289521447128496091 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (1150872545622081355662260083303956951678994609 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (397037733372145818367249545189497487909209851 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH1B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH1B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH1B0Low s =
      (397037733372145818367249545189497487909209851 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (135699298998578281075707227751877121973789529 : ℝ)
      / 546875000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (6166060341244428338126955248672717817825862261 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (408640962209347791121993502258715979713924163 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (1206682156740920631676022920341440406519439217 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (1215251771668073563199628130940870511774772673 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (55387561599078763890559742983534666121880483 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (511427314872692560668952352410213750759921 : ℝ)
      / 102539062500000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B0_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH1B0Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH1B0Low s =
      (511427314872692560668952352410213750759921 : ℝ) / 102539062500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (62956752265729975508011424929171761974803159 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (286398378884516717726617894747980384257228063 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (140633840662154109032775069252535607833964869 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (243095922643927383526302613803475815041409293 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (5865345664915613377596424846192463515238139211 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1754537425210646133136625119877069415246561151 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (92130425629326802511265702375887055692966109 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH1B0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH1B0Low s =
      (92130425629326802511265702375887055692966109 : ℝ)
      / 1093750000000000000000000000000000000000000
      + (459028392845259258387297801985349135632748513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (1270598289331785974049223518120162319 : ℝ) / 5625000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (97116707270637487360687383655444727 : ℝ)
      / 1125000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (3540057425973764455665299423 : ℝ)
      / 225000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (108188125989568795124124077 : ℝ)
      / 75000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (2842497096087444757 : ℝ)
      / 45000000000000000000 * (s - (4 : ℝ)) ^ 6 + (125306055976279 : ℝ) / 120000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH1B0Low
    ring
  rw [key]
  positivity

private theorem fbScTailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH1B0_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact fbScTailH1B0_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact fbScTailH1B0_iv2 h1.le h2
  exact fbScTailH1B0_tail h2.le

private theorem fbScTailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B0 s := by
  rw [fbScTailH1B0_eq]
  exact le_trans (fbScTailH1B0_low_nonneg hs) (fbScTailH1B0_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fbScTailH1B1 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbScTailH1B1Exact (s : ℝ) : ℝ :=
  ((46992489481073687509638523936221937853 : ℝ) / 56250000000000000000000000000000000
    + (-14634721097063347252245771584876989 : ℝ) / 28125000000000000000000000000000 * Real.sqrt 2)
    + ((1378213785669479884917627239077 : ℝ) / 1406250000000000000000000000
    + (-2751701638627052761310175475125091 : ℝ) / 4375000000000000000000000000000 * Real.sqrt 2) * s
    + ((19861156753114962284544082507 : ℝ) / 62500000000000000000000000
    + (-12967048294023218958613003 : ℝ) / 56250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((21622517740661546251 : ℝ) / 1406250000000000000 + (-252776139959709805319429 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-20516068827490244977 : ℝ) / 4500000000000000000 + (7223985856128703 : ℝ) / 2250000000000000
    * Real.sqrt 2) * s ^ 4 + ((-128088662383 : ℝ) / 375000000000 + (1519592045130779 : ℝ)
    / 2250000000000000 * Real.sqrt 2) * s ^ 5 + ((-176169067 : ℝ) / 37500000000 + (1069079 : ℝ)
    / 37500000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (13003 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH1B1_eq (s : ℝ) : fbScTailH1B1 s = fbScTailH1B1Exact s := by
  simp only [fbScTailH1B1, fbScTailH1B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH1B1Low (s : ℝ) : ℝ :=
  (15553464907895253781632138220946132104010701 : ℝ) / 156250000000000000000000000000000000000000
    + (178327100300930374868972542038996191345745539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (23156724182030604490258725005981357 : ℝ)
    / 2812500000000000000000000000000000 * s ^ 2 - (3074988390863238390730099331958017 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 - (4177564163885512166229389 : ℝ)
    / 225000000000000000000000000 * s ^ 4 + (15338841168839030912479847 : ℝ)
    / 25000000000000000000000000 * s ^ 5 + (133573695404495723 : ℝ) / 3750000000000000000 * s ^ 6
    + (87566756911891 : ℝ) / 125000000000000000 * s ^ 7

private theorem fbScTailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH1B1Low s ≤ fbScTailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH1B1Exact s - fbScTailH1B1Low s =
      (14634721097063347252245771584876989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (2751701638627052761310175475125091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (12967048294023218958613003 : ℝ) / 56250000000000000000000 * fsGapHi * s ^ 2
      + (252776139959709805319429 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (7223985856128703 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (1519592045130779 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1069079 : ℝ) / 37500000 * fsGapLo * s ^ 6
      + (13003 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    unfold fbScTailH1B1Exact fbScTailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14634721097063347252245771584876989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (2751701638627052761310175475125091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (12967048294023218958613003 : ℝ) / 56250000000000000000000 * fsGapHi * s ^ 2
      + (252776139959709805319429 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (7223985856128703 : ℝ) / 2250000000000000 * fsGapLo * s ^ 4 + (1519592045130779 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1069079 : ℝ) / 37500000 * fsGapLo * s ^ 6
      + (13003 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH1B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH1B1Low s =
      (15553464907895253781632138220946132104010701 : ℝ)
      / 156250000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (8642349027391110666389498375827206171326174531 : ℝ)
      / 9843750000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (30952665952652814782374049238567765256350889763 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (11626397870028777676083998722638917572241085311 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (12309992801009172915742844846831720203698540701 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (36519883501808543824117292710089568655467988273 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (11171959146583785884002858277168852188613451481 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1361118187045995223687171758703462098010129553 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH1B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ fbScTailH1B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbScTailH1B1Low s =
      (1361118187045995223687171758703462098010129553 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (4352880695345528453356937163900962967399817283 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (23168989053748373797235326529001141446085086783 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (1651815565573354280168978818588509787314272489 : ℝ)
      / 492187500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (5402925719656431742474926412056092757985817651 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (6261898012670095364291742097865848194571818019 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (3011194441084685782958163708584398085943273041 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (3021546339010282177027178763183826559779763 : ℝ)
      / 102539062500000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B1_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (7 : ℝ) / 2) :
    0 ≤ fbScTailH1B1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (7 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH1B1Low s =
      (3021546339010282177027178763183826559779763 : ℝ) / 102539062500000000000000000000000000000000
      * ((7 : ℝ) / 2 - s) ^ 7 + (3080242978360043085928628677994196258572729167 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((7 : ℝ) / 2 - s) ^ 6
      + (3286308215204601613829417230104969985702185293 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((7 : ℝ) / 2 - s) ^ 5
      + (1422287305520046030846559380641899297405184557 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((7 : ℝ) / 2 - s) ^ 4
      + (201884149075040132060663367604953596189728063 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((7 : ℝ) / 2 - s) ^ 3
      + (1150677643202888232988319151118646998712919841 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((7 : ℝ) / 2 - s) ^ 2
      + (95742686714273017826393387112239486108183821 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((7 : ℝ) / 2 - s)
      + (5652091573360361184677297570349403225920313 : ℝ)
      / 2812500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold fbScTailH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B1_iv3 {s : ℝ} (hl : (7 : ℝ) / 2 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH1B1Low s := by
  have hy : 0 ≤ s - (7 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * fbScTailH1B1Low s =
      (5652091573360361184677297570349403225920313 : ℝ)
      / 2812500000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (5033605566121796672855394273191146443386431 : ℝ)
      / 273437500000000000000000000000000000000000 * (s - (7 : ℝ) / 2) * ((4 : ℝ) - s) ^ 6
      + (2176283007196228181745128831790348428957652181 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (78423005873351394127446899372261000590626579 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (2471123524542917696709709346203165227235006117 : ℝ)
      / 3937500000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (2969192943410015850934561138802428029879050359 : ℝ)
      / 4921875000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (5935139111908619976140775027505618403817461507 : ℝ)
      / 19687500000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 6 * ((4 : ℝ) - s)
      + (604671293789329426500758346585637037467584943 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 7 := by
    unfold fbScTailH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * fbScTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH1B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH1B1Low s =
      (604671293789329426500758346585637037467584943 : ℝ)
      / 9843750000000000000000000000000000000000000
      + (168683933409466132991322788312886674715248513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (949789395051531119957397112441575583 : ℝ) / 2812500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (75004601625025999562087975644125949 : ℝ)
      / 562500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (5033344223920622975280143071 : ℝ)
      / 225000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (42595118498037421792479847 : ℝ)
      / 25000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (207129771210484163 : ℝ)
      / 3750000000000000000 * (s - (4 : ℝ)) ^ 6 + (87566756911891 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH1B1Low
    ring
  rw [key]
  positivity

private theorem fbScTailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH1B1_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact fbScTailH1B1_iv1 h0.le h1
  rcases le_or_gt s ((7 : ℝ) / 2) with h2 | h2
  · exact fbScTailH1B1_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact fbScTailH1B1_iv3 h2.le h3
  exact fbScTailH1B1_tail h3.le

private theorem fbScTailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B1 s := by
  rw [fbScTailH1B1_eq]
  exact le_trans (fbScTailH1B1_low_nonneg hs) (fbScTailH1B1_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fbScTailH1B2 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbScTailH1B2Exact (s : ℝ) : ℝ :=
  ((46987323872082033763221105919817437853 : ℝ) / 56250000000000000000000000000000000
    + (-14632921176454875495931820257376989 : ℝ) / 28125000000000000000000000000000 * Real.sqrt 2)
    + ((1378198770297827130322222239077 : ℝ) / 1406250000000000000000000000
    + (-24764481842198930349909364023625819 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((347193211694492259923059952317 : ℝ) / 1125000000000000000000000000
    + (-1008606015212337013085819 : ℝ) / 4500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((40250711193047298421 : ℝ) / 2812500000000000000 + (-91608558117802205773883 : ℝ)
    / 4500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-461366793563482939 : ℝ) / 187500000000000000 + (161854704554651 : ℝ) / 70312500000000
    * Real.sqrt 2) * s ^ 4 + ((-237946501 : ℝ) / 7812500000 + (27855336336361 : ℝ) / 93750000000000
    * Real.sqrt 2) * s ^ 5 + ((-40481893 : ℝ) / 9375000000 + (16133 : ℝ) / 4687500 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (6469 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fbScTailH1B2_eq (s : ℝ) : fbScTailH1B2 s = fbScTailH1B2Exact s := by
  simp only [fbScTailH1B2, fbScTailH1B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH1B2Low (s : ℝ) : ℝ :=
  (46659772517683780453157403935429313969532103 : ℝ) / 468750000000000000000000000000000000000000
    + (178364974089409267312570054409196001393245539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (1880572951668327985449247769094461 : ℝ)
    / 225000000000000000000000000000000 * s ^ 2 - (3257646370569832382505244109766077 : ℝ)
    / 225000000000000000000000000000000 * s ^ 3 + (620939674758563921523143 : ℝ)
    / 781250000000000000000000 * s ^ 4 + (1217934547308653145744519 : ℝ) / 3125000000000000000000000
    * s ^ 5 + (257456090171521 : ℝ) / 468750000000000000 * s ^ 6 + (43564512071293 : ℝ)
    / 31250000000000000 * s ^ 7

private theorem fbScTailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH1B2Low s ≤ fbScTailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH1B2Exact s - fbScTailH1B2Low s =
      (14632921176454875495931820257376989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (24764481842198930349909364023625819 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (1008606015212337013085819 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (91608558117802205773883 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 3
      + (161854704554651 : ℝ) / 70312500000000 * fsGapLo * s ^ 4 + (27855336336361 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (16133 : ℝ) / 4687500 * fsGapLo * s ^ 6
      + (6469 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    unfold fbScTailH1B2Exact fbScTailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (14632921176454875495931820257376989 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (24764481842198930349909364023625819 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (1008606015212337013085819 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 2
      + (91608558117802205773883 : ℝ) / 4500000000000000000000 * fsGapHi * s ^ 3
      + (161854704554651 : ℝ) / 70312500000000 * fsGapLo * s ^ 4 + (27855336336361 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (16133 : ℝ) / 4687500 * fsGapLo * s ^ 6
      + (6469 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbScTailH1B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH1B2Low s =
      (46659772517683780453157403935429313969532103 : ℝ)
      / 468750000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (8642636300993608399739838922600069167453674531 : ℝ)
      / 9843750000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (30949757859121145821143000040484556869158389763 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (11652800270299948081762254563508833130318585311 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (12448280294518683854424048610718386299251040701 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (37697957867756406995758971472079659219550488273 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (11976104694973113900736200008229708062115951481 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1544280250435997112965665372726317982292629553 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH1B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH1B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbScTailH1B2Low s =
      (1544280250435997112965665372726317982292629553 : ℝ)
      / 9843750000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (3214606270376948560261038403312914563326954087 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (23704242564702797676040462682333872986739952953 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (5714073125732601654336755107358242402845773041 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (374917629543751671226417659599552502419803159 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (4168445827590517497795649841902567887132051463 : ℝ)
      / 9843750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (60983793390876737893415335989918592738126579 : ℝ)
      / 1093750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (95932179622617906244373390772265773741694981 : ℝ)
      / 3281250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbScTailH1B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbScTailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH1B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH1B2Low s =
      (95932179622617906244373390772265773741694981 : ℝ)
      / 3281250000000000000000000000000000000000000
      + (48857387718569513003036772743610463797748513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (7907483772237830565653423219542523 : ℝ) / 45000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (16602864460257950925250257714233923 : ℝ)
      / 225000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (4626603761681423025122869 : ℝ)
      / 390625000000000000000000 * (s - (4 : ℝ)) ^ 4 + (2722895127331541305744519 : ℝ)
      / 3125000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (18554551160114581 : ℝ) / 468750000000000000
      * (s - (4 : ℝ)) ^ 6 + (43564512071293 : ℝ) / 31250000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH1B2Low
    ring
  rw [key]
  positivity

private theorem fbScTailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbScTailH1B2_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbScTailH1B2_iv1 h0.le h1
  exact fbScTailH1B2_tail h1.le

private theorem fbScTailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B2 s := by
  rw [fbScTailH1B2_eq]
  exact le_trans (fbScTailH1B2_low_nonneg hs) (fbScTailH1B2_low_le hs)

/-- Scalar tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fbScTailH1B3 (q : ℝ) : ℝ :=
  let X := (17 : ℝ) / 5 + q
  let L := (-9 : ℝ) / 4
  let U := q ^ 2 + ((-56 : ℝ) / 25)
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbScTailH1B3Exact (s : ℝ) : ℝ :=
  ((15660719118720564459304675551137645951 : ℝ) / 56250000000000000000000000000000000
    + (-4877040348603563858546372976625663 : ℝ) / 28125000000000000000000000000000 * Real.sqrt 2)
    + ((153131525749189438900201915453 : ℝ) / 468750000000000000000000000
    + (-8254549497551089201345299590375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((28073497745923731513806784959 : ℝ) / 281250000000000000000000000
    + (-510334079680503782376353 : ℝ) / 7031250000000000000000 * Real.sqrt 2) * s ^ 2
    + ((620785225283354239 : ℝ) / 140625000000000000 + (-34206878811507404008331 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-49083622499167663 : ℝ) / 281250000000000000
    + (68833773981253 : ℝ) / 140625000000000 * Real.sqrt 2) * s ^ 4 + ((452325137 : ℝ) / 11718750000
    + (1484548053803 : ℝ) / 140625000000000 * Real.sqrt 2) * s ^ 5 + ((-33544627 : ℝ) / 7031250000
    + (7922 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (3229 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem fbScTailH1B3_eq (s : ℝ) : fbScTailH1B3 s = fbScTailH1B3Exact s := by
  simp only [fbScTailH1B3, fbScTailH1B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbScTailH1B3Low (s : ℝ) : ℝ :=
  (15553049234843985448227553997781327209010701 : ℝ) / 468750000000000000000000000000000000000000
    + (59467615607907396106663783793951520480248513 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (110466295448837435901982300152223 : ℝ)
    / 39062500000000000000000000000000 * s ^ 2 - (1177221146529432840018383735409389 : ℝ)
    / 281250000000000000000000000000000 * s ^ 3 + (7280384546381539122624961 : ℝ)
    / 14062500000000000000000000 * s ^ 4 + (250912321189273035206437 : ℝ)
    / 4687500000000000000000000 * s ^ 5 - (278445682945243 : ℝ) / 175781250000000000 * s ^ 6
    + (21745217109013 : ℝ) / 23437500000000000 * s ^ 7

private theorem fbScTailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbScTailH1B3Low s ≤ fbScTailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbScTailH1B3Exact s - fbScTailH1B3Low s =
      (4877040348603563858546372976625663 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (8254549497551089201345299590375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (510334079680503782376353 : ℝ) / 7031250000000000000000 * fsGapHi * s ^ 2
      + (34206878811507404008331 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (68833773981253 : ℝ) / 140625000000000 * fsGapLo * s ^ 4 + (1484548053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (7922 : ℝ) / 3515625 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fbScTailH1B3Exact fbScTailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (4877040348603563858546372976625663 : ℝ) / 28125000000000000000000000000000 * fsGapHi
      + (8254549497551089201345299590375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (510334079680503782376353 : ℝ) / 7031250000000000000000 * fsGapHi * s ^ 2
      + (34206878811507404008331 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (68833773981253 : ℝ) / 140625000000000 * fsGapLo * s ^ 4 + (1484548053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (7922 : ℝ) / 3515625 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbScTailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbScTailH1B3Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fbScTailH1B3Low s =
      (15553049234843985448227553997781327209010701 : ℝ)
      / 468750000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (3475650549680213783022726113552885509329543307 : ℝ)
      / 9843750000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (4516536160755124191303737578027328206934513567 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (4881559997101611173404248917633776920539483827 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (4304255967216803179150902821148825378144454087 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (2958940913568613932161194621189067307749424347 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (525566602484321761037148778603698812451464869 : ℝ)
      / 3281250000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (363563811427874977302397244301643784994194981 : ℝ)
      / 9843750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbScTailH1B3Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fbScTailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbScTailH1B3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbScTailH1B3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbScTailH1B3Low s =
      (363563811427874977302397244301643784994194981 : ℝ)
      / 9843750000000000000000000000000000000000000
      + (48412343627107977900266718715020502880248513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (2623312476180589516802547611248193 : ℝ) / 58593750000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (5329049176618900913203398984590611 : ℝ)
      / 281250000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (46214538499702727635011181 : ℝ)
      / 14062500000000000000000000 * (s - (4 : ℝ)) ^ 4 + (511328557943330371735479 : ℝ)
      / 1562500000000000000000000 * (s - (4 : ℝ)) ^ 5 + (4288049909947487 : ℝ) / 175781250000000000
      * (s - (4 : ℝ)) ^ 6 + (21745217109013 : ℝ) / 23437500000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fbScTailH1B3Low
    ring
  rw [key]
  positivity

private theorem fbScTailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B3Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fbScTailH1B3_iv0 hs h0
  exact fbScTailH1B3_tail h0.le

private theorem fbScTailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbScTailH1B3 s := by
  rw [fbScTailH1B3_eq]
  exact le_trans (fbScTailH1B3_low_nonneg hs) (fbScTailH1B3_low_le hs)

/-- Spin-2 paired test polynomial -/
private def fbS2PairVal (s : ℝ) : ℝ :=
  let D := (307 : ℝ) / 100 + s
  let C2 := D * (D - 3) + (6 : ℝ)
  fbPair_c0 D 1 + fbPair_c1 D 1 * C2 + fbPair_c2 D 1 * C2 ^ 2 + fbPair_c3 D 1 * C2 ^ 3

private def fbS2PairValExact (s : ℝ) : ℝ :=
  ((913414268272295767953568579738589921159 : ℝ) / 28125000000000000000000000000000000
    + (-322940700085660552432070998544223850703 : ℝ) / 14062500000000000000000000000000000
    * Real.sqrt 2) + ((122582640672767956147072788884845219 : ℝ) / 4921875000000000000000000000000
    + (-346375935782237736114516738187715857 : ℝ) / 19687500000000000000000000000000 * Real.sqrt
    2) * s + ((744047565802280922473530270631 : ℝ) / 140625000000000000000000000
    + (-262012782320271547867919982127 : ℝ) / 70312500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((119503530321688602496193 : ℝ) / 703125000000000000000 + (-332763987383381599718179 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-423212604528910463 : ℝ) / 15625000000000000
    + (1354518375155947439 : ℝ) / 70312500000000000 * Real.sqrt 2) * s ^ 4
    + ((-11673638556403 : ℝ) / 5859375000000 + (34137591775009 : ℝ) / 23437500000000 * Real.sqrt
    2) * s ^ 5 + ((-122885027 : ℝ) / 390625000 + (399827731 : ℝ) / 1757812500 * Real.sqrt 2) * s ^ 6
    + ((-25832 : ℝ) / 1640625 + (6458 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fbS2PairVal_eq (s : ℝ) : fbS2PairVal s = fbS2PairValExact s := by
  simp only [fbS2PairVal, fbS2PairValExact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, fbPhiA_c0,
    fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2PairValLow (s : ℝ) : ℝ :=
  (811525735148319319502849217735232455132343 : ℝ) / 703125000000000000000000000000000000000000000
    + (8016943762788064495234326579890811946922339 : ℝ) / 328125000000000000000000000000000000000000
    * s + (24695877114895890625288727848156673629 : ℝ) / 1171875000000000000000000000000000000
    * s ^ 2 + (370738862876447151819143618174699 : ℝ) / 140625000000000000000000000000000 * s ^ 3
    + (370717874827314950022275681 : ℝ) / 2343750000000000000000000000 * s ^ 4
    + (158329104925628942881133 : ℝ) / 2343750000000000000000000 * s ^ 5 + (415305943060802749 : ℝ)
    / 58593750000000000000 * s ^ 6 + (78348677867819 : ℝ) / 82031250000000000 * s ^ 7

private theorem fbS2PairVal_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2PairValLow s ≤ fbS2PairValExact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2PairValExact s - fbS2PairValLow s =
      (322940700085660552432070998544223850703 : ℝ) / 14062500000000000000000000000000000 * fsGapHi
      + (346375935782237736114516738187715857 : ℝ) / 19687500000000000000000000000000 * fsGapHi * s
      + (262012782320271547867919982127 : ℝ) / 70312500000000000000000000 * fsGapHi * s ^ 2
      + (332763987383381599718179 : ℝ) / 2812500000000000000000 * fsGapHi * s ^ 3
      + (1354518375155947439 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (34137591775009 : ℝ)
      / 23437500000000 * fsGapLo * s ^ 5 + (399827731 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fbS2PairValExact fbS2PairValLow fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (322940700085660552432070998544223850703 : ℝ) / 14062500000000000000000000000000000 * fsGapHi
      + (346375935782237736114516738187715857 : ℝ) / 19687500000000000000000000000000 * fsGapHi * s
      + (262012782320271547867919982127 : ℝ) / 70312500000000000000000000 * fsGapHi * s ^ 2
      + (332763987383381599718179 : ℝ) / 2812500000000000000000 * fsGapHi * s ^ 3
      + (1354518375155947439 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (34137591775009 : ℝ)
      / 23437500000000 * fsGapLo * s ^ 5 + (399827731 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2PairVal_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbS2PairValLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbS2PairValLow s =
      (811525735148319319502849217735232455132343 : ℝ)
      / 703125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (120293921202843235075170538310031205594136569807 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (91707435201839483126363218665270909292857218269 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (51902232223242560069016333110692942915956304423 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (77670905329044401238120658380505041521026869423 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (973893884890606175825675948280002283215476909807 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (1295116954178781209779645518547890107822311994807 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (238108966482575755349647260471358820072821011401 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2PairValLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbS2PairValLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2PairVal_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbS2PairValLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbS2PairValLow s =
      (238108966482575755349647260471358820072821011401 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (24776387413283271844525686983441442179162339 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (36016244222195745509939810345524148629 : ℝ) / 1171875000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (579344221729367777505169581614699 : ℝ)
      / 140625000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (1489895643159760313827940681 : ℝ)
      / 2343750000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (305011737980913002641133 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (807049332399897749 : ℝ)
      / 58593750000000000000 * (s - (1 : ℝ)) ^ 6 + (78348677867819 : ℝ) / 82031250000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbS2PairValLow
    ring
  rw [key]
  positivity

private theorem fbS2PairVal_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2PairValLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbS2PairVal_iv0 hs h0
  exact fbS2PairVal_tail h0.le

private theorem fbS2PairVal_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2PairVal s := by
  rw [fbS2PairVal_eq]
  exact le_trans (fbS2PairVal_low_nonneg hs) (fbS2PairVal_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fbS2TailH0B0 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L

private def fbS2TailH0B0Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 56250000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * Real.sqrt 2)
    + ((7874128045735850545305702360863 : ℝ) / 9375000000000000000000000000
    + (-23069731798644471752201555370175273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((82385812673356372580742502727 : ℝ) / 562500000000000000000000000
    + (-3512937478607040213754349 : ℝ) / 25000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-319949863338689851553 : ℝ) / 9375000000000000000 + (38307888131193636794779 : ℝ)
    / 2250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-14840345337183213737 : ℝ) / 1125000000000000000 + (50428776704377123 : ℝ)
    / 3750000000000000 * Real.sqrt 2) * s ^ 4 + ((-851226224823 : ℝ) / 625000000000
    + (1359316036618267 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((-559649063 : ℝ) / 12500000000 + (23250513 : ℝ) / 125000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (45859 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH0B0_eq (s : ℝ) : fbS2TailH0B0 s = fbS2TailH0B0Exact s := by
  simp only [fbS2TailH0B0, fbS2TailH0B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH0B0Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ)
    / 28125000000000000000000000000000000000000000
    + (22290510098920451925485384389610378284048513 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (587903468250457369763804503538505779 : ℝ)
    / 11250000000000000000000000000000000 * s ^ 2 - (251249247337764104009996464368153 : ℝ)
    / 25000000000000000000000000000000 * s ^ 3 + (6554772647534318109928498453 : ℝ)
    / 1125000000000000000000000000 * s ^ 4 + (38541985739729624729527093 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (2728470018665999581 : ℝ) / 12500000000000000000 * s ^ 6
    + (926491710810369 : ℝ) / 125000000000000000 * s ^ 7

private theorem fbS2TailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH0B0Low s ≤ fbS2TailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH0B0Exact s - fbS2TailH0B0Low s =
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (23069731798644471752201555370175273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (3512937478607040213754349 : ℝ) / 25000000000000000000000 * fsGapHi * s ^ 2
      + (38307888131193636794779 : ℝ) / 2250000000000000000000 * fsGapLo * s ^ 3
      + (50428776704377123 : ℝ) / 3750000000000000 * fsGapLo * s ^ 4 + (1359316036618267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (23250513 : ℝ) / 125000000 * fsGapLo * s ^ 6
      + (45859 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH0B0Exact fbS2TailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (23069731798644471752201555370175273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (3512937478607040213754349 : ℝ) / 25000000000000000000000 * fsGapHi * s ^ 2
      + (38307888131193636794779 : ℝ) / 2250000000000000000000 * fsGapLo * s ^ 3
      + (50428776704377123 : ℝ) / 3750000000000000 * fsGapLo * s ^ 4 + (1359316036618267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (23250513 : ℝ) / 125000000 * fsGapLo * s ^ 6
      + (45859 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbS2TailH0B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbS2TailH0B0Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 28125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (16730536940159791383294628719488102323198835993 : ℝ)
      / 21875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (448123339719607498955734011931138025079083125711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (48116302074094076800022137370003768152699742179 : ℝ)
      / 13125000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (135331910886784037364148635888763968229004077837 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (367564422112702194103771811797402476092226787411 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (106657793491127587902179848623807034888313780437 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (12750615676626342492805526323974679403816947391 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbS2TailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B0_iv1 {s : ℝ} (hl : (1 : ℝ) ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH0B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbS2TailH0B0Low s =
      (12750615676626342492805526323974679403816947391 : ℝ)
      / 196875000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (7983425109071245221899724434648719640569275893 : ℝ)
      / 21875000000000000000000000000000000000000000 * (s - (1 : ℝ)) * ((2 : ℝ) - s) ^ 6
      + (158722617055783908673277839525591127353085003011 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2 * ((2 : ℝ) - s) ^ 5
      + (33937889336164475614346278362938611909433185637 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 * ((2 : ℝ) - s) ^ 4
      + (1914284455077225626835067966939816018370892993 : ℝ)
      / 4375000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4 * ((2 : ℝ) - s) ^ 3
      + (18211606373231516292317008507019194731228664711 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5 * ((2 : ℝ) - s) ^ 2
      + (5043346882776060227008396311187933169647739537 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 * ((2 : ℝ) - s)
      + (969653427470296523566300146498243236573932897 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbS2TailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fbS2TailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fbS2TailH0B0Low s =
      (969653427470296523566300146498243236573932897 : ℝ)
      / 65625000000000000000000000000000000000000000
      + (153193750941001667678839067652751747984048513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (2802268057554504909425345135387481121 : ℝ) / 11250000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (35518443463340182655248633985486623 : ℝ)
      / 225000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (46748461303410620565044754253 : ℝ)
      / 1125000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (99328241631928266587527093 : ℝ)
      / 18750000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (4025558413800516181 : ℝ)
      / 12500000000000000000 * (s - (2 : ℝ)) ^ 6 + (926491710810369 : ℝ) / 125000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B0Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbS2TailH0B0_iv0 hs h0
  rcases le_or_gt s ((2 : ℝ)) with h1 | h1
  · exact fbS2TailH0B0_iv1 h0.le h1
  exact fbS2TailH0B0_tail h1.le

private theorem fbS2TailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B0 s := by
  rw [fbS2TailH0B0_eq]
  exact le_trans (fbS2TailH0B0_low_nonneg hs) (fbS2TailH0B0_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fbS2TailH0B1 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbS2TailH0B1Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 18750000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * Real.sqrt 2)
    + ((139151351856878781107579848244521 : ℝ) / 56250000000000000000000000000
    + (-22529789264372265777467398478525273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((502892045431447384716965883553 : ℝ) / 1125000000000000000000000000
    + (-929573481567444275058641527 : ℝ) / 2250000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-2080629758504195079853 : ℝ) / 28125000000000000000 + (740942099326088097532813 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-8159555083236583451 : ℝ) / 281250000000000000 + (41788978781156429 : ℝ) / 1406250000000000
    * Real.sqrt 2) * s ^ 4 + ((-10119129865909 : ℝ) / 3750000000000 + (693122718522319 : ℝ)
    / 140625000000000 * Real.sqrt 2) * s ^ 5 + ((-5630521579 : ℝ) / 75000000000 + (250597721 : ℝ)
    / 750000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (412903 : ℝ) / 52500000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH0B1_eq (s : ℝ) : fbS2TailH0B1 s = fbS2TailH0B1Exact s := by
  simp only [fbS2TailH0B1, fbS2TailH0B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH0B1Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ) / 9375000000000000000000000000000000000000000
    + (91007284704970098821645198064302261271195539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (15441566699928993251444312509803647713 : ℝ)
    / 112500000000000000000000000000000000 * s ^ 2 - (61665344100550263919406451930295319 : ℝ)
    / 2250000000000000000000000000000000 * s ^ 3 + (1830076513372065682931797673 : ℝ)
    / 140625000000000000000000000 * s ^ 4 + (20025205964981334511451201 : ℝ)
    / 4687500000000000000000000 * s ^ 5 + (29809347994721335877 : ℝ) / 75000000000000000000 * s ^ 6
    + (2780633440682191 : ℝ) / 250000000000000000 * s ^ 7

private theorem fbS2TailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH0B1Low s ≤ fbS2TailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH0B1Exact s - fbS2TailH0B1Low s =
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (22529789264372265777467398478525273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (929573481567444275058641527 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (740942099326088097532813 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (41788978781156429 : ℝ) / 1406250000000000 * fsGapLo * s ^ 4 + (693122718522319 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (250597721 : ℝ) / 750000000 * fsGapLo * s ^ 6
      + (412903 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH0B1Exact fbS2TailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (22529789264372265777467398478525273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (929573481567444275058641527 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (740942099326088097532813 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (41788978781156429 : ℝ) / 1406250000000000 * fsGapLo * s ^ 4 + (693122718522319 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (250597721 : ℝ) / 750000000 * fsGapLo * s ^ 6
      + (412903 : ℝ) / 52500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH0B1Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 9375000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (463238801295632251535638399722156101495393125711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (1336229807810375861139792130436424127257896700533 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (382917600104040301355469388109010127352871341311 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (91775796134402370591023994639187003878703483037 : ℝ)
      / 13125000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (418124791477022083192661918496898051827048670733 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (22945153817132673069528226452103799611588664711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (3717361680743049532020069156413287711975396073 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B1_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fbS2TailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fbS2TailH0B1Low s =
      (3717361680743049532020069156413287711975396073 : ℝ)
      / 196875000000000000000000000000000000000000000
      + (1709098860038152030340143134882896873466171 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (51216923409975726421130573152707756587 : ℝ) / 112500000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (714167667054416420965326709413704681 : ℝ)
      / 2250000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (11629139719180061405029657973 : ℝ)
      / 140625000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (46761714630096787244201201 : ℝ)
      / 4687500000000000000000000 * (s - (2 : ℝ)) ^ 5 + (41488008445586538077 : ℝ)
      / 75000000000000000000 * (s - (2 : ℝ)) ^ 6 + (2780633440682191 : ℝ) / 250000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B1Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH0B1_iv0 hs h0
  exact fbS2TailH0B1_tail h0.le

private theorem fbS2TailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B1 s := by
  rw [fbS2TailH0B1_eq]
  exact le_trans (fbS2TailH0B1_low_nonneg hs) (fbS2TailH0B1_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fbS2TailH0B2 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbS2TailH0B2Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 18750000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * Real.sqrt 2)
    + ((34142099722628063099914263498377 : ℝ) / 14062500000000000000000000000
    + (-7329948910033353267577747195625091 : ℝ) / 4375000000000000000000000000000 * Real.sqrt 2) * s
    + ((63397222588723529706583081343 : ℝ) / 140625000000000000000000000
    + (-113150190318614613381058603 : ℝ) / 281250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1890954972808314598123 : ℝ) / 37500000000000000000 + (26433228965553566391391 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-92785622131744677317 : ℝ) / 4500000000000000000 + (322466829753156631 : ℝ)
    / 15000000000000000 * Real.sqrt 2) * s ^ 4 + ((-12818042569763 : ℝ) / 7500000000000
    + (7363018485412999 : ℝ) / 2250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-2003780901 : ℝ) / 50000000000 + (292002241 : ℝ) / 1500000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (137721 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH0B2_eq (s : ℝ) : fbS2TailH0B2 s = fbS2TailH0B2Exact s := by
  simp only [fbS2TailH0B2, fbS2TailH0B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH0B2Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ) / 9375000000000000000000000000000000000000000
    + (115143039113178841866834242959773387690245539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (184578269761199445571039670434311973 : ℝ)
    / 1562500000000000000000000000000000 * s ^ 2 - (1117619352666480609472837606348111 : ℝ)
    / 46875000000000000000000000000000 * s ^ 3 + (44025467083666906746729272641 : ℝ)
    / 4500000000000000000000000000 * s ^ 4 + (218915594370772639883174921 : ℝ)
    / 75000000000000000000000000 * s ^ 5 + (11761336747821109039 : ℝ) / 50000000000000000000 * s ^ 6
    + (2782384371759411 : ℝ) / 500000000000000000 * s ^ 7

private theorem fbS2TailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH0B2Low s ≤ fbS2TailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH0B2Exact s - fbS2TailH0B2Low s =
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (7329948910033353267577747195625091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (113150190318614613381058603 : ℝ) / 281250000000000000000000 * fsGapHi * s ^ 2
      + (26433228965553566391391 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (322466829753156631 : ℝ) / 15000000000000000 * fsGapLo * s ^ 4 + (7363018485412999 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (292002241 : ℝ) / 1500000000 * fsGapLo * s ^ 6
      + (137721 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH0B2Exact fbS2TailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (7329948910033353267577747195625091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (113150190318614613381058603 : ℝ) / 281250000000000000000000 * fsGapHi * s ^ 2
      + (26433228965553566391391 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (322466829753156631 : ℝ) / 15000000000000000 * fsGapLo * s ^ 4 + (7363018485412999 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (292002241 : ℝ) / 1500000000 * fsGapLo * s ^ 6
      + (137721 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH0B2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH0B2Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 9375000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (468065952177274000144676208701250326779203125711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (460085410680028261662108392660240592853252233511 : ℝ)
      / 65625000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (137861772604327422209316147757202380514433780437 : ℝ)
      / 13125000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (327218836917930632291080989990430666929350449111 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (211932333370762976761661658229531863091399556911 : ℝ)
      / 65625000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (33352956028098824135224655715823808036482888237 : ℝ)
      / 65625000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (926304334570095855843082975183334032753932897 : ℝ)
      / 21875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH0B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbS2TailH0B2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH0B2Low s =
      (926304334570095855843082975183334032753932897 : ℝ)
      / 21875000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (5551826023845201810184829241876221339182293437 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (45125553345241242811422699385846342907595988111 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (210526130918417870755715173109503774813645095911 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (614041613917018156287441011122641653815694203711 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (468107017381067568944269001657680224664581103837 : ℝ)
      / 21875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (2794462599711787902972030533318221529427792419311 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (726275011422836870152940065673349273456834503873 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbS2TailH0B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbS2TailH0B2Low s =
      (726275011422836870152940065673349273456834503873 : ℝ)
      / 196875000000000000000000000000000000000000000
      + (11447312401240350940492749631976116923850245539 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (5353100789758839237853133321726443627 : ℝ) / 1562500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (133686974704055511770298599801455667 : ℝ)
      / 140625000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (616861923016199755608939177841 : ℝ)
      / 4500000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (782555889629006879687174921 : ℝ)
      / 75000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (19552012988747459839 : ℝ)
      / 50000000000000000000 * (s - (4 : ℝ)) ^ 6 + (2782384371759411 : ℝ) / 500000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B2Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH0B2_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbS2TailH0B2_iv1 h0.le h1
  exact fbS2TailH0B2_tail h1.le

private theorem fbS2TailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B2 s := by
  rw [fbS2TailH0B2_eq]
  exact le_trans (fbS2TailH0B2_low_nonneg hs) (fbS2TailH0B2_low_le hs)

/-- Spin-2 tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fbS2TailH0B3 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbS2TailH0B3Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 56250000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * Real.sqrt 2)
    + ((8932363061609714912782283982833 : ℝ) / 11250000000000000000000000000
    + (-21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((33811472125010719619436754529 : ℝ) / 225000000000000000000000000
    + (-291792414056106251227718707 : ℝ) / 2250000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-393897630051883679531 : ℝ) / 37500000000000000000 + (63045782778999432677233 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-21286427079260707049 : ℝ) / 4500000000000000000 + (25626181520848849 : ℝ)
    / 5000000000000000 * Real.sqrt 2) * s ^ 4 + ((-5262354870547 : ℝ) / 15000000000000
    + (1610659197553963 : ℝ) / 2250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-6716018971 : ℝ) / 900000000000 + (1529729 : ℝ) / 40000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (18607 : ℝ) / 25200000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH0B3_eq (s : ℝ) : fbS2TailH0B3 s = fbS2TailH0B3Exact s := by
  simp only [fbS2TailH0B3, fbS2TailH0B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH0B3Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ)
    / 28125000000000000000000000000000000000000000
    + (5158473834125466107852714365009056078122057 : ℝ) / 218750000000000000000000000000000000000000
    * s - (3727103405381940527308588796851872133 : ℝ) / 112500000000000000000000000000000000 * s ^ 2
    - (1635315299720402462310237029727531 : ℝ) / 250000000000000000000000000000000 * s ^ 3
    + (11330377033425216604543790917 : ℝ) / 4500000000000000000000000000 * s ^ 4
    + (49615428365158186818039077 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (1678386389855627957 : ℝ) / 36000000000000000000 * s ^ 6 + (125306055976279 : ℝ)
    / 120000000000000000 * s ^ 7

private theorem fbS2TailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH0B3Low s ≤ fbS2TailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH0B3Exact s - fbS2TailH0B3Low s =
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (291792414056106251227718707 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (63045782778999432677233 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (25626181520848849 : ℝ) / 5000000000000000 * fsGapLo * s ^ 4 + (1610659197553963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1529729 : ℝ) / 40000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH0B3Exact fbS2TailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (291792414056106251227718707 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (63045782778999432677233 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (25626181520848849 : ℝ) / 5000000000000000 * fsGapLo * s ^ 4 + (1610659197553963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1529729 : ℝ) / 40000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH0B3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH0B3Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 28125000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (157631034352971916251238005893448184021004375237 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (474659137925519682044958553673430349953872233511 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (148051319040502303445836757372060991911243780437 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (126651609055990967765914956407124120740863483037 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (289565468922725009258661715854908442240449556911 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (65115353090768050755816380001280382869102888237 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (755334064763017613110580472192383143614644299 : ℝ)
      / 21875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH0B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B3_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbS2TailH0B3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH0B3Low s =
      (755334064763017613110580472192383143614644299 : ℝ)
      / 21875000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (30056739069372168496116759494959893226342293437 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (79213784794349715700463992816985504383885988111 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (51783460340803318689344473272289273692581698637 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (129047636350918765217151788883285520860201401237 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (874500542291032372810146162538421661712463311511 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (586412845637498563913268980410057683764440806437 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (51404849992214382684833951166124772446717167097 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH0B3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbS2TailH0B3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbS2TailH0B3Low s =
      (51404849992214382684833951166124772446717167097 : ℝ)
      / 65625000000000000000000000000000000000000000
      + (2465445020995017362341219970392812688083098513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (84932716853649585496438743363419460467 : ℝ) / 112500000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (52155729257238057329127307074272469 : ℝ)
      / 250000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (131746191469291315496190683317 : ℝ)
      / 4500000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (53283006537652724889346359 : ℝ)
      / 25000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (2730957260056371557 : ℝ)
      / 36000000000000000000 * (s - (4 : ℝ)) ^ 6 + (125306055976279 : ℝ) / 120000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbS2TailH0B3Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH0B3_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbS2TailH0B3_iv1 h0.le h1
  exact fbS2TailH0B3_tail h1.le

private theorem fbS2TailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH0B3 s := by
  rw [fbS2TailH0B3_eq]
  exact le_trans (fbS2TailH0B3_low_nonneg hs) (fbS2TailH0B3_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fbS2TailH1B0 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M

private def fbS2TailH1B0Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 56250000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * Real.sqrt 2)
    + ((8932363061609714912782283982833 : ℝ) / 11250000000000000000000000000
    + (-21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((33811472125010719619436754529 : ℝ) / 225000000000000000000000000
    + (-291792414056106251227718707 : ℝ) / 2250000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-393897630051883679531 : ℝ) / 37500000000000000000 + (63045782778999432677233 : ℝ)
    / 22500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-21286427079260707049 : ℝ) / 4500000000000000000 + (25626181520848849 : ℝ)
    / 5000000000000000 * Real.sqrt 2) * s ^ 4 + ((-5262354870547 : ℝ) / 15000000000000
    + (1610659197553963 : ℝ) / 2250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-6716018971 : ℝ) / 900000000000 + (1529729 : ℝ) / 40000000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (18607 : ℝ) / 25200000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH1B0_eq (s : ℝ) : fbS2TailH1B0 s = fbS2TailH1B0Exact s := by
  simp only [fbS2TailH1B0, fbS2TailH1B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH1B0Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ)
    / 28125000000000000000000000000000000000000000
    + (5158473834125466107852714365009056078122057 : ℝ) / 218750000000000000000000000000000000000000
    * s - (3727103405381940527308588796851872133 : ℝ) / 112500000000000000000000000000000000 * s ^ 2
    - (1635315299720402462310237029727531 : ℝ) / 250000000000000000000000000000000 * s ^ 3
    + (11330377033425216604543790917 : ℝ) / 4500000000000000000000000000 * s ^ 4
    + (49615428365158186818039077 : ℝ) / 75000000000000000000000000 * s ^ 5
    + (1678386389855627957 : ℝ) / 36000000000000000000 * s ^ 6 + (125306055976279 : ℝ)
    / 120000000000000000 * s ^ 7

private theorem fbS2TailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH1B0Low s ≤ fbS2TailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH1B0Exact s - fbS2TailH1B0Low s =
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (291792414056106251227718707 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (63045782778999432677233 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (25626181520848849 : ℝ) / 5000000000000000 * fsGapLo * s ^ 4 + (1610659197553963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1529729 : ℝ) / 40000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH1B0Exact fbS2TailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (21449904195827853827999084695225273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (291792414056106251227718707 : ℝ) / 2250000000000000000000000 * fsGapHi * s ^ 2
      + (63045782778999432677233 : ℝ) / 22500000000000000000000 * fsGapLo * s ^ 3
      + (25626181520848849 : ℝ) / 5000000000000000 * fsGapLo * s ^ 4 + (1610659197553963 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1529729 : ℝ) / 40000000 * fsGapLo * s ^ 6
      + (18607 : ℝ) / 25200000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH1B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH1B0Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 28125000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (157631034352971916251238005893448184021004375237 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (474659137925519682044958553673430349953872233511 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (148051319040502303445836757372060991911243780437 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (126651609055990967765914956407124120740863483037 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (289565468922725009258661715854908442240449556911 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (65115353090768050755816380001280382869102888237 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (755334064763017613110580472192383143614644299 : ℝ)
      / 21875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH1B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbS2TailH1B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH1B0Low s =
      (755334064763017613110580472192383143614644299 : ℝ)
      / 21875000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (30056739069372168496116759494959893226342293437 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (79213784794349715700463992816985504383885988111 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (51783460340803318689344473272289273692581698637 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (129047636350918765217151788883285520860201401237 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (874500542291032372810146162538421661712463311511 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (586412845637498563913268980410057683764440806437 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (51404849992214382684833951166124772446717167097 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbS2TailH1B0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbS2TailH1B0Low s =
      (51404849992214382684833951166124772446717167097 : ℝ)
      / 65625000000000000000000000000000000000000000
      + (2465445020995017362341219970392812688083098513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (84932716853649585496438743363419460467 : ℝ) / 112500000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (52155729257238057329127307074272469 : ℝ)
      / 250000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (131746191469291315496190683317 : ℝ)
      / 4500000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (53283006537652724889346359 : ℝ)
      / 25000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (2730957260056371557 : ℝ)
      / 36000000000000000000 * (s - (4 : ℝ)) ^ 6 + (125306055976279 : ℝ) / 120000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B0Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH1B0_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbS2TailH1B0_iv1 h0.le h1
  exact fbS2TailH1B0_tail h1.le

private theorem fbS2TailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B0 s := by
  rw [fbS2TailH1B0_eq]
  exact le_trans (fbS2TailH1B0_low_nonneg hs) (fbS2TailH1B0_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fbS2TailH1B1 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbS2TailH1B1Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 18750000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * Real.sqrt 2)
    + ((65701246478889597491905732745741 : ℝ) / 28125000000000000000000000000
    + (-20909961661555647853264927803575273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((253583191520266675465218992563 : ℝ) / 562500000000000000000000000
    + (-422776480893860300158921709 : ℝ) / 1125000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-472430807502987479063 : ℝ) / 37500000000000000000 + (-22328483387430233099429 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-34932940343819564977 : ℝ) / 4500000000000000000 + (138804437622122651 : ℝ)
    / 15000000000000000 * Real.sqrt 2) * s ^ 4 + ((-1484511020939 : ℝ) / 3750000000000
    + (2300936699910779 : ℝ) / 2250000000000000 * Real.sqrt 2) * s ^ 5
    + ((-176169067 : ℝ) / 37500000000 + (1630837 : ℝ) / 46875000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (13003 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH1B1_eq (s : ℝ) : fbS2TailH1B1 s = fbS2TailH1B1Exact s := by
  simp only [fbS2TailH1B1, fbS2TailH1B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH1B1Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ) / 9375000000000000000000000000000000000000000
    + (163414547929596327957212332750715640528345539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (1512164168247547180456112751640128457 : ℝ)
    / 18750000000000000000000000000000000 * s ^ 2 - (8665324314238830169207863741694051 : ℝ)
    / 562500000000000000000000000000000 * s ^ 3 + (23956795116884392880533472861 : ℝ)
    / 4500000000000000000000000000 * s ^ 4 + (78776975820176481025059541 : ℝ)
    / 75000000000000000000000000 * s ^ 5 + (208614046966480369 : ℝ) / 4687500000000000000 * s ^ 6
    + (87566756911891 : ℝ) / 125000000000000000 * s ^ 7

private theorem fbS2TailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH1B1Low s ≤ fbS2TailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH1B1Exact s - fbS2TailH1B1Low s =
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (20909961661555647853264927803575273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (422776480893860300158921709 : ℝ) / 1125000000000000000000000 * fsGapHi * s ^ 2
      + (22328483387430233099429 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (138804437622122651 : ℝ) / 15000000000000000 * fsGapLo * s ^ 4 + (2300936699910779 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1630837 : ℝ) / 46875000 * fsGapLo * s ^ 6
      + (13003 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH1B1Exact fbS2TailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (20909961661555647853264927803575273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (422776480893860300158921709 : ℝ) / 1125000000000000000000000 * fsGapHi * s ^ 2
      + (22328483387430233099429 : ℝ) / 11250000000000000000000 * fsGapHi * s ^ 3
      + (138804437622122651 : ℝ) / 15000000000000000 * fsGapLo * s ^ 4 + (2300936699910779 : ℝ)
      / 2250000000000000 * fsGapLo * s ^ 5 + (1630837 : ℝ) / 46875000 * fsGapLo * s ^ 6
      + (13003 : ℝ) / 26250000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH1B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH1B1Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 9375000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (477720253940557497362751826659438777346823125711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (163077621723670367475936238228873369018164077837 : ℝ)
      / 21875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (474722596430025302071723620495490969804161341311 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (144230272472663388801004942197080899011943483037 : ℝ)
      / 13125000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (367198604474624522002176968827606620189499556911 : ℝ)
      / 65625000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (290633250460186792622254703554854070705168664711 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (32451300486040828528641196395399482860405396073 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH1B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbS2TailH1B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH1B1Low s =
      (32451300486040828528641196395399482860405396073 : ℝ)
      / 196875000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (163684956344384806778722045980738689340506880311 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (113302016243020550315111653679375857460175988111 : ℝ)
      / 65625000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (100174631125801851746897541858519215821845095911 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (160244204187687930195515742157520095865514203711 : ℝ)
      / 39375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (114893344145933067659414547002756609677061103837 : ℝ)
      / 21875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (80446052679092005103435294087022194084316935479 : ℝ)
      / 21875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (199012288436771939160131836706183025784074503873 : ℝ)
      / 196875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbS2TailH1B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbS2TailH1B1Low s =
      (199012288436771939160131836706183025784074503873 : ℝ)
      / 196875000000000000000000000000000000000000000
      + (3345357724727877640950026050800407168648345539 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (20695507376539048945523657456082251143 : ℝ) / 18750000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (56451482052160187540110177060101983 : ℝ)
      / 187500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (173615225799548137368204922061 : ℝ)
      / 4500000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (176538228048742168321059541 : ℝ)
      / 75000000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (300559141723965919 : ℝ)
      / 4687500000000000000 * (s - (4 : ℝ)) ^ 6 + (87566756911891 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B1Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH1B1_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbS2TailH1B1_iv1 h0.le h1
  exact fbS2TailH1B1_tail h1.le

private theorem fbS2TailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B1 s := by
  rw [fbS2TailH1B1_eq]
  exact le_trans (fbS2TailH1B1_low_nonneg hs) (fbS2TailH1B1_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fbS2TailH1B2 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbS2TailH1B2Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 18750000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * Real.sqrt 2)
    + ((128819539991412666275888671240469 : ℝ) / 56250000000000000000000000000
    + (-6790006375761147292843590303975091 : ℝ) / 4375000000000000000000000000000 * Real.sqrt 2) * s
    + ((55874361121437512363612505813 : ℝ) / 125000000000000000000000000
    + (-162055272009010332319478143 : ℝ) / 450000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((47156489453795598737 : ℝ) / 28125000000000000000 + (-12949010741423130625961 : ℝ)
    / 1500000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-618646573163962939 : ℝ) / 187500000000000000 + (29409121026350231 : ℝ) / 5625000000000000
    * Real.sqrt 2) * s ^ 4 + ((-11254555751 : ℝ) / 156250000000 + (40241663556361 : ℝ)
    / 93750000000000 * Real.sqrt 2) * s ^ 5 + ((-40481893 : ℝ) / 9375000000 + (449261 : ℝ)
    / 31250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (6469 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH1B2_eq (s : ℝ) : fbS2TailH1B2 s = fbS2TailH1B2Exact s := by
  simp only [fbS2TailH1B2, fbS2TailH1B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH1B2Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ) / 9375000000000000000000000000000000000000000
    + (187550302337805071002401377646186766947395539 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (1401653174657367850937590597388853017 : ℝ)
    / 22500000000000000000000000000000000 * s ^ 2 - (2369648075858368799124857768142077 : ℝ)
    / 225000000000000000000000000000000 * s ^ 3 + (767712687264211421726080249 : ℝ)
    / 187500000000000000000000000 * s ^ 4 + (1671919097437876436124519 : ℝ)
    / 3125000000000000000000000 * s ^ 5 + (150123406773172571 : ℝ) / 9375000000000000000 * s ^ 6
    + (43564512071293 : ℝ) / 31250000000000000 * s ^ 7

private theorem fbS2TailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH1B2Low s ≤ fbS2TailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH1B2Exact s - fbS2TailH1B2Low s =
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (6790006375761147292843590303975091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (162055272009010332319478143 : ℝ) / 450000000000000000000000 * fsGapHi * s ^ 2
      + (12949010741423130625961 : ℝ) / 1500000000000000000000 * fsGapHi * s ^ 3
      + (29409121026350231 : ℝ) / 5625000000000000 * fsGapLo * s ^ 4 + (40241663556361 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (449261 : ℝ) / 31250000 * fsGapLo * s ^ 6
      + (6469 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH1B2Exact fbS2TailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 62500000000000000000000000000000 * fsGapHi
      + (6790006375761147292843590303975091 : ℝ) / 4375000000000000000000000000000 * fsGapHi * s
      + (162055272009010332319478143 : ℝ) / 450000000000000000000000 * fsGapHi * s ^ 2
      + (12949010741423130625961 : ℝ) / 1500000000000000000000 * fsGapHi * s ^ 3
      + (29409121026350231 : ℝ) / 5625000000000000 * fsGapLo * s ^ 4 + (40241663556361 : ℝ)
      / 93750000000000 * fsGapLo * s ^ 5 + (449261 : ℝ) / 31250000 * fsGapLo * s ^ 6
      + (6469 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbS2TailH1B2Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fbS2TailH1B2Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 9375000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (520057465289760260172269911167770356020112233511 : ℝ)
      / 196875000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (1589001314222615366588428703044295766017211347333 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (149108734752786362430909974215696361599342888237 : ℝ)
      / 13125000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (31974104384436936771536293694198953555220764479 : ℝ)
      / 4375000000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (428840004905790588636933382286475453607835287733 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (76971298102541389052789386824573843338301103837 : ℝ)
      / 65625000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (141294871906178642728864224511464065147694503873 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH1B2Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fbS2TailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbS2TailH1B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbS2TailH1B2Low s =
      (141294871906178642728864224511464065147694503873 : ℝ)
      / 196875000000000000000000000000000000000000000
      + (1895375522589065829859203527766317315047395539 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (14361063922069979164234808101320654583 : ℝ) / 22500000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (39053168380913942439290341892657923 : ℝ)
      / 225000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (4080114998939069405875503049 : ℝ)
      / 187500000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (4336673957218701804124519 : ℝ)
      / 3125000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (516065308172033771 : ℝ)
      / 9375000000000000000 * (s - (4 : ℝ)) ^ 6 + (43564512071293 : ℝ) / 31250000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B2Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B2Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fbS2TailH1B2_iv0 hs h0
  exact fbS2TailH1B2_tail h0.le

private theorem fbS2TailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B2 s := by
  rw [fbS2TailH1B2_eq]
  exact le_trans (fbS2TailH1B2_low_nonneg hs) (fbS2TailH1B2_low_le hs)

/-- Spin-2 tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fbS2TailH1B3 (q : ℝ) : ℝ :=
  let X := (507 : ℝ) / 100 + q
  let L := (62149 : ℝ) / 10000
  let U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbS2TailH1B3Exact (s : ℝ) : ℝ :=
  ((56771852931980285385562819106770465951 : ℝ) / 56250000000000000000000000000000000
    + (-119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * Real.sqrt 2)
    + ((2629928896355127865999289103947 : ℝ) / 3515625000000000000000000000
    + (-19830076593011235903796614020275273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((41190056919364464609814584959 : ℝ) / 281250000000000000000000000
    + (-64128953078359328126816501 : ℝ) / 562500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((13508651390165139017 : ℝ) / 3515625000000000000 + (-22138768555798240128331 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-55831838871547663 : ℝ) / 281250000000000000
    + (2802027125295221 : ℝ) / 2812500000000000 * Real.sqrt 2) * s ^ 4
    + ((-25425761 : ℝ) / 4882812500 + (10991405313803 : ℝ) / 140625000000000 * Real.sqrt 2) * s ^ 5
    + ((-33544627 : ℝ) / 7031250000 + (223351 : ℝ) / 23437500 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (3229 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem fbS2TailH1B3_eq (s : ℝ) : fbS2TailH1B3 s = fbS2TailH1B3Exact s := by
  simp only [fbS2TailH1B3, fbS2TailH1B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbS2TailH1B3Low (s : ℝ) : ℝ :=
  (3027464927582573005247002449723099654701728013 : ℝ)
    / 28125000000000000000000000000000000000000000
    + (70562018915337938015863474180552631122148513 : ℝ)
    / 1968750000000000000000000000000000000000000 * s - (415596067295874174814966318488841619 : ℝ)
    / 28125000000000000000000000000000000 * s ^ 2 - (484755226086876727461082593689389 : ℝ)
    / 281250000000000000000000000000000 * s ^ 3 + (340434637400564819834643377 : ℝ)
    / 281250000000000000000000000 * s ^ 4 + (493731084916196278746437 : ℝ)
    / 4687500000000000000000000 * s ^ 5 + (61215177010670561 : ℝ) / 7031250000000000000 * s ^ 6
    + (21745217109013 : ℝ) / 23437500000000000 * s ^ 7

private theorem fbS2TailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbS2TailH1B3Low s ≤ fbS2TailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbS2TailH1B3Exact s - fbS2TailH1B3Low s =
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (19830076593011235903796614020275273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (64128953078359328126816501 : ℝ) / 562500000000000000000000 * fsGapHi * s ^ 2
      + (22138768555798240128331 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (2802027125295221 : ℝ) / 2812500000000000 * fsGapLo * s ^ 4 + (10991405313803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (223351 : ℝ) / 23437500 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fbS2TailH1B3Exact fbS2TailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (119540934094524621471310255943731591 : ℝ) / 187500000000000000000000000000000 * fsGapHi
      + (19830076593011235903796614020275273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (64128953078359328126816501 : ℝ) / 562500000000000000000000 * fsGapHi * s ^ 2
      + (22138768555798240128331 : ℝ) / 5625000000000000000000 * fsGapHi * s ^ 3
      + (2802027125295221 : ℝ) / 2812500000000000 * fsGapLo * s ^ 4 + (10991405313803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (223351 : ℝ) / 23437500 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbS2TailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbS2TailH1B3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbS2TailH1B3Low s =
      (3027464927582573005247002449723099654701728013 : ℝ)
      / 28125000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (54152728411537888286758604957514136434938125079 : ℝ)
      / 65625000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (518075077168759280495526472208271241255732233511 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (178503377063247061237045735122143780741673780437 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (180112886990155531337559736690250394594103483037 : ℝ)
      / 39375000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (536170905056074564573096067121314418887599556911 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (176853688234300014895942194489214900166962888237 : ℝ)
      / 196875000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (2840317744158559808332867743580453341704644299 : ℝ)
      / 21875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbS2TailH1B3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbS2TailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbS2TailH1B3_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fbS2TailH1B3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fbS2TailH1B3Low s =
      (2840317744158559808332867743580453341704644299 : ℝ)
      / 21875000000000000000000000000000000000000000
      + (10431648238446265145142366781768301802148513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (423886760580081391869817990097524981 : ℝ) / 28125000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (3961581468757371850607513222310611 : ℝ)
      / 281250000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (856653642662175613482505577 : ℝ)
      / 281250000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (449590716144326388915479 : ℝ)
      / 1562500000000000000000000 * (s - (2 : ℝ)) ^ 5 + (152545088868525161 : ℝ)
      / 7031250000000000000 * (s - (2 : ℝ)) ^ 6 + (21745217109013 : ℝ) / 23437500000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fbS2TailH1B3Low
    ring
  rw [key]
  positivity

private theorem fbS2TailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbS2TailH1B3_iv0 hs h0
  exact fbS2TailH1B3_tail h0.le

private theorem fbS2TailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbS2TailH1B3 s := by
  rw [fbS2TailH1B3_eq]
  exact le_trans (fbS2TailH1B3_low_nonneg hs) (fbS2TailH1B3_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 0. -/
private def fbSLPairH0B0 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  bernB0 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) L

private def fbSLPairH0B0Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 9375000000000000000000000000000000
    + (-79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((231537382951613636452154704206793319 : ℝ) / 4921875000000000000000000000000
    + (-217239546211552190558075757403225819 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((1072677004361959727551131964631 : ℝ) / 140625000000000000000000000
    + (-124660136950115933303516597459 : ℝ) / 23437500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-70661484516282537990007 : ℝ) / 703125000000000000000 + (75446620334323447455007 : ℝ)
    / 937500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1355246629031727663 : ℝ) / 15625000000000000
    + (4407882301440597989 : ℝ) / 70312500000000000 * Real.sqrt 2) * s ^ 4
    + ((-44103589006303 : ℝ) / 5859375000000 + (43041819073803 : ℝ) / 7812500000000 * Real.sqrt
    2) * s ^ 5 + ((-617933881 : ℝ) / 1171875000 + (680266381 : ℝ) / 1757812500 * Real.sqrt
    2) * s ^ 6 + ((-25832 : ℝ) / 1640625 + (6458 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH0B0_eq (s : ℝ) : fbSLPairH0B0 s = fbSLPairH0B0Exact s := by
  simp only [fbSLPairH0B0, fbSLPairH0B0Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH0B0Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 234375000000000000000000000000000000000000000
    + (224009709674648812666603268088767261262536617 : ℝ)
    / 984375000000000000000000000000000000000000 * s + (372516654598674830103595754682673101137 : ℝ)
    / 3515625000000000000000000000000000000 * s ^ 2 + (3744696307021117706746687928985977 : ℝ)
    / 281250000000000000000000000000000 * s ^ 3 + (4502570046173592715558269131 : ℝ)
    / 2343750000000000000000000000 * s ^ 4 + (619661682453186372077933 : ℝ)
    / 2343750000000000000000000 * s ^ 5 + (1171370684485256099 : ℝ) / 58593750000000000000 * s ^ 6
    + (78348677867819 : ℝ) / 82031250000000000 * s ^ 7

private theorem fbSLPairH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH0B0Low s ≤ fbSLPairH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH0B0Exact s - fbSLPairH0B0Low s =
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (217239546211552190558075757403225819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (124660136950115933303516597459 : ℝ) / 23437500000000000000000000 * fsGapHi * s ^ 2
      + (75446620334323447455007 : ℝ) / 937500000000000000000 * fsGapLo * s ^ 3
      + (4407882301440597989 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (43041819073803 : ℝ)
      / 7812500000000 * fsGapLo * s ^ 5 + (680266381 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH0B0Exact fbSLPairH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (217239546211552190558075757403225819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (124660136950115933303516597459 : ℝ) / 23437500000000000000000000 * fsGapHi * s ^ 2
      + (75446620334323447455007 : ℝ) / 937500000000000000000 * fsGapLo * s ^ 3
      + (4407882301440597989 : ℝ) / 70312500000000000 * fsGapLo * s ^ 4 + (43041819073803 : ℝ)
      / 7812500000000 * fsGapLo * s ^ 5 + (680266381 : ℝ) / 1757812500 * fsGapLo * s ^ 6
      + (6458 : ℝ) / 546875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH0B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH0B0Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 234375000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (1122627475577576873624121395296000710482597308157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (7249551388290607573016447263775253391977641179471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3897354325836783674408801540490866584199763478157 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (5580136581291287144748226633779817990604246563157 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (22446558764654369687016683824140288808117988944471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (9623682706620693018869701949448212340005012733157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1718332251044590996409770182353671017428756545451 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH0B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH0B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH0B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH0B0Low s =
      (1718332251044590996409770182353671017428756545451 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (480928610138288791199737865405496956399256617 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (563885569190444641716889969198647238637 : ℝ) / 3515625000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (6771377375182988722212176711865977 : ℝ)
      / 281250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (8382049546998497235347934131 : ℝ)
      / 2343750000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (947799853450339235837933 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (521038024608117033 : ℝ)
      / 19531250000000000000 * (s - (1 : ℝ)) ^ 6 + (78348677867819 : ℝ) / 82031250000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH0B0Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH0B0_iv0 hs h0
  exact fbSLPairH0B0_tail h0.le

private theorem fbSLPairH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B0 s := by
  rw [fbSLPairH0B0_eq]
  exact le_trans (fbSLPairH0B0_low_nonneg hs) (fbSLPairH0B0_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 1. -/
private def fbSLPairH0B1 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB1 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) L M

private def fbSLPairH0B1Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 3125000000000000000000000000000000
    + (-237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000
    * Real.sqrt 2) + ((206083008744003653638645760080667069 : ℝ) / 1640625000000000000000000000000
    + (-193410330178816055004393100013335819 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((3483564165057975910420194660097 : ℝ) / 187500000000000000000000000
    + (-1210639309521883534641241061699 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-404802362805037032893413 : ℝ) / 2812500000000000000000 + (1655336413691617407665239 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-18064249224390809417 : ℝ) / 93750000000000000 + (20179706953764156917 : ℝ)
    / 140625000000000000 * Real.sqrt 2) * s ^ 4 + ((-104040875183851 : ℝ) / 3906250000000
    + (921288903969659 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5
    + ((-3857185369 : ℝ) / 1562500000 + (4239985369 : ℝ) / 2343750000 * Real.sqrt 2) * s ^ 6
    + ((-38726 : ℝ) / 546875 + (58089 : ℝ) / 1093750 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH0B1_eq (s : ℝ) : fbSLPairH0B1 s = fbSLPairH0B1Exact s := by
  simp only [fbSLPairH0B1, fbSLPairH0B1Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH0B1Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 78125000000000000000000000000000000000000000
    + (188074942309409393954033138170722685713266617 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (494659197546359785294027881980397245273 : ℝ)
    / 1562500000000000000000000000000000000 * s ^ 2 + (72178975530745416512771019060745643 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 3 + (48068047402641836963674880443 : ℝ)
    / 4687500000000000000000000000 * s ^ 4 + (1813625354955742959471061 : ℝ)
    / 1562500000000000000000000 * s ^ 5 + (7015558653005632151 : ℝ) / 78125000000000000000 * s ^ 6
    + (469825162451093 : ℝ) / 109375000000000000 * s ^ 7

private theorem fbSLPairH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH0B1Low s ≤ fbSLPairH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH0B1Exact s - fbSLPairH0B1Low s =
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (193410330178816055004393100013335819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (1210639309521883534641241061699 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (1655336413691617407665239 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (20179706953764156917 : ℝ) / 140625000000000000 * fsGapLo * s ^ 4 + (921288903969659 : ℝ)
      / 46875000000000 * fsGapLo * s ^ 5 + (4239985369 : ℝ) / 2343750000 * fsGapLo * s ^ 6
      + (58089 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH0B1Exact fbSLPairH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (193410330178816055004393100013335819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (1210639309521883534641241061699 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (1655336413691617407665239 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (20179706953764156917 : ℝ) / 140625000000000000 * fsGapLo * s ^ 4 + (921288903969659 : ℝ)
      / 46875000000000 * fsGapLo * s ^ 5 + (4239985369 : ℝ) / 2343750000 * fsGapLo * s ^ 6
      + (58089 : ℝ) / 1093750 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH0B1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH0B1Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (942953638751379780061270745705777832736247308157 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (2056459069439652674684346195252530297148130393157 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (10092442261396856721929668852155417829841690434471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (14671306969031792459024749402881996751025639689471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (19991220821344980576419142943451540092621238944471 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (26151778191852737615996486132371290292253488199471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (4752836371343662236356665742170217112506769636353 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH0B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH0B1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH0B1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH0B1Low s =
      (4752836371343662236356665742170217112506769636353 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (158179475723397734188892756951560655450975539 : ℝ)
      / 109375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2735768677271831425493802496858512273319 : ℝ) / 4687500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (133572021543510944845578543486025643 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (82291168258359689791640795443 : ℝ)
      / 4687500000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (2796439942051746717591061 : ℝ)
      / 1562500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (9364684465261097151 : ℝ)
      / 78125000000000000000 * (s - (1 : ℝ)) ^ 6 + (469825162451093 : ℝ) / 109375000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH0B1Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH0B1_iv0 hs h0
  exact fbSLPairH0B1_tail h0.le

private theorem fbSLPairH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B1 s := by
  rw [fbSLPairH0B1_eq]
  exact le_trans (fbSLPairH0B1_low_nonneg hs) (fbSLPairH0B1_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 2. -/
private def fbSLPairH0B2 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB2 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) L M

private def fbSLPairH0B2Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 3125000000000000000000000000000000
    + (-237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000
    * Real.sqrt 2) + ((180628634536393670825136815954540819 : ℝ) / 1640625000000000000000000000000
    + (-169581114146079919450710442623445819 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((78888276861770118103303715389 : ℝ) / 6250000000000000000000000
    + (-81742527986031894962803295389 : ℝ) / 9375000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1734293131449002592514621 : ℝ) / 1406250000000000000000 + (5208479002949479395305113 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-105759032023522834129 : ℝ) / 250000000000000000 + (38647417424221558043 : ℝ)
    / 125000000000000000 * Real.sqrt 2) * s ^ 4 + ((-1897555086969683 : ℝ) / 31250000000000
    + (5524941227380299 : ℝ) / 125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-28623974721 : ℝ) / 6250000000 + (31343310971 : ℝ) / 9375000000 * Real.sqrt 2) * s ^ 6
    + ((-23231 : ℝ) / 218750 + (69693 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH0B2_eq (s : ℝ) : fbSLPairH0B2 s = fbSLPairH0B2Exact s := by
  simp only [fbSLPairH0B2, fbSLPairH0B2Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH0B2Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 78125000000000000000000000000000000000000000
    + (152140174944169975241463008252678110163996617 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (136551179579108204965377356010944106709 : ℝ)
    / 468750000000000000000000000000000000 * s ^ 2 + (42872911949451862271287330880539781 : ℝ)
    / 562500000000000000000000000000000 * s ^ 3 + (177618586014736205964275564191 : ℝ)
    / 12500000000000000000000000000 * s ^ 4 + (22322646717964083154574863 : ℝ)
    / 12500000000000000000000000 * s ^ 5 + (46339112775620458709 : ℝ) / 312500000000000000000
    * s ^ 6 + (563678580225241 : ℝ) / 87500000000000000 * s ^ 7

private theorem fbSLPairH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH0B2Low s ≤ fbSLPairH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH0B2Exact s - fbSLPairH0B2Low s =
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (169581114146079919450710442623445819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (81742527986031894962803295389 : ℝ) / 9375000000000000000000000 * fsGapHi * s ^ 2
      + (5208479002949479395305113 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (38647417424221558043 : ℝ) / 125000000000000000 * fsGapLo * s ^ 4 + (5524941227380299 : ℝ)
      / 125000000000000 * fsGapLo * s ^ 5 + (31343310971 : ℝ) / 9375000000 * fsGapLo * s ^ 6
      + (69693 : ℝ) / 875000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH0B2Exact fbSLPairH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (169581114146079919450710442623445819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (81742527986031894962803295389 : ℝ) / 9375000000000000000000000 * fsGapHi * s ^ 2
      + (5208479002949479395305113 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (38647417424221558043 : ℝ) / 125000000000000000 * fsGapLo * s ^ 4 + (5524941227380299 : ℝ)
      / 125000000000000 * fsGapLo * s ^ 5 + (31343310971 : ℝ) / 9375000000 * fsGapLo * s ^ 6
      + (69693 : ℝ) / 875000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH0B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH0B2Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (763279801925182686498420096115554954989897308157 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (5049871158464976405496026158175140890911141179471 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (8362859635592824227850365603082865907084090434471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (12317819896719292761752718152790825780238539689471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (17020684312434976504531247988468797627124488944471 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (22597962252768812023786548643504099814491938199471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (4171621652151886639485537779181477422727269636353 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH0B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH0B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH0B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH0B2Low s =
      (4171621652151886639485537779181477422727269636353 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (440225954152959630174147720717749476306596617 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (97724892567672279367325252926756186403 : ℝ) / 156250000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (86684484195661232502939620784919781 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (319853680171055101962549879191 : ℝ)
      / 12500000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (35135069524788716244734863 : ℝ)
      / 12500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (60431077281251483709 : ℝ)
      / 312500000000000000000 * (s - (1 : ℝ)) ^ 6 + (563678580225241 : ℝ) / 87500000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH0B2Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH0B2_iv0 hs h0
  exact fbSLPairH0B2_tail h0.le

private theorem fbSLPairH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B2 s := by
  rw [fbSLPairH0B2_eq]
  exact le_trans (fbSLPairH0B2_low_nonneg hs) (fbSLPairH0B2_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 0, Bernstein coefficient 3. -/
private def fbSLPairH0B3 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB3 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) L M

private def fbSLPairH0B3Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 9375000000000000000000000000000000
    + (-79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((155174260328783688011627871828414569 : ℝ) / 4921875000000000000000000000000
    + (-145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((939960439833221808241278263243 : ℝ) / 562500000000000000000000000
    + (-105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-3063840289480379554095857 : ℝ) / 2812500000000000000000 + (8857044448911972752405071 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-1641444867803119639 : ℝ) / 6000000000000000 + (1771701305138842679 : ℝ) / 9000000000000000
    * Real.sqrt 2) * s ^ 4 + ((-1619664909787799 : ℝ) / 46875000000000 + (9331190428201169 : ℝ)
    / 375000000000000 * Real.sqrt 2) * s ^ 5 + ((-106479467381 : ℝ) / 50000000000
    + (38603034127 : ℝ) / 25000000000 * Real.sqrt 2) * s ^ 6 + ((-327123 : ℝ) / 8750000
    + (981369 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH0B3_eq (s : ℝ) : fbSLPairH0B3 s = fbSLPairH0B3Exact s := by
  simp only [fbSLPairH0B3, fbSLPairH0B3Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH0B3Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 234375000000000000000000000000000000000000000
    + (116205407578930556528892878334633534614726617 : ℝ)
    / 984375000000000000000000000000000000000000 * s
    + (1134669227850707401729452761235440398361 : ℝ) / 14062500000000000000000000000000000000
    * s ^ 2 + (27039122424371624033972144416277827 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (482185694347795933639826547 : ℝ) / 100000000000000000000000000 * s ^ 4
    + (23897677831682892248841053 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (135320072053535300099 : ℝ) / 2500000000000000000000 * s ^ 6 + (7937334948948453 : ℝ)
    / 3500000000000000000 * s ^ 7

private theorem fbSLPairH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH0B3Low s ≤ fbSLPairH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH0B3Exact s - fbSLPairH0B3Low s =
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (8857044448911972752405071 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (1771701305138842679 : ℝ) / 9000000000000000 * fsGapLo * s ^ 4 + (9331190428201169 : ℝ)
      / 375000000000000 * fsGapLo * s ^ 5 + (38603034127 : ℝ) / 25000000000 * fsGapLo * s ^ 6
      + (981369 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH0B3Exact fbSLPairH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (8857044448911972752405071 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (1771701305138842679 : ℝ) / 9000000000000000 * fsGapLo * s ^ 4 + (9331190428201169 : ℝ)
      / 375000000000000 * fsGapLo * s ^ 5 + (38603034127 : ℝ) / 25000000000 * fsGapLo * s ^ 6
      + (981369 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH0B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH0B3Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 234375000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (583605965098985592935569446525332077243547308157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3891033238728662717345409981027903390377891179471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (240717055861929324428836924740923851271351497573 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1073446327397491974140083034146215673272382187719 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (13478595912796471330419300521692061411627738944471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2008444742997068259980947528527007287414487577719 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1123972567049290089826298469364931327649256545451 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH0B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH0B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH0B3Low s =
      (1123972567049290089826298469364931327649256545451 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (368494748070765169768249339994699486260266617 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2657184133955241534612893899627108910861 : ℝ) / 14062500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (57213957686184796519557654931277827 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (2669852330853912390051321761 : ℝ)
      / 300000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (37862384680014471182751053 : ℝ)
      / 37500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (175006746798277565099 : ℝ)
      / 2500000000000000000000 * (s - (1 : ℝ)) ^ 6 + (7937334948948453 : ℝ) / 3500000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH0B3Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH0B3_iv0 hs h0
  exact fbSLPairH0B3_tail h0.le

private theorem fbSLPairH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH0B3 s := by
  rw [fbSLPairH0B3_eq]
  exact le_trans (fbSLPairH0B3_low_nonneg hs) (fbSLPairH0B3_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 0. -/
private def fbSLPairH1B0 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB0 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) M

private def fbSLPairH1B0Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 9375000000000000000000000000000000
    + (-79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((155174260328783688011627871828414569 : ℝ) / 4921875000000000000000000000000
    + (-145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((939960439833221808241278263243 : ℝ) / 562500000000000000000000000
    + (-105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-3063840289480379554095857 : ℝ) / 2812500000000000000000 + (8857044448911972752405071 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-1641444867803119639 : ℝ) / 6000000000000000 + (1771701305138842679 : ℝ) / 9000000000000000
    * Real.sqrt 2) * s ^ 4 + ((-1619664909787799 : ℝ) / 46875000000000 + (9331190428201169 : ℝ)
    / 375000000000000 * Real.sqrt 2) * s ^ 5 + ((-106479467381 : ℝ) / 50000000000
    + (38603034127 : ℝ) / 25000000000 * Real.sqrt 2) * s ^ 6 + ((-327123 : ℝ) / 8750000
    + (981369 : ℝ) / 35000000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH1B0_eq (s : ℝ) : fbSLPairH1B0 s = fbSLPairH1B0Exact s := by
  simp only [fbSLPairH1B0, fbSLPairH1B0Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH1B0Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 234375000000000000000000000000000000000000000
    + (116205407578930556528892878334633534614726617 : ℝ)
    / 984375000000000000000000000000000000000000 * s
    + (1134669227850707401729452761235440398361 : ℝ) / 14062500000000000000000000000000000000
    * s ^ 2 + (27039122424371624033972144416277827 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (482185694347795933639826547 : ℝ) / 100000000000000000000000000 * s ^ 4
    + (23897677831682892248841053 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (135320072053535300099 : ℝ) / 2500000000000000000000 * s ^ 6 + (7937334948948453 : ℝ)
    / 3500000000000000000 * s ^ 7

private theorem fbSLPairH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH1B0Low s ≤ fbSLPairH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH1B0Exact s - fbSLPairH1B0Low s =
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (8857044448911972752405071 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (1771701305138842679 : ℝ) / 9000000000000000 * fsGapLo * s ^ 4 + (9331190428201169 : ℝ)
      / 375000000000000 * fsGapLo * s ^ 5 + (38603034127 : ℝ) / 25000000000 * fsGapLo * s ^ 6
      + (981369 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH1B0Exact fbSLPairH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (145751898113343783897027785233555819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (105426518138899148200858282027 : ℝ) / 93750000000000000000000000 * fsGapHi * s ^ 2
      + (8857044448911972752405071 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (1771701305138842679 : ℝ) / 9000000000000000 * fsGapLo * s ^ 4 + (9331190428201169 : ℝ)
      / 375000000000000 * fsGapLo * s ^ 5 + (38603034127 : ℝ) / 25000000000 * fsGapLo * s ^ 6
      + (981369 : ℝ) / 35000000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH1B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH1B0Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 234375000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (583605965098985592935569446525332077243547308157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3891033238728662717345409981027903390377891179471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (240717055861929324428836924740923851271351497573 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1073446327397491974140083034146215673272382187719 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (13478595912796471330419300521692061411627738944471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2008444742997068259980947528527007287414487577719 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1123972567049290089826298469364931327649256545451 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH1B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH1B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH1B0Low s =
      (1123972567049290089826298469364931327649256545451 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (368494748070765169768249339994699486260266617 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2657184133955241534612893899627108910861 : ℝ) / 14062500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (57213957686184796519557654931277827 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (2669852330853912390051321761 : ℝ)
      / 300000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (37862384680014471182751053 : ℝ)
      / 37500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (175006746798277565099 : ℝ)
      / 2500000000000000000000 * (s - (1 : ℝ)) ^ 6 + (7937334948948453 : ℝ) / 3500000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH1B0Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH1B0_iv0 hs h0
  exact fbSLPairH1B0_tail h0.le

private theorem fbSLPairH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B0 s := by
  rw [fbSLPairH1B0_eq]
  exact le_trans (fbSLPairH1B0_low_nonneg hs) (fbSLPairH1B0_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 1. -/
private def fbSLPairH1B1 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB1 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) M U

private def fbSLPairH1B1Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 3125000000000000000000000000000000
    + (-237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000
    * Real.sqrt 2) + ((129719886121173705198118927702288319 : ℝ) / 1640625000000000000000000000000
    + (-121922682080607648343345127843665819 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((-30420464136666245413534683449 : ℝ) / 11718750000000000000000000
    + (5777067844591376888215101929 : ℝ) / 2929687500000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-149144554739842721395459 : ℝ) / 28125000000000000000 + (213626543437864388619101 : ℝ)
    / 56250000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-304602184927257075621 : ℝ) / 250000000000000000 + (326983074012045995621 : ℝ)
    / 375000000000000000 * Real.sqrt 2) * s ^ 4 + ((-4581104552181513 : ℝ) / 31250000000000
    + (13137439629022039 : ℝ) / 125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-204942503259 : ℝ) / 25000000000 + (222054063259 : ℝ) / 37500000000 * Real.sqrt 2) * s ^ 6
    + ((-516749 : ℝ) / 4375000 + (1550247 : ℝ) / 17500000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH1B1_eq (s : ℝ) : fbSLPairH1B1 s = fbSLPairH1B1Exact s := by
  simp only [fbSLPairH1B1, fbSLPairH1B1Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH1B1Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 78125000000000000000000000000000000000000000
    + (80270640213691137816322748416588959065456617 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (56489166238618729268229370759374881173 : ℝ)
    / 292968750000000000000000000000000000 * s ^ 2 + (382444553236630098306291023682937 : ℝ)
    / 5625000000000000000000000000000 * s ^ 3 + (184020684746110744265594346059 : ℝ)
    / 12500000000000000000000000000 * s ^ 4 + (25472708945401701343107243 : ℝ)
    / 12500000000000000000000000 * s ^ 5 + (220603765058124065461 : ℝ) / 1250000000000000000000
    * s ^ 6 + (12538433242340539 : ℝ) / 1750000000000000000 * s ^ 7

private theorem fbSLPairH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH1B1Low s ≤ fbSLPairH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH1B1Exact s - fbSLPairH1B1Low s =
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (121922682080607648343345127843665819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (5777067844591376888215101929 : ℝ) / 2929687500000000000000000 * fsGapLo * s ^ 2
      + (213626543437864388619101 : ℝ) / 56250000000000000000 * fsGapLo * s ^ 3
      + (326983074012045995621 : ℝ) / 375000000000000000 * fsGapLo * s ^ 4 + (13137439629022039 : ℝ)
      / 125000000000000 * fsGapLo * s ^ 5 + (222054063259 : ℝ) / 37500000000 * fsGapLo * s ^ 6
      + (1550247 : ℝ) / 17500000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH1B1Exact fbSLPairH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (121922682080607648343345127843665819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (5777067844591376888215101929 : ℝ) / 2929687500000000000000000 * fsGapLo * s ^ 2
      + (213626543437864388619101 : ℝ) / 56250000000000000000 * fsGapLo * s ^ 3
      + (326983074012045995621 : ℝ) / 375000000000000000 * fsGapLo * s ^ 4 + (13137439629022039 : ℝ)
      / 125000000000000 * fsGapLo * s ^ 5 + (222054063259 : ℝ) / 37500000000 * fsGapLo * s ^ 6
      + (1550247 : ℝ) / 17500000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH1B1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH1B1Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (403932128272788499372718796935109199497197308157 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (2732195318959997449265082093306661319042241179471 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (4635861380854304551517693201205008349161690434471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (7004213996241453293190506198397028913849939689471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (3312169170944816785670078649725093162702329648157 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (13554043120693142956924831211371962796932838199471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (2572213750046799159683117905286096830761069636353 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH1B1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH1B1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH1B1Low s =
      (2572213750046799159683117905286096830761069636353 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (296763541975630077390466275042047667892976617 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (148913843174242600168285511327505662423 : ℝ) / 292968750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (849573888628931570557333440089137 : ℝ)
      / 5625000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (347609402542422995550280561059 : ℝ)
      / 12500000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (40589699835240226120767243 : ℝ)
      / 12500000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (283295931269826760461 : ℝ)
      / 1250000000000000000000 * (s - (1 : ℝ)) ^ 6 + (12538433242340539 : ℝ) / 1750000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH1B1Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH1B1_iv0 hs h0
  exact fbSLPairH1B1_tail h0.le

private theorem fbSLPairH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B1 s := by
  rw [fbSLPairH1B1_eq]
  exact le_trans (fbSLPairH1B1_low_nonneg hs) (fbSLPairH1B1_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 2. -/
private def fbSLPairH1B2 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB2 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) M U

private def fbSLPairH1B2Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 3125000000000000000000000000000000
    + (-237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000
    * Real.sqrt 2) + ((104265511913563722384609983576162069 : ℝ) / 1640625000000000000000000000000
    + (-98093466047871512789662470453775819 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((-741062433007183676337046044537 : ℝ) / 62500000000000000000000000
    + (793943592252602485460591369537 : ℝ) / 93750000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-23296540784977570941926729 : ℝ) / 2812500000000000000000 + (66272037777039455274085187 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-20899576737773936317 : ℝ) / 11718750000000000 + (44615080814575037009 : ℝ)
    / 35156250000000000 * Real.sqrt 2) * s ^ 4 + ((-1549856482973617 : ℝ) / 7812500000000
    + (1657665676300241 : ℝ) / 11718750000000 * Real.sqrt 2) * s ^ 5
    + ((-121304087327 : ℝ) / 12500000000 + (130600702327 : ℝ) / 18750000000 * Real.sqrt 2) * s ^ 6
    + ((-207033 : ℝ) / 2187500 + (621099 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH1B2_eq (s : ℝ) : fbSLPairH1B2 s = fbSLPairH1B2Exact s := by
  simp only [fbSLPairH1B2, fbSLPairH1B2Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH1B2Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 78125000000000000000000000000000000000000000
    + (44335872848451719103752618498544383516186617 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (373738213653739312038999471809928917423 : ℝ)
    / 3125000000000000000000000000000000000 * s ^ 2 + (53665149027590006750138105011761319 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 3 + (13217405362793185172415991711 : ℝ)
    / 1171875000000000000000000000 * s ^ 4 + (650285227953786876651039 : ℝ)
    / 390625000000000000000000 * s ^ 5 + (91371783179687287833 : ℝ) / 625000000000000000000 * s ^ 6
    + (5023462937444463 : ℝ) / 875000000000000000 * s ^ 7

private theorem fbSLPairH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH1B2Low s ≤ fbSLPairH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH1B2Exact s - fbSLPairH1B2Low s =
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (98093466047871512789662470453775819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (793943592252602485460591369537 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (66272037777039455274085187 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (44615080814575037009 : ℝ) / 35156250000000000 * fsGapLo * s ^ 4 + (1657665676300241 : ℝ)
      / 11718750000000 * fsGapLo * s ^ 5 + (130600702327 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (621099 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH1B2Exact fbSLPairH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (237904711894939909099375790376063675951 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (98093466047871512789662470453775819 : ℝ) / 2187500000000000000000000000000 * fsGapHi * s
      + (793943592252602485460591369537 : ℝ) / 93750000000000000000000000 * fsGapLo * s ^ 2
      + (66272037777039455274085187 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (44615080814575037009 : ℝ) / 35156250000000000 * fsGapLo * s ^ 4 + (1657665676300241 : ℝ)
      / 11718750000000 * fsGapLo * s ^ 5 + (130600702327 : ℝ) / 18750000000 * fsGapLo * s ^ 6
      + (621099 : ℝ) / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLPairH1B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLPairH1B2Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (224258291446591405809868147344886321750847308157 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (511341843078254380935456147404345799880805393157 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2638445751697106462909978006976919669804365434471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (4044095167630691709191633411248836929863389689471 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (5822867221401558593529298726788560333944488944471 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (8063939926587844950501321060993101036172663199471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1554020566910776370397479952956672884381844636353 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH1B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLPairH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH1B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLPairH1B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLPairH1B2Low s =
      (1554020566910776370397479952956672884381844636353 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (187613602785839309485402573980240610300016617 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (3275036209150304487480093002851819727269 : ℝ) / 9375000000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (126663640212438643056753436382001319 : ℝ)
      / 1125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (25776990009221402495609701711 : ℝ)
      / 1171875000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (1040024379916156046649789 : ℝ)
      / 390625000000000000000000 * (s - (1 : ℝ)) ^ 5 + (116489097866909602833 : ℝ)
      / 625000000000000000000 * (s - (1 : ℝ)) ^ 6 + (5023462937444463 : ℝ) / 875000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLPairH1B2Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLPairH1B2_iv0 hs h0
  exact fbSLPairH1B2_tail h0.le

private theorem fbSLPairH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B2 s := by
  rw [fbSLPairH1B2_eq]
  exact le_trans (fbSLPairH1B2_low_nonneg hs) (fbSLPairH1B2_low_le hs)

/-- Spin `ℓ ≥ 4` paired test polynomial, half 1, Bernstein coefficient 3. -/
private def fbSLPairH1B3 (x : ℝ) : ℝ :=
  let X := 5 + x
  let L := 30 + 7 * x + x ^ 2
  let U := 30 + 16 * x + 2 * x ^ 2
  let M := (L + U) / 2
  bernB3 (fbPair_c0 X 1) (fbPair_c1 X 1) (fbPair_c2 X 1) (fbPair_c3 X 1) M U

private def fbSLPairH1B3Exact (s : ℝ) : ℝ :=
  ((672896841980760196466594276878639857853 : ℝ) / 9375000000000000000000000000000000
    + (-79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((78811137705953739571101039450035819 : ℝ) / 4921875000000000000000000000000
    + (-74264250015135377235979813063885819 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((-2134709589335725749471235666019 : ℝ) / 281250000000000000000000000
    + (83941817181129879472808304297 : ℝ) / 15625000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1860556008632659934412781 : ℝ) / 468750000000000000000 + (15796918475535650151335029 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1987708776391918841 : ℝ) / 2500000000000000
    + (6327434723040435323 : ℝ) / 11250000000000000 * Real.sqrt 2) * s ^ 4
    + ((-1858070524423147 : ℝ) / 23437500000000 + (1752070320418147 : ℝ) / 31250000000000
    * Real.sqrt 2) * s ^ 5 + ((-58636212251 : ℝ) / 18750000000 + (62182962251 : ℝ) / 28125000000
    * Real.sqrt 2) * s ^ 6 + ((-557 : ℝ) / 3281250 + (557 : ℝ) / 4375000 * Real.sqrt 2) * s ^ 7

private theorem fbSLPairH1B3_eq (s : ℝ) : fbSLPairH1B3 s = fbSLPairH1B3Exact s := by
  simp only [fbSLPairH1B3, fbSLPairH1B3Exact, fbPair_c0, fbPair_c1, fbPair_c2, fbPair_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLPairH1B3Low (s : ℝ) : ℝ :=
  (17543722478454491776224862939893905917783831 : ℝ) / 234375000000000000000000000000000000000000000
    + (8401105483212300391182488580499807966916617 : ℝ) / 984375000000000000000000000000000000000000
    * s + (105011209996975078238289310231413653501 : ℝ) / 14062500000000000000000000000000000000
    * s ^ 2 + (150491646264692016668544149525097 : ℝ) / 62500000000000000000000000000000 * s ^ 3
    + (121816885700452373180386517 : ℝ) / 375000000000000000000000000 * s ^ 4
    + (112273039129705059298517 : ℝ) / 9375000000000000000000000 * s ^ 5 - (477660426468530171 : ℝ)
    / 937500000000000000000 * s ^ 6 + (13515086272027 : ℝ) / 1312500000000000000 * s ^ 7

private theorem fbSLPairH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLPairH1B3Low s ≤ fbSLPairH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLPairH1B3Exact s - fbSLPairH1B3Low s =
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (74264250015135377235979813063885819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (83941817181129879472808304297 : ℝ) / 15625000000000000000000000 * fsGapLo * s ^ 2
      + (15796918475535650151335029 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (6327434723040435323 : ℝ) / 11250000000000000 * fsGapLo * s ^ 4 + (1752070320418147 : ℝ)
      / 31250000000000 * fsGapLo * s ^ 5 + (62182962251 : ℝ) / 28125000000 * fsGapLo * s ^ 6
      + (557 : ℝ) / 4375000 * fsGapLo * s ^ 7 := by
    unfold fbSLPairH1B3Exact fbSLPairH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (79301570631646636366458596792021225317 : ℝ) / 1562500000000000000000000000000000 * fsGapHi
      + (74264250015135377235979813063885819 : ℝ) / 6562500000000000000000000000000 * fsGapHi * s
      + (83941817181129879472808304297 : ℝ) / 15625000000000000000000000 * fsGapLo * s ^ 2
      + (15796918475535650151335029 : ℝ) / 5625000000000000000000 * fsGapLo * s ^ 3
      + (6327434723040435323 : ℝ) / 11250000000000000 * fsGapLo * s ^ 4 + (1752070320418147 : ℝ)
      / 31250000000000 * fsGapLo * s ^ 5 + (62182962251 : ℝ) / 28125000000 * fsGapLo * s ^ 6
      + (557 : ℝ) / 4375000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLPairH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ fbSLPairH1B3Low s := by
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (2097152 : ℝ) * fbSLPairH1B3Low s =
      (17543722478454491776224862939893905917783831 : ℝ)
      / 234375000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 7
      + (338623146532824825938404598072156722846578903157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s * ((8 : ℝ) - s) ^ 6
      + (4376253201516192277294792973060112962992130749471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 2 * ((8 : ℝ) - s) ^ 5
      + (4576527324600527032185824255466189406622308263157 : ℝ)
      / 984375000000000000000000000000000000000000000 * s ^ 3 * ((8 : ℝ) - s) ^ 4
      + (1357254634371994887116860027107221576413485882573 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 4 * ((8 : ℝ) - s) ^ 3
      + (86555933047742189686070799573964502616883712869471 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 5 * ((8 : ℝ) - s) ^ 2
      + (60903547863797391554927562266058091668341902303157 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 6 * ((8 : ℝ) - s)
      + (16685722176218579000510031731697306969123338140451 : ℝ)
      / 4921875000000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLPairH1B3Low
    ring
  have hprod : 0 ≤ (2097152 : ℝ) * fbSLPairH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLPairH1B3_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ fbSLPairH1B3Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : fbSLPairH1B3Low s =
      (16685722176218579000510031731697306969123338140451 : ℝ)
      / 4921875000000000000000000000000000000000000000
      + (465804228081105512072022165465192142629345539 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (3193518373461964257465004122466937453501 : ℝ) / 14062500000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (3136180424305101949704834320575291 : ℝ)
      / 187500000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (62409795418947707464671239 : ℝ)
      / 125000000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (12740862636269777218517 : ℝ)
      / 9375000000000000000000000 * (s - (8 : ℝ)) ^ 5 + (62943024412549829 : ℝ)
      / 937500000000000000000 * (s - (8 : ℝ)) ^ 6 + (13515086272027 : ℝ) / 1312500000000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold fbSLPairH1B3Low
    ring
  rw [key]
  positivity

private theorem fbSLPairH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B3Low s := by
  rcases le_or_gt s ((8 : ℝ)) with h0 | h0
  · exact fbSLPairH1B3_iv0 hs h0
  exact fbSLPairH1B3_tail h0.le

private theorem fbSLPairH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLPairH1B3 s := by
  rw [fbSLPairH1B3_eq]
  exact le_trans (fbSLPairH1B3_low_nonneg hs) (fbSLPairH1B3_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 0. -/
private def fbSLTailH0B0 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L

private def fbSLTailH0B0Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 18750000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * Real.sqrt 2)
    + ((584531929218752343707284719089 : ℝ) / 281250000000000000000000000
    + (-57885130846324800061634949070375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((117476764617372354303612102727 : ℝ) / 562500000000000000000000000
    + (-668701162135446208101641 : ℝ) / 2250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-32126147199590876159 : ℝ) / 281250000000000000 + (20326840977143916782531 : ℝ)
    / 250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-29269973278241553737 : ℝ) / 1125000000000000000 + (3981965809697869 : ℝ) / 112500000000000
    * Real.sqrt 2) * s ^ 4 + ((-11752630323 : ℝ) / 6250000000 + (2591234158528267 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-559649063 : ℝ) / 12500000000 + (321013 : ℝ)
    / 1250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (45859 : ℝ) / 8750000 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH0B0_eq (s : ℝ) : fbSLTailH0B0 s = fbSLTailH0B0Exact s := by
  simp only [fbSLTailH0B0, fbSLTailH0B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH0B0Low (s : ℝ) : ℝ :=
  (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
    - (457783539801528444769070324421402546583829 : ℝ) / 656250000000000000000000000000000000000000
    * s - (23788959710086296640791806241293279 : ℝ) / 112500000000000000000000000000000 * s ^ 2
    + (170927011340970343878194685462623 : ℝ) / 225000000000000000000000000000000 * s ^ 3
    + (270435272514420943818758953 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (86894058706569659680417093 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (39801603199708081 : ℝ) / 125000000000000000 * s ^ 6 + (926491710810369 : ℝ)
    / 125000000000000000 * s ^ 7

private theorem fbSLTailH0B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH0B0Low s ≤ fbSLTailH0B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH0B0Exact s - fbSLTailH0B0Low s =
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (57885130846324800061634949070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (668701162135446208101641 : ℝ) / 2250000000000000000000 * fsGapHi * s ^ 2
      + (20326840977143916782531 : ℝ) / 250000000000000000000 * fsGapLo * s ^ 3
      + (3981965809697869 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (2591234158528267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (321013 : ℝ) / 1250000 * fsGapLo * s ^ 6 + (45859 : ℝ)
      / 8750000 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH0B0Exact fbSLTailH0B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (57885130846324800061634949070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (668701162135446208101641 : ℝ) / 2250000000000000000000 * fsGapHi * s ^ 2
      + (20326840977143916782531 : ℝ) / 250000000000000000000 * fsGapLo * s ^ 3
      + (3981965809697869 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (2591234158528267 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (321013 : ℝ) / 1250000 * fsGapLo * s ^ 6 + (45859 : ℝ)
      / 8750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH0B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbSLTailH0B0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbSLTailH0B0Low s =
      (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (2653479866542897843498623269413053377789224721 : ℝ)
      / 656250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (22207851515463612314626339721987365624264513567 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (1258422399120761601823501850610410098961733643 : ℝ)
      / 78750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (4782760801743354556574857584684422715529165241 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (9831496258098380423942590398028145776748986801 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (2564134137734505335939538096143404846970159293 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (572759676438841951770228445766138314527236617 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH0B0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbSLTailH0B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH0B0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ fbSLTailH0B0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : fbSLTailH0B0Low s =
      (572759676438841951770228445766138314527236617 : ℝ)
      / 1968750000000000000000000000000000000000000
      + (80287977629854907025114501345531297484472057 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (9249492338438613422114513117509459 : ℝ) / 11250000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (32515494719604845760493277268487541 : ℝ)
      / 75000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (1030075873144683838101261511 : ℝ)
      / 11250000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (170210740022254854880417093 : ℝ)
      / 18750000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (52772487151053247 : ℝ)
      / 125000000000000000 * (s - (2 : ℝ)) ^ 6 + (926491710810369 : ℝ) / 125000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold fbSLTailH0B0Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH0B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbSLTailH0B0_iv0 hs h0
  exact fbSLTailH0B0_tail h0.le

private theorem fbSLTailH0B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B0 s := by
  rw [fbSLTailH0B0_eq]
  exact le_trans (fbSLTailH0B0_low_nonneg hs) (fbSLTailH0B0_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 1. -/
private def fbSLTailH0B1 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbSLTailH0B1Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 6250000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2)
    + ((174320962318075887973966669559 : ℝ) / 31250000000000000000000000
    + (-49209201000194644843364673070375273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((112859594603486815663949443843 : ℝ) / 140625000000000000000000000
    + (-930355978861218474998297 : ℝ) / 1125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-29867633775700657 : ℝ) / 281250000000000 + (63382034791358448801391 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-29233497344220666397 : ℝ) / 1125000000000000000 + (3507349567783517 : ℝ) / 112500000000000
    * Real.sqrt 2) * s ^ 4 + ((-8598921639 : ℝ) / 6250000000 + (1752179085703751 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-148420003 : ℝ) / 9375000000 + (177413 : ℝ)
    / 1875000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (43 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH0B1_eq (s : ℝ) : fbSLTailH0B1 s = fbSLTailH0B1Exact s := by
  simp only [fbSLTailH0B1, fbSLTailH0B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH0B1Low (s : ℝ) : ℝ :=
  (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
    + (181124236261657259586617490324026636360248513 : ℝ)
    / 656250000000000000000000000000000000000000 * s - (2293584923994229054684538966995927 : ℝ)
    / 6250000000000000000000000000000 * s ^ 2 - (5970243566595697342898757727874333 : ℝ)
    / 140625000000000000000000000000000 * s ^ 3 + (203679159230994072183745529 : ℝ)
    / 11250000000000000000000000 * s ^ 4 + (56801749306443708006048329 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (22121587014074881 : ℝ) / 187500000000000000 * s ^ 6
    + (289577062771 : ℝ) / 31250000000000000 * s ^ 7

private theorem fbSLTailH0B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH0B1Low s ≤ fbSLTailH0B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH0B1Exact s - fbSLTailH0B1Low s =
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (49209201000194644843364673070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (930355978861218474998297 : ℝ) / 1125000000000000000000 * fsGapHi * s ^ 2
      + (63382034791358448801391 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (3507349567783517 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (1752179085703751 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (177413 : ℝ) / 1875000 * fsGapLo * s ^ 6
      + (43 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH0B1Exact fbSLTailH0B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (49209201000194644843364673070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (930355978861218474998297 : ℝ) / 1125000000000000000000 * fsGapHi * s ^ 2
      + (63382034791358448801391 : ℝ) / 1406250000000000000000 * fsGapLo * s ^ 3
      + (3507349567783517 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (1752179085703751 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (177413 : ℝ) / 1875000 * fsGapLo * s ^ 6
      + (43 : ℝ) / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH0B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ fbSLTailH0B1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbSLTailH0B1Low s =
      (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (8325434773390817220337719210833741821367674163 : ℝ)
      / 656250000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (8366581356554939671855118736102365314088171189 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (4825228939037573309333823248974058404245200929 : ℝ)
      / 78750000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (2448425896668800812696267007258492071309721747 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (6328938118609676003896284539177040248249662267 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (15393255668376764238656550602539983270910477879 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (572326275987013018653180790623268150527236617 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbSLTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH0B1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbSLTailH0B1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * fbSLTailH0B1Low s =
      (572326275987013018653180790623268150527236617 : ℝ)
      / 656250000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (1728889584615556508955408520727455810246692007 : ℝ)
      / 393750000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (5489198865231064623929837619725712305394951113 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (1105599803417325675240828078029848621452147397 : ℝ)
      / 131250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (360052446501199882614389434571599407657548141 : ℝ)
      / 43750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (2272110846966468085997138708488624553293141449 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (71785057731408586866193344401198212346848513 : ℝ)
      / 8750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (4861133243888713428270370126555883137743200929 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold fbSLTailH0B1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * fbSLTailH0B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH0B1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbSLTailH0B1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbSLTailH0B1Low s =
      (4861133243888713428270370126555883137743200929 : ℝ)
      / 1968750000000000000000000000000000000000000
      + (8938147358827030976499544197810792093080745539 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (305035331035233363074892929672066431 : ℝ) / 93750000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (124176086728018379181108342872125667 : ℝ)
      / 140625000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (1204084518854415389056325477 : ℝ)
      / 11250000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (109951936876078056006048329 : ℝ)
      / 18750000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (22170235960620409 : ℝ)
      / 187500000000000000 * (s - (4 : ℝ)) ^ 6 + (289577062771 : ℝ) / 31250000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold fbSLTailH0B1Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH0B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact fbSLTailH0B1_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact fbSLTailH0B1_iv1 h0.le h1
  exact fbSLTailH0B1_tail h1.le

private theorem fbSLTailH0B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B1 s := by
  rw [fbSLTailH0B1_eq]
  exact le_trans (fbSLTailH0B1_low_nonneg hs) (fbSLTailH0B1_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 2. -/
private def fbSLTailH0B2 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbSLTailH0B2Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 6250000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2)
    + ((92278768937940596827303059653 : ℝ) / 18750000000000000000000000
    + (-40533271154064489625094397070375273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((153637595010111295690919747521 : ℝ) / 187500000000000000000000000
    + (-98696038279779215712551 : ℝ) / 150000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((337786687530289187 : ℝ) / 93750000000000000 + (-53302343937783728273143 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-101571292264828819 : ℝ) / 23437500000000000
    + (68284825440517 : ℝ) / 9375000000000 * Real.sqrt 2) * s ^ 4 + ((-7691599 : ℝ) / 390625000
    + (10976022641279 : ℝ) / 23437500000000 * Real.sqrt 2) * s ^ 5 + ((26607361 : ℝ) / 4687500000
    + (19 : ℝ) / 93750 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (11 : ℝ) / 3281250 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH0B2_eq (s : ℝ) : fbSLTailH0B2 s = fbSLTailH0B2Exact s := by
  simp only [fbSLTailH0B2, fbSLTailH0B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH0B2Low (s : ℝ) : ℝ :=
  (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
    + (363621823142719104507542191621317480360248513 : ℝ)
    / 656250000000000000000000000000000000000000 * s - (277786664672506253666557029510523 : ℝ)
    / 2500000000000000000000000000000 * s ^ 2 - (3093471510112277798157974385458017 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 + (5594080933611562350454529 : ℝ)
    / 937500000000000000000000 * s ^ 4 + (502031471339231706769041 : ℝ) / 781250000000000000000000
    * s ^ 5 + (55901727768503 : ℝ) / 9375000000000000 * s ^ 6 + (74077853267 : ℝ)
    / 15625000000000000 * s ^ 7

private theorem fbSLTailH0B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH0B2Low s ≤ fbSLTailH0B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH0B2Exact s - fbSLTailH0B2Low s =
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (40533271154064489625094397070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (98696038279779215712551 : ℝ) / 150000000000000000000 * fsGapHi * s ^ 2
      + (53302343937783728273143 : ℝ) / 3750000000000000000000 * fsGapHi * s ^ 3
      + (68284825440517 : ℝ) / 9375000000000 * fsGapLo * s ^ 4 + (10976022641279 : ℝ)
      / 23437500000000 * fsGapLo * s ^ 5 + (19 : ℝ) / 93750 * fsGapLo * s ^ 6
      + (11 : ℝ) / 3281250 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH0B2Exact fbSLTailH0B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (40533271154064489625094397070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (98696038279779215712551 : ℝ) / 150000000000000000000 * fsGapHi * s ^ 2
      + (53302343937783728273143 : ℝ) / 3750000000000000000000 * fsGapHi * s ^ 3
      + (68284825440517 : ℝ) / 9375000000000 * fsGapLo * s ^ 4 + (10976022641279 : ℝ)
      / 23437500000000 * fsGapLo * s ^ 5 + (19 : ℝ) / 93750 * fsGapLo * s ^ 6
      + (11 : ℝ) / 3281250 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH0B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ fbSLTailH0B2Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * fbSLTailH0B2Low s =
      (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (9417673593438379119194652996670958470088171189 : ℝ)
      / 656250000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (10483259555467746782091641921841496191529165241 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (11021356663302575644497973753228782551370159293 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (2218773850790094811139292311544859677602230669 : ℝ)
      / 26250000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (11107135988542073274575028157099524539852147397 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (3990633486393065721583841854508647281764380483 : ℝ)
      / 218750000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (2182809537783415352727222059299290163247733643 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH0B2Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * fbSLTailH0B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH0B2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ fbSLTailH0B2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : fbSLTailH0B2Low s =
      (2182809537783415352727222059299290163247733643 : ℝ)
      / 656250000000000000000000000000000000000000
      + (826941576326177576084757212892272324360248513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (43625032761921185967188061520404857 : ℝ) / 62500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (35524645058528163903227692814541983 : ℝ)
      / 187500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (18994433775676280112911513 : ℝ)
      / 937500000000000000000000 * (s - (4 : ℝ)) ^ 4 + (615079434811123306769041 : ℝ)
      / 781250000000000000000000 * (s - (4 : ℝ)) ^ 5 + (285731178516943 : ℝ) / 46875000000000000
      * (s - (4 : ℝ)) ^ 6 + (74077853267 : ℝ) / 15625000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold fbSLTailH0B2Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH0B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B2Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact fbSLTailH0B2_iv0 hs h0
  exact fbSLTailH0B2_tail h0.le

private theorem fbSLTailH0B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B2 s := by
  rw [fbSLTailH0B2_eq]
  exact le_trans (fbSLTailH0B2_low_nonneg hs) (fbSLTailH0B2_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 0, Bernstein coefficient 3. -/
private def fbSLTailH0B3 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) L M

private def fbSLTailH0B3Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 18750000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * Real.sqrt 2)
    + ((399824802425178304351130587853 : ℝ) / 281250000000000000000000000
    + (-31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((21158528538959829786762261653 : ℝ) / 93750000000000000000000000
    + (-9013430581553046681041 : ℝ) / 70312500000000000000 * Real.sqrt 2) * s ^ 2
    + ((78772250416702689 : ℝ) / 15625000000000000 + (10501208971209579997223 : ℝ)
    / 1875000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-229329289883167663 : ℝ) / 281250000000000000 + (84339736800139 : ℝ) / 28125000000000
    * Real.sqrt 2) * s ^ 4 + ((-188534933 : ℝ) / 2343750000 + (43667404053803 : ℝ) / 140625000000000
    * Real.sqrt 2) * s ^ 5 + ((-33544627 : ℝ) / 7031250000 + (14314 : ℝ) / 703125 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (3229 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH0B3_eq (s : ℝ) : fbSLTailH0B3 s = fbSLTailH0B3Exact s := by
  simp only [fbSLTailH0B3, fbSLTailH0B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH0B3Low (s : ℝ) : ℝ :=
  (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
    + (182039803341260316476155630972869441453416171 : ℝ)
    / 656250000000000000000000000000000000000000 * s + (156099031610845154016713401145621 : ℝ)
    / 3515625000000000000000000000000 * s ^ 2 + (810120739945680852524807784576617 : ℝ)
    / 62500000000000000000000000000000 * s ^ 3 + (9634147064115599360116943 : ℝ)
    / 2812500000000000000000000 * s ^ 4 + (1681431302212630659206437 : ℝ)
    / 4687500000000000000000000 * s ^ 5 + (844429511588209 : ℝ) / 35156250000000000 * s ^ 6
    + (21745217109013 : ℝ) / 23437500000000000 * s ^ 7

private theorem fbSLTailH0B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH0B3Low s ≤ fbSLTailH0B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH0B3Exact s - fbSLTailH0B3Low s =
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9013430581553046681041 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (10501208971209579997223 : ℝ) / 1875000000000000000000 * fsGapLo * s ^ 3
      + (84339736800139 : ℝ) / 28125000000000 * fsGapLo * s ^ 4 + (43667404053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (14314 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH0B3Exact fbSLTailH0B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9013430581553046681041 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (10501208971209579997223 : ℝ) / 1875000000000000000000 * fsGapLo * s ^ 3
      + (84339736800139 : ℝ) / 28125000000000 * fsGapLo * s ^ 4 + (43667404053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (14314 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH0B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLTailH0B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLTailH0B3Low s =
      (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (56728704739275224337286340820695312486716171 : ℝ)
      / 13125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (27253690820447267086313613552710263352103022489 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2423515937325644156267537675656473492206980669 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1149362075511375601419012482148283123832019021 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (16564777679905630476037176042938324362172629553 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2360149332386972184902837575828346207361733643 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (225518866594738914776171947769391521208373513 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH0B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLTailH0B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH0B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLTailH0B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLTailH0B3Low s =
      (225518866594738914776171947769391521208373513 : ℝ)
      / 246093750000000000000000000000000000000000
      + (828309867370518302951441195944194150860248513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (60641421748066596396032010366868019 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (5768201766512853917288182953729851 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (7891543148258598368868127 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (816101607780350819735479 : ℝ)
      / 1562500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (2145508582465691 : ℝ) / 70312500000000000
      * (s - (1 : ℝ)) ^ 6 + (21745217109013 : ℝ) / 23437500000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLTailH0B3Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH0B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLTailH0B3_iv0 hs h0
  exact fbSLTailH0B3_tail h0.le

private theorem fbSLTailH0B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH0B3 s := by
  rw [fbSLTailH0B3_eq]
  exact le_trans (fbSLTailH0B3_low_nonneg hs) (fbSLTailH0B3_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 0. -/
private def fbSLTailH1B0 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB0 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M

private def fbSLTailH1B0Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 18750000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * Real.sqrt 2)
    + ((399824802425178304351130587853 : ℝ) / 281250000000000000000000000
    + (-31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((21158528538959829786762261653 : ℝ) / 93750000000000000000000000
    + (-9013430581553046681041 : ℝ) / 70312500000000000000 * Real.sqrt 2) * s ^ 2
    + ((78772250416702689 : ℝ) / 15625000000000000 + (10501208971209579997223 : ℝ)
    / 1875000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-229329289883167663 : ℝ) / 281250000000000000 + (84339736800139 : ℝ) / 28125000000000
    * Real.sqrt 2) * s ^ 4 + ((-188534933 : ℝ) / 2343750000 + (43667404053803 : ℝ) / 140625000000000
    * Real.sqrt 2) * s ^ 5 + ((-33544627 : ℝ) / 7031250000 + (14314 : ℝ) / 703125 * Real.sqrt
    2) * s ^ 6 + ((0 : ℝ) + (3229 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH1B0_eq (s : ℝ) : fbSLTailH1B0 s = fbSLTailH1B0Exact s := by
  simp only [fbSLTailH1B0, fbSLTailH1B0Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB0,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH1B0Low (s : ℝ) : ℝ :=
  (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
    + (182039803341260316476155630972869441453416171 : ℝ)
    / 656250000000000000000000000000000000000000 * s + (156099031610845154016713401145621 : ℝ)
    / 3515625000000000000000000000000 * s ^ 2 + (810120739945680852524807784576617 : ℝ)
    / 62500000000000000000000000000000 * s ^ 3 + (9634147064115599360116943 : ℝ)
    / 2812500000000000000000000 * s ^ 4 + (1681431302212630659206437 : ℝ)
    / 4687500000000000000000000 * s ^ 5 + (844429511588209 : ℝ) / 35156250000000000 * s ^ 6
    + (21745217109013 : ℝ) / 23437500000000000 * s ^ 7

private theorem fbSLTailH1B0_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH1B0Low s ≤ fbSLTailH1B0Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH1B0Exact s - fbSLTailH1B0Low s =
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9013430581553046681041 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (10501208971209579997223 : ℝ) / 1875000000000000000000 * fsGapLo * s ^ 3
      + (84339736800139 : ℝ) / 28125000000000 * fsGapLo * s ^ 4 + (43667404053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (14314 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH1B0Exact fbSLTailH1B0Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (31857341307934334406824121070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (9013430581553046681041 : ℝ) / 70312500000000000000 * fsGapHi * s ^ 2
      + (10501208971209579997223 : ℝ) / 1875000000000000000000 * fsGapLo * s ^ 3
      + (84339736800139 : ℝ) / 28125000000000 * fsGapLo * s ^ 4 + (43667404053803 : ℝ)
      / 140625000000000 * fsGapLo * s ^ 5 + (14314 : ℝ) / 703125 * fsGapLo * s ^ 6
      + (3229 : ℝ) / 4921875 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH1B0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLTailH1B0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLTailH1B0Low s =
      (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (56728704739275224337286340820695312486716171 : ℝ)
      / 13125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (27253690820447267086313613552710263352103022489 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2423515937325644156267537675656473492206980669 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1149362075511375601419012482148283123832019021 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (16564777679905630476037176042938324362172629553 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2360149332386972184902837575828346207361733643 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (225518866594738914776171947769391521208373513 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH1B0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLTailH1B0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH1B0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLTailH1B0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLTailH1B0Low s =
      (225518866594738914776171947769391521208373513 : ℝ)
      / 246093750000000000000000000000000000000000
      + (828309867370518302951441195944194150860248513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (60641421748066596396032010366868019 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (5768201766512853917288182953729851 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (7891543148258598368868127 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (816101607780350819735479 : ℝ)
      / 1562500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (2145508582465691 : ℝ) / 70312500000000000
      * (s - (1 : ℝ)) ^ 6 + (21745217109013 : ℝ) / 23437500000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLTailH1B0Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH1B0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLTailH1B0_iv0 hs h0
  exact fbSLTailH1B0_tail h0.le

private theorem fbSLTailH1B0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B0 s := by
  rw [fbSLTailH1B0_eq]
  exact le_trans (fbSLTailH1B0_low_nonneg hs) (fbSLTailH1B0_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 1. -/
private def fbSLTailH1B1 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB1 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbSLTailH1B1Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 6250000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2)
    + ((112751920053551208188581959147 : ℝ) / 31250000000000000000000000
    + (-23181411461804179188553845070375273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((20052949491481332350045478463 : ℝ) / 37500000000000000000000000
    + (-83379365820498909023869 : ℝ) / 750000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((2498014327471007617 : ℝ) / 93750000000000000 + (179316851592298688239819 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1047468214140401 : ℝ) / 1875000000000000
    + (100394648159761 : ℝ) / 9375000000000 * Real.sqrt 2) * s ^ 4 + ((-90421667 : ℝ) / 195312500
    + (2724281784377 : ℝ) / 1953125000000 * Real.sqrt 2) * s ^ 5 + ((-160785869 : ℝ) / 4687500000
    + (57161 : ℝ) / 468750 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (2581 : ℝ) / 656250 * Real.sqrt
    2) * s ^ 7

private theorem fbSLTailH1B1_eq (s : ℝ) : fbSLTailH1B1 s = fbSLTailH1B1Exact s := by
  simp only [fbSLTailH1B1, fbSLTailH1B1Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB1,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH1B1Low (s : ℝ) : ℝ :=
  (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
    + (728616996904842794349391594215899168360248513 : ℝ)
    / 656250000000000000000000000000000000000000 * s + (14157137993181683662068013115977589 : ℝ)
    / 37500000000000000000000000000000 * s ^ 2 + (35351289658215763943271245287401103 : ℝ)
    / 375000000000000000000000000000000 * s ^ 3 + (13674213194619636369779357 : ℝ)
    / 937500000000000000000000 * s ^ 4 + (294849957718349738109349 : ℝ) / 195312500000000000000000
    * s ^ 5 + (6475927453863157 : ℝ) / 46875000000000000 * s ^ 6 + (17381358116557 : ℝ)
    / 3125000000000000 * s ^ 7

private theorem fbSLTailH1B1_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH1B1Low s ≤ fbSLTailH1B1Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH1B1Exact s - fbSLTailH1B1Low s =
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (23181411461804179188553845070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (83379365820498909023869 : ℝ) / 750000000000000000000 * fsGapHi * s ^ 2
      + (179316851592298688239819 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (100394648159761 : ℝ) / 9375000000000 * fsGapLo * s ^ 4 + (2724281784377 : ℝ)
      / 1953125000000 * fsGapLo * s ^ 5 + (57161 : ℝ) / 468750 * fsGapLo * s ^ 6
      + (2581 : ℝ) / 656250 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH1B1Exact fbSLTailH1B1Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (23181411461804179188553845070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (83379365820498909023869 : ℝ) / 750000000000000000000 * fsGapHi * s ^ 2
      + (179316851592298688239819 : ℝ) / 3750000000000000000000 * fsGapLo * s ^ 3
      + (100394648159761 : ℝ) / 9375000000000 * fsGapLo * s ^ 4 + (2724281784377 : ℝ)
      / 1953125000000 * fsGapLo * s ^ 5 + (57161 : ℝ) / 468750 * fsGapLo * s ^ 6
      + (2581 : ℝ) / 656250 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH1B1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLTailH1B1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLTailH1B1Low s =
      (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (173836065955446909910277516488031754340148513 : ℝ)
      / 13125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (28509010798912244333675992485382068463603022489 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2602290039460771516419748544553396061819480669 : ℝ)
      / 32812500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (11424560313616981625346779919490862381288171189 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (18848604044979922536248580518474671413922629553 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2770376957343277953221863027024186063461733643 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (273310833729024702691908580159908944489623513 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH1B1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLTailH1B1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH1B1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLTailH1B1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLTailH1B1Low s =
      (273310833729024702691908580159908944489623513 : ℝ)
      / 82031250000000000000000000000000000000000
      + (1453521902108993584637565353833970574110248513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (286925392078660873189663824621979199 : ℝ) / 375000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (64000300054507141626617717287401103 : ℝ)
      / 375000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (22875894676242825684403733 : ℝ)
      / 937500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (479561176592909725609349 : ℝ)
      / 195312500000000000000000 * (s - (1 : ℝ)) ^ 5 + (4150485028050821 : ℝ) / 23437500000000000
      * (s - (1 : ℝ)) ^ 6 + (17381358116557 : ℝ) / 3125000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLTailH1B1Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH1B1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLTailH1B1_iv0 hs h0
  exact fbSLTailH1B1_tail h0.le

private theorem fbSLTailH1B1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B1 s := by
  rw [fbSLTailH1B1_eq]
  exact le_trans (fbSLTailH1B1_low_nonneg hs) (fbSLTailH1B1_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 2. -/
private def fbSLTailH1B2 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB2 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbSLTailH1B2Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 6250000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2)
    + ((276686717896128944780361167029 : ℝ) / 93750000000000000000000000
    + (-14505481615674023970283569070375273 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((16400161637214932376455455517 : ℝ) / 70312500000000000000000000
    + (299946497873973033618361 : ℝ) / 1125000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-845313396802817321 : ℝ) / 14062500000000000 + (19027714515113620894889 : ℝ)
    / 112500000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-20739615143765580973 : ℝ) / 1125000000000000000 + (4277985313045373 : ℝ) / 112500000000000
    * Real.sqrt 2) * s ^ 4 + ((-14139777159 : ℝ) / 6250000000 + (2794516306723511 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-897992923 : ℝ) / 9375000000 + (633941 : ℝ)
    / 1875000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (51619 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH1B2_eq (s : ℝ) : fbSLTailH1B2 s = fbSLTailH1B2Exact s := by
  simp only [fbSLTailH1B2, fbSLTailH1B2Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB2,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH1B2Low (s : ℝ) : ℝ :=
  (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
    + (911114583785904639270316295513190012360248513 : ℝ)
    / 656250000000000000000000000000000000000000 * s + (68659099147419595320202536912267557 : ℝ)
    / 112500000000000000000000000000000 * s ^ 2 + (2014674475375565244307064001572693 : ℝ)
    / 11250000000000000000000000000000 * s ^ 3 + (397602333495187848647541401 : ℝ)
    / 11250000000000000000000000 * s ^ 4 + (89315430564083735798129369 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (71692937534240017 : ℝ) / 187500000000000000 * s ^ 6
    + (347620427980843 : ℝ) / 31250000000000000 * s ^ 7

private theorem fbSLTailH1B2_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH1B2Low s ≤ fbSLTailH1B2Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH1B2Exact s - fbSLTailH1B2Low s =
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (14505481615674023970283569070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (299946497873973033618361 : ℝ) / 1125000000000000000000 * fsGapLo * s ^ 2
      + (19027714515113620894889 : ℝ) / 112500000000000000000 * fsGapLo * s ^ 3
      + (4277985313045373 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (2794516306723511 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (633941 : ℝ) / 1875000 * fsGapLo * s ^ 6 + (51619 : ℝ)
      / 6562500 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH1B2Exact fbSLTailH1B2Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 625000000000000000000000000000 * fsGapHi
      + (14505481615674023970283569070375273 : ℝ) / 13125000000000000000000000000000 * fsGapHi * s
      + (299946497873973033618361 : ℝ) / 1125000000000000000000 * fsGapLo * s ^ 2
      + (19027714515113620894889 : ℝ) / 112500000000000000000 * fsGapLo * s ^ 3
      + (4277985313045373 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (2794516306723511 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (633941 : ℝ) / 1875000 * fsGapLo * s ^ 6 + (51619 : ℝ)
      / 6562500 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH1B2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLTailH1B2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLTailH1B2Low s =
      (54171335380051038783431865511467269038416171 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (177486017693068146808696010513977571220148513 : ℝ)
      / 13125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (89270273451033650735449595786873299407809067467 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (926712166622045487738349749616541729435660223 : ℝ)
      / 10937500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (12507324295472653439949996645966629103088171189 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (63508851436705104089000607675166448809517888659 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3195720997350562839808525279582252147061733643 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (324165556378060632336835847455079646208373513 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH1B2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLTailH1B2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH1B2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLTailH1B2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLTailH1B2Low s =
      (324165556378060632336835847455079646208373513 : ℝ)
      / 82031250000000000000000000000000000000000
      + (2174666170418581211820181059573199452360248513 : ℝ)
      / 656250000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (158985915794406359599954703159448347 : ℝ) / 112500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (4231387935174465695886005819572693 : ℝ)
      / 11250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (183613071590203423285482377 : ℝ)
      / 2812500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (136711210477186367798129369 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (86292995509435423 : ℝ)
      / 187500000000000000 * (s - (1 : ℝ)) ^ 6 + (347620427980843 : ℝ) / 31250000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLTailH1B2Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH1B2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLTailH1B2_iv0 hs h0
  exact fbSLTailH1B2_tail h0.le

private theorem fbSLTailH1B2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B2 s := by
  rw [fbSLTailH1B2_eq]
  exact le_trans (fbSLTailH1B2_low_nonneg hs) (fbSLTailH1B2_low_le hs)

/-- Spin `ℓ ≥ 4` tail test polynomial, half 1, Bernstein coefficient 3. -/
private def fbSLTailH1B3 (q : ℝ) : ℝ :=
  let X := 7 + q
  let L := (30 : ℝ)
  let U := 30 + 16 * q + 2 * q ^ 2
  let M := (L + U) / 2
  bernB3 (fbTail_c0 X) (fbTail_c1 X) (fbTail_c2 X) (fbTail_c3 X) M U

private def fbSLTailH1B3Exact (s : ℝ) : ℝ :=
  ((45224555903400164468444639461603215317 : ℝ) / 18750000000000000000000000000000000
    + (-2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * Real.sqrt 2)
    + ((215117675631604264994976456617 : ℝ) / 281250000000000000000000000
    + (-5829551769543868752013293070375273 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-42641778040741547518464962891 : ℝ) / 562500000000000000000000000
    + (561601314599745300515017 : ℝ) / 2250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-6773118847389573623 : ℝ) / 93750000000000000 + (1243090870561723504752781 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-681354822864560441 : ℝ) / 45000000000000000 + (2453933282328797 : ℝ) / 112500000000000
    * Real.sqrt 2) * s ^ 4 + ((-26925087569 : ℝ) / 18750000000 + (1256782769038147 : ℝ)
    / 562500000000000 * Real.sqrt 2) * s ^ 5 + ((-5373257417 : ℝ) / 112500000000 + (1062911 : ℝ)
    / 11250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (557 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem fbSLTailH1B3_eq (s : ℝ) : fbSLTailH1B3 s = fbSLTailH1B3Exact s := by
  simp only [fbSLTailH1B3, fbSLTailH1B3Exact, fbTail_c0, fbTail_c1, fbTail_c2, fbTail_c3, bernB3,
    fbPhiA_c0, fbPhiA_c1, fbPhiA_c2, fbPhiA_c3, fbPhiB_c0, fbPhiB_c1, fbPhiB_c2, fbPhiB_c3]
  ring

private def fbSLTailH1B3Low (s : ℝ) : ℝ :=
  (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
    + (121512463407440720465693444090053428484472057 : ℝ)
    / 218750000000000000000000000000000000000000 * s + (62365708358881470206214853568711029 : ℝ)
    / 225000000000000000000000000000000 * s ^ 2 + (31507390223999024195446401472481699 : ℝ)
    / 375000000000000000000000000000000 * s ^ 3 + (176699867185911387250656889 : ℝ)
    / 11250000000000000000000000 * s ^ 4 + (32320220328555693576457613 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (96585741009225907 : ℝ) / 1125000000000000000 * s ^ 6
    + (3751033115429 : ℝ) / 375000000000000000 * s ^ 7

private theorem fbSLTailH1B3_low_le {s : ℝ} (hs : 0 ≤ s) :
    fbSLTailH1B3Low s ≤ fbSLTailH1B3Exact s := by
  have hlo := fsGapLo_nonneg
  have hhi := fsGapHi_nonneg
  have hd : fbSLTailH1B3Exact s - fbSLTailH1B3Low s =
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (5829551769543868752013293070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (561601314599745300515017 : ℝ) / 2250000000000000000000 * fsGapLo * s ^ 2
      + (1243090870561723504752781 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (2453933282328797 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (1256782769038147 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (1062911 : ℝ) / 11250000 * fsGapLo * s ^ 6
      + (557 : ℝ) / 78750000 * fsGapLo * s ^ 7 := by
    unfold fbSLTailH1B3Exact fbSLTailH1B3Low fsGapLo fsGapHi
    ring
  have hrem : 0 ≤
      (2431760643669266853333644690125091 : ℝ) / 1875000000000000000000000000000 * fsGapHi
      + (5829551769543868752013293070375273 : ℝ) / 39375000000000000000000000000000 * fsGapHi * s
      + (561601314599745300515017 : ℝ) / 2250000000000000000000 * fsGapLo * s ^ 2
      + (1243090870561723504752781 : ℝ) / 11250000000000000000000 * fsGapLo * s ^ 3
      + (2453933282328797 : ℝ) / 112500000000000 * fsGapLo * s ^ 4 + (1256782769038147 : ℝ)
      / 562500000000000 * fsGapLo * s ^ 5 + (1062911 : ℝ) / 11250000 * fsGapLo * s ^ 6
      + (557 : ℝ) / 78750000 * fsGapLo * s ^ 7 := by
    positivity
  linarith

private theorem fbSLTailH1B3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ fbSLTailH1B3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * fbSLTailH1B3Low s =
      (18057111793350346261143955170489089679472057 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (20126218825632153745234944948880376455572057 : ℝ)
      / 4375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (30996931874744519872945278640146172287853022489 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2955701380185953498361951477722364601356980669 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (4522516804702699055570952010726492705796057063 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (23419692394736102548847275946224833523672629553 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3602947592372542351046621090211359376911733643 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (372101138136996110238459594243505491208373513 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 7 := by
    unfold fbSLTailH1B3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * fbSLTailH1B3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem fbSLTailH1B3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ fbSLTailH1B3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : fbSLTailH1B3Low s =
      (372101138136996110238459594243505491208373513 : ℝ)
      / 246093750000000000000000000000000000000000
      + (2822925773809070418120631826579510623110248513 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (180564032187325869479590145573972609 : ℝ) / 281250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (20725150935795186868608503090827233 : ℝ)
      / 125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (9004760247116673577500929 : ℝ)
      / 351562500000000000000000 * (s - (1 : ℝ)) ^ 4 + (13994244338083161575485871 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (24166128176162479 : ℝ) / 281250000000000000
      * (s - (1 : ℝ)) ^ 6 + (3751033115429 : ℝ) / 375000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold fbSLTailH1B3Low
    ring
  rw [key]
  positivity

private theorem fbSLTailH1B3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact fbSLTailH1B3_iv0 hs h0
  exact fbSLTailH1B3_tail h0.le

private theorem fbSLTailH1B3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fbSLTailH1B3 s := by
  rw [fbSLTailH1B3_eq]
  exact le_trans (fbSLTailH1B3_low_nonneg hs) (fbSLTailH1B3_low_le hs)

end fbCases


/-! ## I. Block positivity for `ising3dDualAlpha7Spin2Gap` -/

section fbBlocks

/-- Every scalar block with `Δ ≥ 7/5` pairs nonnegatively with `ising3dDualAlpha7Spin2Gap`. -/
theorem ising3dDualAlpha7Spin2Gap_scalar_nonneg {Δ : ℝ} (h12 : 1 / 2 < Δ) (hΔ : (7 : ℝ) / 5 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2Gap (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inl ⟨rfl, h12⟩)
  · rw [fbRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (7 : ℝ) / 5 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (7 : ℝ) / 5 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((7 : ℝ) / 5 + s) * ((7 : ℝ) / 5 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hDs]
    exact fbScPairVal_nonneg hs
  · intro t ht
    rw [fbRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (7 : ℝ) / 5 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (17 : ℝ) / 5 + q := by linarith
    have hDs : Δ = (7 : ℝ) / 5 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((7 : ℝ) / 5 + s) * ((7 : ℝ) / 5 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hp]
    refine fsCubic_halves_nonneg (L := (-9 : ℝ) / 4) (U := q ^ 2 + ((-56 : ℝ) / 25)) ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nlinarith [sq_nonneg ((7 : ℝ) / 5 + s - 3 / 2)]
    · rw [hq_def]; nlinarith [mul_nonneg hs ht, sq_nonneg t]
    · exact fbScTailH0B0_nonneg hq
    · exact fbScTailH0B1_nonneg hq
    · exact fbScTailH0B2_nonneg hq
    · exact fbScTailH0B3_nonneg hq
    · exact fbScTailH1B0_nonneg hq
    · exact fbScTailH1B1_nonneg hq
    · exact fbScTailH1B2_nonneg hq
    · exact fbScTailH1B3_nonneg hq

/-- Every spin-2 block with `Δ ≥ 307/100` pairs nonnegatively with `ising3dDualAlpha7Spin2Gap`. -/
theorem ising3dDualAlpha7Spin2Gap_spin2_nonneg {Δ : ℝ} (hΔ : (307 : ℝ) / 100 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 2) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2Gap (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by norm_num, by push_cast; linarith⟩)
  · rw [fbRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (307 : ℝ) / 100 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (307 : ℝ) / 100 + s := by linarith
    have hC2 : casimir3d Δ 2 = ((307 : ℝ) / 100 + s) * ((307 : ℝ) / 100 + s - 3) + 6 := by
      unfold casimir3d; rw [hDs]; push_cast; ring
    rw [hC2, hDs]
    exact fbS2PairVal_nonneg hs
  · intro t ht
    rw [fbRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (307 : ℝ) / 100 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (507 : ℝ) / 100 + q := by linarith
    have hDs : Δ = (307 : ℝ) / 100 + s := by linarith
    have hC2 : casimir3d Δ 2 = ((307 : ℝ) / 100 + s) * ((307 : ℝ) / 100 + s - 3) + 6 := by
      unfold casimir3d; rw [hDs]; push_cast; ring
    rw [hC2, hp]
    refine fsCubic_halves_nonneg (L := (62149 : ℝ) / 10000)
      (U := ((307 : ℝ) / 100 + q) * ((307 : ℝ) / 100 + q - 3) + 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nlinarith [sq_nonneg s]
    · rw [hq_def]; nlinarith [mul_nonneg hs ht, sq_nonneg t]
    · exact fbS2TailH0B0_nonneg hq
    · exact fbS2TailH0B1_nonneg hq
    · exact fbS2TailH0B2_nonneg hq
    · exact fbS2TailH0B3_nonneg hq
    · exact fbS2TailH1B0_nonneg hq
    · exact fbS2TailH1B1_nonneg hq
    · exact fbS2TailH1B2_nonneg hq
    · exact fbS2TailH1B3_nonneg hq

/-- Every unitary block of spin `ℓ ≥ 4` (even, `Δ ≥ ℓ + 1`) pairs nonnegatively with
`ising3dDualAlpha7Spin2Gap`. -/
theorem ising3dDualAlpha7Spin2Gap_spin4_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Spin2Gap j * B.crossingVec j := by
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Spin2Gap (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [fbRadialBasisVec3D7_pair_eq]
    set m : ℝ := (ℓ : ℝ) - 4 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 5 + x := by linarith
    have hℓm : (ℓ : ℝ) = 4 + m := by linarith
    have hC2_lo : 30 + 7 * x + x ^ 2 ≤ casimir3d (5 + x) ℓ := by
      unfold casimir3d
      rw [hℓm, hx_def]
      nlinarith [sq_nonneg m]
    have hC2_hi : casimir3d (5 + x) ℓ ≤ 30 + 16 * x + 2 * x ^ 2 := by
      unfold casimir3d
      rw [hℓm, hx_def]
      nlinarith [mul_nonneg hm hs, sq_nonneg s]
    rw [hDx]
    refine fsCubic_halves_nonneg (L := 30 + 7 * x + x ^ 2) (U := 30 + 16 * x + 2 * x ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fbSLPairH0B0_nonneg hx
    · exact fbSLPairH0B1_nonneg hx
    · exact fbSLPairH0B2_nonneg hx
    · exact fbSLPairH0B3_nonneg hx
    · exact fbSLPairH1B0_nonneg hx
    · exact fbSLPairH1B1_nonneg hx
    · exact fbSLPairH1B2_nonneg hx
    · exact fbSLPairH1B3_nonneg hx
  · intro t ht
    rw [fbRadialBasisVec3D7_tail_eq]
    set m : ℝ := (ℓ : ℝ) - 4 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 7 + q := by linarith
    have hℓm : (ℓ : ℝ) = 4 + m := by linarith
    have hΔms : Δ = 5 + m + s := by linarith
    have hC2_lo : (30 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      rw [hℓm, hΔms]
      nlinarith [mul_nonneg hm hs, sq_nonneg m, sq_nonneg s]
    have hC2_hi : casimir3d Δ ℓ ≤ 30 + 16 * q + 2 * q ^ 2 := by
      unfold casimir3d
      rw [hℓm, hΔms, hq_def]
      nlinarith [mul_nonneg hm hs, mul_nonneg hm ht, mul_nonneg hs ht, sq_nonneg s,
        sq_nonneg t]
    rw [hp]
    refine fsCubic_halves_nonneg (L := (30 : ℝ)) (U := 30 + 16 * q + 2 * q ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fbSLTailH0B0_nonneg hq
    · exact fbSLTailH0B1_nonneg hq
    · exact fbSLTailH0B2_nonneg hq
    · exact fbSLTailH0B3_nonneg hq
    · exact fbSLTailH1B0_nonneg hq
    · exact fbSLTailH1B1_nonneg hq
    · exact fbSLTailH1B2_nonneg hq
    · exact fbSLTailH1B3_nonneg hq

end fbBlocks


/-! ## J. Headline theorems -/

section Spin2Headline

/-- **First spin-2 primary at `Λ = 7`, zero scalar gap:** every unitary 3D `SO(4, 1)`
crossing-equation solution at `Δ_σ = 51815 / 100000` (the hypotheses of
`Unitary3DCrossingSolution7`) contains a spin-2 primary with `Δ < 315 / 100`. -/
theorem bootstrap3d_ising_lambda7_first_spin2_lt
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 2 ∧ S.dim i < (315 : ℝ) / 100 :=
  S.exists_spin2_lt (Δ₀ := 1 / 2) ising3dDualAlpha7Spin2
    (fun i hi => by
      rcases (S.block i).hunit with ⟨_, h⟩ | ⟨h2, _, _⟩
      · exact h.le
      · omega)
    ising3dDualAlpha7Spin2_identity_pos
    (fun _ B h12 hΔ => ising3dDualAlpha7Spin2_scalar_nonneg h12 hΔ B)
    (fun _ B hΔ => ising3dDualAlpha7Spin2_spin2_nonneg (by linarith) B)
    (fun _ _ B hℓ _ hΔ => ising3dDualAlpha7Spin2_spin4_nonneg hℓ hΔ B)

/-- The spin-2 primary of `bootstrap3d_ising_lambda7_first_spin2_lt` lies in `[3, 315 / 100)`. -/
theorem bootstrap3d_ising_lambda7_first_spin2_window
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 2 ∧ 3 ≤ S.dim i ∧ S.dim i < (315 : ℝ) / 100 := by
  obtain ⟨i, hs, hd⟩ := bootstrap3d_ising_lambda7_first_spin2_lt S
  refine ⟨i, hs, ?_, hd⟩
  rcases (S.block i).hunit with ⟨h0, _⟩ | ⟨_, _, h⟩
  · omega
  · rw [hs] at h; norm_num at h; linarith

/-- **First spin-2 primary at `Λ = 7`, given `Δ_ε ≥ 7 / 5`:** if every scalar of a solution at
`Δ_σ = 51815 / 100000` has `Δ ≥ 7 / 5`, it contains a spin-2 primary with `Δ < 307 / 100`. -/
theorem bootstrap3d_ising_lambda7_first_spin2_lt_of_gap
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma)
    (hgap : ∀ i : S.ι, S.spin i = 0 → (7 : ℝ) / 5 ≤ S.dim i) :
    ∃ i : S.ι, S.spin i = 2 ∧ S.dim i < (307 : ℝ) / 100 :=
  S.exists_spin2_lt (Δ₀ := 7 / 5) ising3dDualAlpha7Spin2Gap hgap
    ising3dDualAlpha7Spin2Gap_identity_pos
    (fun _ B h12 hΔ => ising3dDualAlpha7Spin2Gap_scalar_nonneg h12 hΔ B)
    (fun _ B hΔ => ising3dDualAlpha7Spin2Gap_spin2_nonneg hΔ B)
    (fun _ _ B hℓ _ hΔ => ising3dDualAlpha7Spin2Gap_spin4_nonneg hℓ hΔ B)

end Spin2Headline

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
