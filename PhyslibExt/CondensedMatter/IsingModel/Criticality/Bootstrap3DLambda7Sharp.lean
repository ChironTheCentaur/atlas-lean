/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# Re-optimised `Λ = 7` 3D Bootstrap Certificate: `Δ_ε < 301 / 200`

`Bootstrap3DHighOrder` proves, for every unitary `Λ = 7` (10-component) 3D `SO(4, 1)` crossing
solution at `Δ_σ = 51815 / 100000`, that some scalar has `Δ_ε < 38 / 25 = 1.52`. This module keeps
the same framework, the same hypotheses (`Unitary3DCrossingSolution7`) and the same reductions,
and replaces the dual functional by a re-optimised one, `ising3dDualAlpha7Sharp`. It proves:

* **`Δ_ε < 301 / 200` (`1.505`)**
* **`ν = 1 / (3 - Δ_ε) < 200 / 299` (`≈ 0.66890`)**

## Method

The reductions are those of `Bootstrap3DHighOrder`: the paired `(k = 0, 1)` radial term plus the
nonnegative tail, the exact cubic dependence on the Casimir `C_2`, the convex `C_2` ranges of the
spinning blocks and the cubic Bernstein reduction in `C_2`. They leave the same `13` univariate test
polynomials of degree `7` in a parameter `s ≥ 0`, with coefficients in `ℚ(√2)`. Each is certified as
follows. Replacing `√2` coefficientwise by a twelve-digit rational bound gives a rational polynomial
that is pointwise below it for `s ≥ 0`. That polynomial is nonnegative on `[0, S]` because on each
of a few explicit subintervals `[l, h]` all of its degree-`7` Bernstein coefficients are
nonnegative, and on `[S, ∞)` because all coefficients of its expansion in `s - S` are nonnegative.
There are `37` subintervals in total. No grid in `Δ` or in the spin is used.

The functional was found by a floating-point linear program over exactly these `13` families
(the program is not part of the proof). That program was infeasible at a gap of `1.502`, so
`301 / 200` is close to the limit of the `Λ = 7` framework with these reductions; going
substantially lower needs a higher derivative order.

The `Δ_σ`-independent radial-basis lemmas of Sections B and C are restated (with new names) from
the uniform-strip module, so that this file only depends on `Bootstrap3DHighOrder`.

## Scope note

As in `Bootstrap3DHighOrder`, every theorem is an exact consequence of the unitary 3D
`SO(4, 1)` radial-block crossing-equation hypotheses packaged in `Unitary3DCrossingSolution7`.
Nothing here derives conformal invariance or the scaling limit of the lattice `ℤ³` Ising model.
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

section SharpSqrtTwo

/-- Twelve-digit rational lower bound `141421356237 / 10¹¹ < √2`. -/
theorem sh_sqrt_two_gt : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Twelve-digit rational upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem sh_sqrt_two_lt : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Sign certificate for `A + B √2` with `B ≥ 0`, checked against the lower bound of `√2`. -/
theorem sh_qsqrt2_nonneg_of_nonneg {A B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ A + B * ((141421356237 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonneg_left sh_sqrt_two_gt.le hB
  linarith

/-- Sign certificate for `A + B √2` with `B ≤ 0`, checked against the upper bound of `√2`. -/
theorem sh_qsqrt2_nonneg_of_nonpos {A B : ℝ} (hB : B ≤ 0)
    (h : 0 ≤ A + B * ((141421356238 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonpos_left sh_sqrt_two_lt.le hB
  linarith

end SharpSqrtTwo

/-! ## B. `Δ_σ`-independent transverse radial derivatives

The transverse slices `G₂, G₄, G₆` of the radial basis function do not depend on the external
dimension. The private helpers of `Bootstrap3DHighOrder` are restated here verbatim. -/

section SharpRadial

private def shG2R_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def shG2R_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def shG2R_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def shG2R_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def shG2R_4 (C2 p : ℝ) : ℝ :=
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

private def shG2R_5 (C2 p : ℝ) : ℝ :=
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

private lemma shCas3d_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = shG2R_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = shG2R_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = shG2R_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = shG2R_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = shG2R_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = shG2R_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = shG2R_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff shG2R_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = shG2R_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff shG2R_0 shG2R_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = shG2R_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff shG2R_0 shG2R_1 shG2R_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = shG2R_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff shG2R_0 shG2R_1 shG2R_2 shG2R_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = shG2R_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff shG2R_1 shG2R_2 shG2R_3 shG2R_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = shG2R_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff shG2R_2 shG2R_3 shG2R_4 shG2R_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def shG4R_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def shG4R_1 (C2 p : ℝ) : ℝ :=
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

private def shG4R_2 (C2 p : ℝ) : ℝ :=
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

private def shG4R_3 (C2 p : ℝ) : ℝ :=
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

private lemma shCas3d_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = shG4R_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = shG4R_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = shG4R_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = shG4R_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := shCas3d_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = shG4R_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff shG2R_0 shG2R_1 shG2R_2 shG4R_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = shG4R_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff shG2R_0 shG2R_1 shG2R_2 shG2R_3 shG4R_0 shG4R_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = shG4R_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff shG2R_1 shG2R_2 shG2R_3 shG2R_4 shG4R_0 shG4R_1 shG4R_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = shG4R_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff shG2R_2 shG2R_3 shG2R_4 shG2R_5 shG4R_0 shG4R_1 shG4R_2 shG4R_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def shG6R_0 (C2 p : ℝ) : ℝ :=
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

private def shG6R_1 (C2 p : ℝ) : ℝ :=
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

private lemma shCas3d_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = shG6R_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = shG6R_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := shCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := shCas3d_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = shG6R_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold shG2R_1 shG2R_2 shG4R_0 shG4R_1 shG4R_2 shG6R_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = shG6R_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold shG2R_2 shG2R_3 shG4R_0 shG4R_1 shG4R_2 shG4R_3 shG6R_0 shG6R_1; ring
  exact ⟨h0, h1⟩

end SharpRadial

/-! ## C. Exact `ℚ(√2)[Δ_σ, C_2, p]` form of the `Λ = 7` radial basis vector -/

section SharpBasis

/-- `A`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_0 (a _C2 _p : ℝ) : ℝ :=
  (-4 : ℝ) * a

/-- `B`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_0 (_a _C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

/-- `A`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_1 (a _C2 p : ℝ) : ℝ :=
  (-4 : ℝ) * p ^ 2 - (16 : ℝ) / 3 * a - (16 : ℝ) * a * p ^ 2 + (16 : ℝ) * a ^ 2
    - (32 : ℝ) / 3 * a ^ 3

/-- `B`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_1 (a _C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 3 * p + (8 : ℝ) / 3 * p ^ 3 - (4 : ℝ) * a * p + (16 : ℝ) * a ^ 2 * p

/-- `A`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_2 (a _C2 p : ℝ) : ℝ :=
  (-41 : ℝ) / 3 * p ^ 2 - (16 : ℝ) / 3 * p ^ 4 - (64 : ℝ) / 5 * a - (140 : ℝ) / 3 * a * p ^ 2
    - (32 : ℝ) / 3 * a * p ^ 4 + (160 : ℝ) / 3 * a ^ 2 + (32 : ℝ) * a ^ 2 * p ^ 2
    - (224 : ℝ) / 3 * a ^ 3 - (128 : ℝ) / 3 * a ^ 3 * p ^ 2 + (128 : ℝ) / 3 * a ^ 4
    - (128 : ℝ) / 15 * a ^ 5

/-- `B`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_2 (a _C2 p : ℝ) : ℝ :=
  (107 : ℝ) / 20 * p + (34 : ℝ) / 3 * p ^ 3 + (16 : ℝ) / 15 * p ^ 5 - (11 : ℝ) * a * p
    + (16 : ℝ) / 3 * a * p ^ 3 + (184 : ℝ) / 3 * a ^ 2 * p + (64 : ℝ) / 3 * a ^ 2 * p ^ 3
    - (160 : ℝ) / 3 * a ^ 3 * p + (64 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_3 (a _C2 p : ℝ) : ℝ :=
  (-1391 : ℝ) / 30 * p ^ 2 - (32 : ℝ) * p ^ 4 - (32 : ℝ) / 15 * p ^ 6 - (256 : ℝ) / 7 * a
    - (6526 : ℝ) / 45 * a * p ^ 2 - (176 : ℝ) / 3 * a * p ^ 4 - (128 : ℝ) / 45 * a * p ^ 6
    + (896 : ℝ) / 5 * a ^ 2 + (152 : ℝ) * a ^ 2 * p ^ 2 - (14848 : ℝ) / 45 * a ^ 3
    - (2528 : ℝ) / 9 * a ^ 3 * p ^ 2 - (256 : ℝ) / 9 * a ^ 3 * p ^ 4 + (896 : ℝ) / 3 * a ^ 4
    + (128 : ℝ) * a ^ 4 * p ^ 2 - (1280 : ℝ) / 9 * a ^ 5 - (512 : ℝ) / 15 * a ^ 5 * p ^ 2
    + (512 : ℝ) / 15 * a ^ 6 - (1024 : ℝ) / 315 * a ^ 7

/-- `B`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_3 (a _C2 p : ℝ) : ℝ :=
  (835 : ℝ) / 56 * p + (1963 : ℝ) / 45 * p ^ 3 + (80 : ℝ) / 9 * p ^ 5 + (64 : ℝ) / 315 * p ^ 7
    - (983 : ℝ) / 30 * a * p + (88 : ℝ) / 3 * a * p ^ 3 + (32 : ℝ) / 5 * a * p ^ 5
    + (9754 : ℝ) / 45 * a ^ 2 * p + (944 : ℝ) / 9 * a ^ 2 * p ^ 3 + (128 : ℝ) / 15 * a ^ 2 * p ^ 5
    - (296 : ℝ) * a ^ 3 * p - (128 : ℝ) / 3 * a ^ 3 * p ^ 3 + (224 : ℝ) * a ^ 4 * p
    + (256 : ℝ) / 9 * a ^ 4 * p ^ 3 - (384 : ℝ) / 5 * a ^ 5 * p + (512 : ℝ) / 45 * a ^ 6 * p

/-- `A`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_4 (a C2 p : ℝ) : ℝ :=
  (18 : ℝ) * p ^ 2 - (4 : ℝ) * C2 - (16 : ℝ) * a + (8 : ℝ) * a * p ^ 2 - (8 : ℝ) * a * C2
    + (16 : ℝ) * a ^ 2

/-- `B`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_4 (a C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * p - (4 : ℝ) * p ^ 3 + (4 : ℝ) * C2 * p - (22 : ℝ) * a * p

/-- `A`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_5 (a C2 p : ℝ) : ℝ :=
  (427 : ℝ) / 3 * p ^ 2 + (128 : ℝ) / 3 * p ^ 4 - (32 : ℝ) * C2 - (24 : ℝ) * C2 * p ^ 2
    - (128 : ℝ) * a - (28 : ℝ) / 3 * a * p ^ 2 + (32 : ℝ) * a * p ^ 4 - (176 : ℝ) / 3 * a * C2
    - (32 : ℝ) * a * C2 * p ^ 2 + (832 : ℝ) / 3 * a ^ 2 + (176 : ℝ) * a ^ 2 * p ^ 2
    - (192 : ℝ) * a ^ 3 + (64 : ℝ) / 3 * a ^ 3 * p ^ 2 - (64 : ℝ) / 3 * a ^ 3 * C2
    + (128 : ℝ) / 3 * a ^ 4

/-- `B`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_5 (a C2 p : ℝ) : ℝ :=
  (-29 : ℝ) / 4 * p - (170 : ℝ) / 3 * p ^ 3 - (16 : ℝ) / 3 * p ^ 5 + (122 : ℝ) / 3 * C2 * p
    + (16 : ℝ) / 3 * C2 * p ^ 3 - (199 : ℝ) * a * p - (272 : ℝ) / 3 * a * p ^ 3
    + (24 : ℝ) * a * C2 * p + (196 : ℝ) * a ^ 2 * p - (32 : ℝ) * a ^ 2 * p ^ 3
    + (32 : ℝ) * a ^ 2 * C2 * p - (304 : ℝ) / 3 * a ^ 3 * p

/-- `A`-part of component `6` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_6 (a C2 p : ℝ) : ℝ :=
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
def shBasisB_6 (a C2 p : ℝ) : ℝ :=
  (-879 : ℝ) / 16 * p - (13681 : ℝ) / 30 * p ^ 3 - (304 : ℝ) / 3 * p ^ 5 - (32 : ℝ) / 15 * p ^ 7
    + (8431 : ℝ) / 30 * C2 * p + (244 : ℝ) / 3 * C2 * p ^ 3 + (32 : ℝ) / 15 * C2 * p ^ 5
    - (25009 : ℝ) / 20 * a * p - (2636 : ℝ) / 3 * a * p ^ 3 - (1424 : ℝ) / 15 * a * p ^ 5
    + (234 : ℝ) * a * C2 * p + (160 : ℝ) / 3 * a * C2 * p ^ 3 + (2002 : ℝ) * a ^ 2 * p
    - (112 : ℝ) / 3 * a ^ 2 * p ^ 3 - (128 : ℝ) / 3 * a ^ 2 * p ^ 5 + (848 : ℝ) / 3 * a ^ 2 * C2 * p
    + (128 : ℝ) / 3 * a ^ 2 * C2 * p ^ 3 - (5672 : ℝ) / 3 * a ^ 3 * p
    - (640 : ℝ) / 3 * a ^ 3 * p ^ 3 - (64 : ℝ) / 3 * a ^ 3 * C2 * p + (2096 : ℝ) / 3 * a ^ 4 * p
    - (128 : ℝ) / 3 * a ^ 4 * p ^ 3 + (128 : ℝ) / 3 * a ^ 4 * C2 * p - (576 : ℝ) / 5 * a ^ 5 * p

/-- `A`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_7 (a C2 p : ℝ) : ℝ :=
  (643 : ℝ) / 8 * p ^ 2 - (14 : ℝ) * p ^ 4 - (19 : ℝ) * C2 + (18 : ℝ) * C2 * p ^ 2
    - (4 : ℝ) * C2 ^ 2 - (64 : ℝ) * a - (55 : ℝ) / 2 * a * p ^ 2 - (4 : ℝ) * a * p ^ 4
    - (34 : ℝ) * a * C2 + (8 : ℝ) * a * C2 * p ^ 2 - (4 : ℝ) * a * C2 ^ 2 + (96 : ℝ) * a ^ 2
    - (32 : ℝ) * a ^ 2 * p ^ 2 + (32 : ℝ) * a ^ 2 * C2 - (32 : ℝ) * a ^ 3

/-- `B`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisB_7 (a C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * p - (31 : ℝ) / 4 * p ^ 3 + (2 : ℝ) * p ^ 5 + (21 : ℝ) / 2 * C2 * p
    - (4 : ℝ) * C2 * p ^ 3 + (2 : ℝ) * C2 ^ 2 * p - (821 : ℝ) / 8 * a * p + (26 : ℝ) * a * p ^ 3
    - (26 : ℝ) * a * C2 * p + (72 : ℝ) * a ^ 2 * p

/-- `A`-part of component `8` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_8 (a C2 p : ℝ) : ℝ :=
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
def shBasisB_8 (a C2 p : ℝ) : ℝ :=
  (-12819 : ℝ) / 64 * p - (12127 : ℝ) / 24 * p ^ 3 + (42 : ℝ) * p ^ 5 + (8 : ℝ) / 3 * p ^ 7
    + (1345 : ℝ) / 4 * C2 * p - (254 : ℝ) / 3 * C2 * p ^ 3 - (16 : ℝ) / 3 * C2 * p ^ 5
    + (139 : ℝ) / 3 * C2 ^ 2 * p + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3 - (107603 : ℝ) / 48 * a * p
    - (1201 : ℝ) / 3 * a * p ^ 3 + (268 : ℝ) / 3 * a * p ^ 5 - (147 : ℝ) * a * C2 * p
    - (352 : ℝ) / 3 * a * C2 * p ^ 3 + (28 : ℝ) * a * C2 ^ 2 * p + (30097 : ℝ) / 12 * a ^ 2 * p
    - (50 : ℝ) / 3 * a ^ 2 * p ^ 3 + (16 : ℝ) * a ^ 2 * p ^ 5 + (284 : ℝ) * a ^ 2 * C2 * p
    - (32 : ℝ) * a ^ 2 * C2 * p ^ 3 + (16 : ℝ) * a ^ 2 * C2 ^ 2 * p - (1415 : ℝ) * a ^ 3 * p
    + (464 : ℝ) / 3 * a ^ 3 * p ^ 3 - (464 : ℝ) / 3 * a ^ 3 * C2 * p + (832 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `9` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def shBasisA_9 (a C2 p : ℝ) : ℝ :=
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
def shBasisB_9 (a C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * p + (107 : ℝ) / 16 * p ^ 3 + (118 : ℝ) / 9 * p ^ 5 - (4 : ℝ) / 9 * p ^ 7
    + (2549 : ℝ) / 144 * C2 * p - (445 : ℝ) / 18 * C2 * p ^ 3 + (4 : ℝ) / 3 * C2 * p ^ 5
    + (209 : ℝ) / 18 * C2 ^ 2 * p - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3 + (4 : ℝ) / 9 * C2 ^ 3 * p
    - (14603 : ℝ) / 32 * a * p + (911 : ℝ) / 6 * a * p ^ 3 - (10 : ℝ) * a * p ^ 5
    - (639 : ℝ) / 4 * a * C2 * p + (20 : ℝ) * a * C2 * p ^ 3 - (10 : ℝ) * a * C2 ^ 2 * p
    + (1053 : ℝ) / 2 * a ^ 2 * p - (72 : ℝ) * a ^ 2 * p ^ 3 + (72 : ℝ) * a ^ 2 * C2 * p
    - (400 : ℝ) / 3 * a ^ 3 * p

theorem shRadialBasisVec3D7_eq_0 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 0 =
      shBasisA_0 a C2 p + shBasisB_0 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    shBasisA_0,
    shBasisB_0]
  ring

theorem shRadialBasisVec3D7_eq_1 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 1 =
      shBasisA_1 a C2 p + shBasisB_1 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    shBasisA_1,
    shBasisB_1]
  ring

theorem shRadialBasisVec3D7_eq_2 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 2 =
      shBasisA_2 a C2 p + shBasisB_2 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    shBasisA_2,
    shBasisB_2]
  ring

theorem shRadialBasisVec3D7_eq_3 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 3 =
      shBasisA_3 a C2 p + shBasisB_3 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    shBasisA_3,
    shBasisB_3]
  ring

theorem shRadialBasisVec3D7_eq_4 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 4 =
      shBasisA_4 a C2 p + shBasisB_4 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := shCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff shBasisA_4 shBasisB_4 shG2R_0 shG2R_1
  ring

theorem shRadialBasisVec3D7_eq_5 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 5 =
      shBasisA_5 a C2 p + shBasisB_5 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := shCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff shBasisA_5 shBasisB_5 shG2R_0 shG2R_1 shG2R_2 shG2R_3
  ring

theorem shRadialBasisVec3D7_eq_6 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 6 =
      shBasisA_6 a C2 p + shBasisB_6 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := shCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff shBasisA_6 shBasisB_6 shG2R_0 shG2R_1 shG2R_2 shG2R_3 shG2R_4 shG2R_5
  ring

theorem shRadialBasisVec3D7_eq_7 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 7 =
      shBasisA_7 a C2 p + shBasisB_7 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := shCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := shCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff shBasisA_7 shBasisB_7 shG2R_0 shG2R_1 shG4R_0 shG4R_1
  ring

theorem shRadialBasisVec3D7_eq_8 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 8 =
      shBasisA_8 a C2 p + shBasisB_8 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := shCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := shCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff shBasisA_8 shBasisB_8 shG2R_0 shG2R_1 shG2R_2 shG2R_3
    shG4R_0 shG4R_1 shG4R_2 shG4R_3
  ring

theorem shRadialBasisVec3D7_eq_9 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 9 =
      shBasisA_9 a C2 p + shBasisB_9 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := shCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := shCas3d_G4_radial C2 p
  obtain ⟨g60, g61⟩ := shCas3d_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff shBasisA_9 shBasisB_9 shG2R_0 shG2R_1 shG4R_0 shG4R_1 shG6R_0 shG6R_1
  ring

end SharpBasis


/-! ## D. The re-optimised functional as an exact element of `ℚ(√2)[C_2, p]` -/

section SharpPhi


/-- Re-optimised `Λ = 7` dual functional (`α₀ = 1`, six-decimal rational entries). -/
def ising3dDualAlpha7Sharp : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (37739 : ℝ) / 62500
  | ⟨2, _⟩ => (-5051 : ℝ) / 62500
  | ⟨3, _⟩ => (8959 : ℝ) / 1000000
  | ⟨4, _⟩ => (-101991 : ℝ) / 200000
  | ⟨5, _⟩ => (5933 : ℝ) / 200000
  | ⟨6, _⟩ => (-1797 : ℝ) / 1000000
  | ⟨7, _⟩ => (-1287 : ℝ) / 31250
  | ⟨8, _⟩ => (1177 : ℝ) / 1000000
  | ⟨9, _⟩ => (-283 : ℝ) / 200000

/-- Exact `C_2^0` coefficient of `shPhiA` at `Δ_σ = 51815 / 100000`. -/
def shPhiA_c0 (p : ℝ) : ℝ :=
  (1117222964284525315760033521869 : ℝ) / 6250000000000000000000000000000000
    - (1561645719081065261829995647 : ℝ) / 112500000000000000000000000 * p ^ 2
    + (1154988299886697781 : ℝ) / 750000000000000000 * p ^ 4 - (17808037007 : ℝ) / 112500000000
    * p ^ 6

/-- Exact `C_2^0` coefficient of `shPhiB` at `Δ_σ = 51815 / 100000`. -/
def shPhiB_c0 (p : ℝ) : ℝ :=
  (127662052849377568251321792462239 : ℝ) / 13125000000000000000000000000000 * p
    + (331257626428542858049 : ℝ) / 11250000000000000000000 * p ^ 3 + (71966501387683 : ℝ)
    / 375000000000000 * p ^ 5 + (148387 : ℝ) / 15750000 * p ^ 7

/-- Exact `C_2^1` coefficient of `shPhiA` at `Δ_σ = 51815 / 100000`. -/
def shPhiA_c1 (p : ℝ) : ℝ :=
  (1933453875874784161157929813 : ℝ) / 562500000000000000000000000 - (279460594634041207 : ℝ)
    / 225000000000000000 * p ^ 2 + (76881943 : ℝ) / 500000000 * p ^ 4

/-- Exact `C_2^1` coefficient of `shPhiB` at `Δ_σ = 51815 / 100000`. -/
def shPhiB_c1 (p : ℝ) : ℝ :=
  (-5754248450737780367651 : ℝ) / 11250000000000000000000 * p - (6126142388233 : ℝ)
    / 112500000000000 * p ^ 3 - (14997 : ℝ) / 1250000 * p ^ 5

/-- Exact `C_2^2` coefficient of `shPhiA` at `Δ_σ = 51815 / 100000`. -/
def shPhiA_c2 (p : ℝ) : ℝ :=
  (392553315892198943 : ℝ) / 2250000000000000000 - (328072151 : ℝ) / 7500000000 * p ^ 2

/-- Exact `C_2^2` coefficient of `shPhiB` at `Δ_σ = 51815 / 100000`. -/
def shPhiB_c2 (p : ℝ) : ℝ :=
  (-3329867363483 : ℝ) / 225000000000000 * p + (3769 : ℝ) / 750000 * p ^ 3

/-- Exact `C_2^3` coefficient of `shPhiA` at `Δ_σ = 51815 / 100000`. -/
def shPhiA_c3 (_p : ℝ) : ℝ :=
  (11422729 : ℝ) / 4500000000

/-- Exact `C_2^3` coefficient of `shPhiB` at `Δ_σ = 51815 / 100000`. -/
def shPhiB_c3 (p : ℝ) : ℝ :=
  (-283 : ℝ) / 450000 * p

/-- Rational part `A(C_2, p)` of `ising3dDualAlpha7Sharp · radialBasisVec3D7 = A + B √2`. -/
def shPhiA (C2 p : ℝ) : ℝ :=
  shPhiA_c0 p + shPhiA_c1 p * C2 + shPhiA_c2 p * C2 ^ 2 + shPhiA_c3 p * C2 ^ 3

/-- `√2` part `B(C_2, p)` of `ising3dDualAlpha7Sharp · radialBasisVec3D7 = A + B √2`. -/
def shPhiB (C2 p : ℝ) : ℝ :=
  shPhiB_c0 p + shPhiB_c1 p * C2 + shPhiB_c2 p * C2 ^ 2 + shPhiB_c3 p * C2 ^ 3

private lemma shSum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7Sharp · radialBasisVec3D7` at
`Δ_σ = 51815 / 100000`. -/
theorem shRadialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Sharp j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      shPhiA C2 p + shPhiB C2 p * Real.sqrt 2 := by
  rw [shSum_fin10]
  rw [shRadialBasisVec3D7_eq_0, shRadialBasisVec3D7_eq_1, shRadialBasisVec3D7_eq_2,
    shRadialBasisVec3D7_eq_3, shRadialBasisVec3D7_eq_4, shRadialBasisVec3D7_eq_5,
    shRadialBasisVec3D7_eq_6, shRadialBasisVec3D7_eq_7, shRadialBasisVec3D7_eq_8,
    shRadialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7Sharp, ising3dDeltaSigma, shPhiA, shPhiB,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3,
    shBasisA_0, shBasisA_1, shBasisA_2, shBasisA_3, shBasisA_4,
    shBasisA_5, shBasisA_6, shBasisA_7, shBasisA_8, shBasisA_9,
    shBasisB_0, shBasisB_1, shBasisB_2, shBasisB_3, shBasisB_4,
    shBasisB_5, shBasisB_6, shBasisB_7, shBasisB_8, shBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def shPair_c0 (D b2_lo : ℝ) : ℝ :=
  (shPhiA_c0 D + b2_lo * (17 * shPhiA_c0 (D + 2) - 24 * shPhiB_c0 (D + 2))) +
  (shPhiB_c0 D + b2_lo * (17 * shPhiB_c0 (D + 2) - 12 * shPhiA_c0 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def shPair_c1 (D b2_lo : ℝ) : ℝ :=
  (shPhiA_c1 D + b2_lo * (17 * shPhiA_c1 (D + 2) - 24 * shPhiB_c1 (D + 2))) +
  (shPhiB_c1 D + b2_lo * (17 * shPhiB_c1 (D + 2) - 12 * shPhiA_c1 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def shPair_c2 (D b2_lo : ℝ) : ℝ :=
  (shPhiA_c2 D + b2_lo * (17 * shPhiA_c2 (D + 2) - 24 * shPhiB_c2 (D + 2))) +
  (shPhiB_c2 D + b2_lo * (17 * shPhiB_c2 (D + 2) - 12 * shPhiA_c2 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def shPair_c3 (D b2_lo : ℝ) : ℝ :=
  (shPhiA_c3 D + b2_lo * (17 * shPhiA_c3 (D + 2) - 24 * shPhiB_c3 (D + 2))) +
  (shPhiB_c3 D + b2_lo * (17 * shPhiB_c3 (D + 2) - 12 * shPhiA_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem shRadialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Sharp j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          ising3dDualAlpha7Sharp j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    shPair_c0 D b2_lo + shPair_c1 D b2_lo * C2 +
      shPair_c2 D b2_lo * C2 ^ 2 + shPair_c3 D b2_lo * C2 ^ 3 := by
  rw [shRadialBasisVec3D7_dot_eq, shRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold shPhiA shPhiB shPair_c0 shPair_c1 shPair_c2 shPair_c3
  linear_combination
    -12 * b2_lo * (shPhiB_c0 (D + 2) + shPhiB_c1 (D + 2) * C2 +
      shPhiB_c2 (D + 2) * C2 ^ 2 + shPhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def shTail_c0 (p : ℝ) : ℝ := shPhiA_c0 p + shPhiB_c0 p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def shTail_c1 (p : ℝ) : ℝ := shPhiA_c1 p + shPhiB_c1 p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def shTail_c2 (p : ℝ) : ℝ := shPhiA_c2 p + shPhiB_c2 p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def shTail_c3 (p : ℝ) : ℝ := shPhiA_c3 p + shPhiB_c3 p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem shRadialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7Sharp j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      shTail_c0 p + shTail_c1 p * C2 + shTail_c2 p * C2 ^ 2 + shTail_c3 p * C2 ^ 3 := by
  rw [shRadialBasisVec3D7_dot_eq]
  unfold shPhiA shPhiB shTail_c0 shTail_c1 shTail_c2 shTail_c3
  ring

end SharpPhi


/-! ## E. The identity block -/

section SharpIdentity

/-- **Identity positivity:** the identity pairing is an explicit positive rational
at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha7Sharp_identity_eq :
    (∑ j : Fin 10, ising3dDualAlpha7Sharp j * identity3dCrossingVec7 ising3dDeltaSigma j) =
      (1117222964284525315760033521869 : ℝ) / 6250000000000000000000000000000000 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, shRadialBasisVec3D7_dot_eq]
  unfold shPhiA shPhiB shPhiA_c0 shPhiA_c1 shPhiA_c2 shPhiA_c3
    shPhiB_c0 shPhiB_c1 shPhiB_c2 shPhiB_c3
  norm_num

theorem ising3dDualAlpha7Sharp_identity_pos :
    0 < ∑ j : Fin 10, ising3dDualAlpha7Sharp j * identity3dCrossingVec7 ising3dDeltaSigma j := by
  rw [ising3dDualAlpha7Sharp_identity_eq]
  norm_num

end SharpIdentity

/-! ## F. The `13` test polynomials and their certificates -/

section SharpCases

/-- Gap between `√2` and its twelve-digit lower bound. -/
def shGapLo : ℝ := Real.sqrt 2 - (141421356237 : ℝ) / 100000000000

/-- Gap between the twelve-digit upper bound of `√2` and `√2`. -/
def shGapHi : ℝ := (141421356238 : ℝ) / 100000000000 - Real.sqrt 2

theorem shGapLo_nonneg : 0 ≤ shGapLo := by
  unfold shGapLo; linarith [sh_sqrt_two_gt]

theorem shGapHi_nonneg : 0 ≤ shGapHi := by
  unfold shGapHi; linarith [sh_sqrt_two_lt]

private def shScPairVal (s : ℝ) : ℝ :=
  let D := (301 : ℝ) / 200 + s
  let C2 := D * (D - 3)
  shPair_c0 D ((5253 : ℝ) / 5000) + shPair_c1 D ((5253 : ℝ) / 5000) * C2 +
    shPair_c2 D ((5253 : ℝ) / 5000) * C2 ^ 2 + shPair_c3 D ((5253 : ℝ) / 5000) * C2 ^ 3

private def shScPairExact (s : ℝ) : ℝ :=
  ((-2887583918393820289846619036957412546869479 : ℝ) / 281250000000000000000000000000000000000
    + (1020915145922974965281726959889844461073997 : ℝ) / 140625000000000000000000000000000000000
    * Real.sqrt 2)
    + ((-177450862939335585199649562915146915689 : ℝ) / 12304687500000000000000000000000000
    + (669330929531480031591574915098685869739 : ℝ) / 65625000000000000000000000000000000
    * Real.sqrt 2) * s
    + ((-13465461765655056407741037786117511 : ℝ) / 1406250000000000000000000000000
    + (4763832440772149910183393815219423 : ℝ) / 703125000000000000000000000000 * Real.sqrt
    2) * s ^ 2 + ((-4009118076814768787650077397 : ℝ) / 1171875000000000000000000
    + (68094655123677273838096772099 : ℝ) / 28125000000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-891207051188934346030673 : ℝ) / 1406250000000000000000 + (314963982279315689346839 : ℝ)
    / 703125000000000000000 * Real.sqrt 2) * s ^ 4 + ((-216521555948714833 : ℝ) / 3662109375000000
    + (29325319952742681013 : ℝ) / 703125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-93700472405117 : ℝ) / 35156250000000 + (33120190880081 : ℝ) / 17578125000000 * Real.sqrt
    2) * s ^ 6 + ((-15687209 : ℝ) / 341796875 + (844842659 : ℝ) / 24609375000 * Real.sqrt 2) * s ^ 7

private theorem shScPair_eq (s : ℝ) : shScPairVal s = shScPairExact s := by
  simp only [shScPairVal, shScPairExact, shPair_c0, shPair_c1, shPair_c2, shPair_c3, shPhiA_c0,
    shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shScPairLow (s : ℝ) : ℝ :=
  (8619630866235608863613278076464593059354469289 : ℝ)
    / 14062500000000000000000000000000000000000000000000
    + (51682774204406841253089803897788082351891636429 : ℝ)
    / 19687500000000000000000000000000000000000000000 * s
    + (434556377062595409361401437933022404591251 : ℝ) / 70312500000000000000000000000000000000000
    * s ^ 2 + (906121747308438502033124032497914607 : ℝ) / 312500000000000000000000000000000000
    * s ^ 3 - (17719019699457961831105931115157 : ℝ) / 70312500000000000000000000000000 * s ^ 4
    - (1109706046055344096230107991 : ℝ) / 7812500000000000000000000000 * s ^ 5
    - (1121307166476351584803 : ℝ) / 1757812500000000000000000 * s ^ 6 + (2176963280884438061 : ℝ)
    / 820312500000000000000 * s ^ 7

private theorem shScPair_low_le {s : ℝ} (hs : 0 ≤ s) : shScPairLow s ≤ shScPairExact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shScPairExact s - shScPairLow s =
      (1020915145922974965281726959889844461073997 : ℝ) / 140625000000000000000000000000000000000
      * shGapLo + (669330929531480031591574915098685869739 : ℝ)
      / 65625000000000000000000000000000000 * shGapLo * s + (4763832440772149910183393815219423 : ℝ)
      / 703125000000000000000000000000 * shGapLo * s ^ 2 + (68094655123677273838096772099 : ℝ)
      / 28125000000000000000000000 * shGapLo * s ^ 3 + (314963982279315689346839 : ℝ)
      / 703125000000000000000 * shGapLo * s ^ 4 + (29325319952742681013 : ℝ) / 703125000000000000
      * shGapLo * s ^ 5 + (33120190880081 : ℝ) / 17578125000000 * shGapLo * s ^ 6 + (844842659 : ℝ)
      / 24609375000 * shGapLo * s ^ 7 := by
    unfold shScPairExact shScPairLow shGapLo
    ring
  have hrem : 0 ≤
      (1020915145922974965281726959889844461073997 : ℝ) / 140625000000000000000000000000000000000
      * shGapLo + (669330929531480031591574915098685869739 : ℝ)
      / 65625000000000000000000000000000000 * shGapLo * s + (4763832440772149910183393815219423 : ℝ)
      / 703125000000000000000000000000 * shGapLo * s ^ 2 + (68094655123677273838096772099 : ℝ)
      / 28125000000000000000000000 * shGapLo * s ^ 3 + (314963982279315689346839 : ℝ)
      / 703125000000000000000 * shGapLo * s ^ 4 + (29325319952742681013 : ℝ) / 703125000000000000
      * shGapLo * s ^ 5 + (33120190880081 : ℝ) / 17578125000000 * shGapLo * s ^ 6 + (844842659 : ℝ)
      / 24609375000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shScPair_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shScPairLow s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shScPairLow s =
      (8619630866235608863613278076464593059354469289 : ℝ)
      / 14062500000000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (1034077846000582369896113128581508412097741097575161 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (15937262836468294754569119829311512040250743878465483 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (1832103838391846358879183732580480584937936550526129 : ℝ)
      / 2187500000000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (36947002199202616641208837035640110100595284083315161 : ℝ)
      / 19687500000000000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (189081853094027809685306054911063228091907440035685483 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (8888654854408956625701512866479672607776335193386129 : ℝ)
      / 10937500000000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (196662034272981730466577937984274419669099533489921 : ℝ)
      / 1562500000000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shScPairLow
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shScPairLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScPair_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ shScPairLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shScPairLow s =
      (196662034272981730466577937984274419669099533489921 : ℝ)
      / 1562500000000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 7
      + (10384224504343252960023125055979220519795419088626129 : ℝ)
      / 10937500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (269842614190479811738673113144038815340937970378645483 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (75065636627765232239726848415201857035958549254795161 : ℝ)
      / 19687500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (20427485821502581184276207155834621113506816394458387 : ℝ)
      / 6562500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (298028154604849229540010227481812279488267069735865483 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (332642661783489860853930804978722561878088271440535161 : ℝ)
      / 98437500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (22678999591460406854322817213093633287794738648349289 : ℝ)
      / 14062500000000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold shScPairLow
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shScPairLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScPair_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ shScPairLow s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : shScPairLow s =
      (22678999591460406854322817213093633287794738648349289 : ℝ)
      / 14062500000000000000000000000000000000000000000000
      + (38931415909903503750394361923143273461192696116429 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (73035050171812047857226764639921473282391251 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 2
      + (260482657568029642326791097112893423821 : ℝ) / 937500000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 3 + (2883544207966423124365619992124843 : ℝ)
      / 70312500000000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (79548635261251524239435756027 : ℝ)
      / 23437500000000000000000000000 * (s - (8 : ℝ)) ^ 5 + (260114286539656215735197 : ℝ)
      / 1757812500000000000000000 * (s - (8 : ℝ)) ^ 6 + (2176963280884438061 : ℝ)
      / 820312500000000000000 * (s - (8 : ℝ)) ^ 7 := by
    unfold shScPairLow
    ring
  rw [key]
  positivity

private theorem shScPair_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScPairLow s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact shScPair_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact shScPair_iv1 h0.le h1
  exact shScPair_tail h1.le

private theorem shScPair_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScPairVal s := by
  rw [shScPair_eq]
  exact le_trans (shScPair_low_nonneg hs) (shScPair_low_le hs)

private def shScTailB0 (q : ℝ) : ℝ :=
  let p := (701 : ℝ) / 200 + q
  let L := (301 : ℝ) / 200 * ((301 : ℝ) / 200 - 3)
  bernB0 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L

private def shScTail0Exact (s : ℝ) : ℝ :=
  ((-14573564179445510944271140506066858179 : ℝ) / 56250000000000000000000000000000000
    + (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * Real.sqrt 2)
    + ((-470028888346061875249950464283 : ℝ) / 1250000000000000000000000000
    + (12001965663440696596064557828286717 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-10561738780908992212364503549 : ℝ) / 37500000000000000000000000
    + (50195574674031890756705783 : ℝ) / 250000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-13452662549139023996557 : ℝ) / 112500000000000000000 + (864407766809043901398049 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-6993901119285819073 : ℝ) / 250000000000000000 + (811573702941702349 : ℝ)
    / 45000000000000000 * Real.sqrt 2) * s ^ 4 + ((-12483433941907 : ℝ) / 3750000000000
    + (331186122082561 : ℝ) / 125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-17808037007 : ℝ) / 112500000000 + (104019287 : ℝ) / 450000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (148387 : ℝ) / 15750000 * Real.sqrt 2) * s ^ 7

private theorem shScTail0_eq (s : ℝ) : shScTailB0 s = shScTail0Exact s := by
  simp only [shScTailB0, shScTail0Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB0,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shScTail0Low (s : ℝ) : ℝ :=
  (6260194096034673340775466873009028696787882747 : ℝ)
    / 112500000000000000000000000000000000000000000
    + (10321107778266375876101674399646327630104949 : ℝ)
    / 187500000000000000000000000000000000000000 * s + (172701180673613102679261004723055713 : ℝ)
    / 75000000000000000000000000000000000 * s ^ 2 - (12280906767458817632584210034218387 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 3 - (3705455463615013524283766429 : ℝ)
    / 1500000000000000000000000000 * s ^ 4 + (15676032236295294518848871 : ℝ)
    / 37500000000000000000000000 * s ^ 5 + (7587333839545743019 : ℝ) / 45000000000000000000 * s ^ 6
    + (999290037520939 : ℝ) / 75000000000000000 * s ^ 7

private theorem shScTail0_low_le {s : ℝ} (hs : 0 ≤ s) : shScTail0Low s ≤ shScTail0Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shScTail0Exact s - shScTail0Low s =
      (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * shGapLo
      + (12001965663440696596064557828286717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (50195574674031890756705783 : ℝ) / 250000000000000000000000 * shGapLo * s ^ 2
      + (864407766809043901398049 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (811573702941702349 : ℝ) / 45000000000000000 * shGapLo * s ^ 4 + (331186122082561 : ℝ)
      / 125000000000000 * shGapLo * s ^ 5 + (104019287 : ℝ) / 450000000 * shGapLo * s ^ 6
      + (148387 : ℝ) / 15750000 * shGapLo * s ^ 7 := by
    unfold shScTail0Exact shScTail0Low shGapLo
    ring
  have hrem : 0 ≤
      (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * shGapLo
      + (12001965663440696596064557828286717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (50195574674031890756705783 : ℝ) / 250000000000000000000000 * shGapLo * s ^ 2
      + (864407766809043901398049 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (811573702941702349 : ℝ) / 45000000000000000 * shGapLo * s ^ 4 + (331186122082561 : ℝ)
      / 125000000000000 * shGapLo * s ^ 5 + (104019287 : ℝ) / 450000000 * shGapLo * s ^ 6
      + (148387 : ℝ) / 15750000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shScTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shScTail0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shScTail0Low s =
      (6260194096034673340775466873009028696787882747 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (56206688006162364436750277390638794033641118029 : ℝ)
      / 112500000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (68937419701429241693430808679660498615767056829 : ℝ)
      / 37500000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (80048608675249934334256388372653372703892995629 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (86686000533563428292185438921182474378018934429 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (85607664602602555678951442705852861718144873229 : ℝ)
      / 37500000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (74899600374782763092706105908309592804270812029 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (8321194739906620117814646054748246530913821547 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail0Low s =
      (8321194739906620117814646054748246530913821547 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (49922744581628129690700730620701792172459720229 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (40111332742005761136259377176283709085022689629 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (29274947076634521447785098781819108714085659029 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (18224441741471374642503368898708623319648628429 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (8254225184482594631167346588917885161711597829 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (1315733123238201457314225385977526500274567229 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (34478213326738781795583166569025656476790947 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (25 : ℝ) / 8) :
    0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (25 : ℝ) / 8 - s := by linarith
  have key : (1 : ℝ) / 2097152 * shScTail0Low s =
      (34478213326738781795583166569025656476790947 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((25 : ℝ) / 8 - s) ^ 7
      + (26762322385823181118984815870971558055101951 : ℝ)
      / 28125000000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((25 : ℝ) / 8 - s) ^ 6
      + (64377748788372776212608516968124302798591479 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((25 : ℝ) / 8 - s) ^ 5
      + (59432433495140361107928827354759044414950077 : ℝ)
      / 11250000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((25 : ℝ) / 8 - s) ^ 4
      + (276257714877134425552358673375872780275271329 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((25 : ℝ) / 8 - s) ^ 3
      + (67815658925162653279628246022838551355705313 : ℝ)
      / 4687500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((25 : ℝ) / 8 - s) ^ 2
      + (923865449639505448768334624713663910736326179 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((25 : ℝ) / 8 - s)
      + (101908022866591302632749664085514284820456061 : ℝ)
      / 56250000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_iv3 {s : ℝ} (hl : (25 : ℝ) / 8 ≤ s) (hh : s ≤ (13 : ℝ) / 4) :
    0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (25 : ℝ) / 8 := by linarith
  have hz : 0 ≤ (13 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 2097152 * shScTail0Low s =
      (101908022866591302632749664085514284820456061 : ℝ)
      / 56250000000000000000000000000000000000000000 * ((13 : ℝ) / 4 - s) ^ 7
      + (1929559190625051024948655969680736064236443529 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) * ((13 : ℝ) / 4 - s) ^ 6
      + (638478188343098094649417164529213179461469301 : ℝ)
      / 9375000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 2
      * ((13 : ℝ) / 4 - s) ^ 5 + (3306207078914833441517744016734010655853748379 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 3
      * ((13 : ℝ) / 4 - s) ^ 4 + (2096556197628356088317414134202746181571434777 : ℝ)
      / 11250000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 4
      * ((13 : ℝ) / 4 - s) ^ 3 + (5221542311205623200818778082926104982799178229 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 5
      * ((13 : ℝ) / 4 - s) ^ 2 + (199958163660975310837762251304536938284253497 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 6 * ((13 : ℝ) / 4 - s)
      + (1104556001183790668615596444849330373648783297 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (25 : ℝ) / 8) ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 2097152 * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_iv4 {s : ℝ} (hl : (13 : ℝ) / 4 ≤ s) (hh : s ≤ (7 : ℝ) / 2) :
    0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (13 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (7 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 16384 * shScTail0Low s =
      (1104556001183790668615596444849330373648783297 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((7 : ℝ) / 2 - s) ^ 7
      + (10398353550557184147310741258345573796432225429 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) * ((7 : ℝ) / 2 - s) ^ 6
      + (13689262473586785564356983856270049169916717779 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 2
      * ((7 : ℝ) / 2 - s) ^ 5 + (17664001458919837057091942660379451740057460129 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 3
      * ((7 : ℝ) / 2 - s) ^ 4 + (22386087984955538078626959625466584354666952479 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 4
      * ((7 : ℝ) / 2 - s) ^ 3 + (27923418270031629956669142139775675642807694829 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 5
      * ((7 : ℝ) / 2 - s) ^ 2 + (34348524171833219171704738976048278452292187179 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 6 * ((7 : ℝ) / 2 - s)
      + (5962691954791532992486515905048943683883275647 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (13 : ℝ) / 4) ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_iv5 {s : ℝ} (hl : (7 : ℝ) / 2 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (7 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * shScTail0Low s =
      (5962691954791532992486515905048943683883275647 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (56519482706955754498807356053931260456964414229 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) * ((4 : ℝ) - s) ^ 6
      + (75160976169994468292870202864606813228370898929 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (98282828018100274118969041375834968133902383629 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (126583040364641673657448560049147991706058868329 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (160846769367646783372630319601363462977340353029 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (201955851297842189388097912344303023480246837729 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 6 * ((4 : ℝ) - s)
      + (35842754395858147533398221601715875321039760347 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (7 : ℝ) / 2) ^ 7 := by
    unfold shScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * shScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shScTail0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shScTail0Low s =
      (35842754395858147533398221601715875321039760347 : ℝ)
      / 112500000000000000000000000000000000000000000
      + (163144764910549477818965462892360345890104949 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (62674780343755498641776368998148346113 : ℝ) / 75000000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (395597846311656411974485173617781613 : ℝ)
      / 1125000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3
      + (114302234722725233442795330371 : ℝ) / 1500000000000000000000000000 * (s - (4 : ℝ)) ^ 4
      + (335303435330727906898848871 : ℝ) / 37500000000000000000000000 * (s - (4 : ℝ)) ^ 5
      + (24375406469897518219 : ℝ) / 45000000000000000000 * (s - (4 : ℝ)) ^ 6
      + (999290037520939 : ℝ) / 75000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold shScTail0Low
    ring
  rw [key]
  positivity

private theorem shScTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTail0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shScTail0_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact shScTail0_iv1 h0.le h1
  rcases le_or_gt s ((25 : ℝ) / 8) with h2 | h2
  · exact shScTail0_iv2 h1.le h2
  rcases le_or_gt s ((13 : ℝ) / 4) with h3 | h3
  · exact shScTail0_iv3 h2.le h3
  rcases le_or_gt s ((7 : ℝ) / 2) with h4 | h4
  · exact shScTail0_iv4 h3.le h4
  rcases le_or_gt s ((4 : ℝ)) with h5 | h5
  · exact shScTail0_iv5 h4.le h5
  exact shScTail0_tail h5.le

private theorem shScTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTailB0 s := by
  rw [shScTail0_eq]
  exact le_trans (shScTail0_low_nonneg hs) (shScTail0_low_le hs)

private def shScTailB1 (q : ℝ) : ℝ :=
  let p := (701 : ℝ) / 200 + q
  let L := (301 : ℝ) / 200 * ((301 : ℝ) / 200 - 3)
  let U := ((301 : ℝ) / 200 + q) * ((301 : ℝ) / 200 + q - 3)
  bernB1 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shScTail1Exact (s : ℝ) : ℝ :=
  ((-14573564179445510944271140506066858179 : ℝ) / 18750000000000000000000000000000000
    + (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * Real.sqrt 2)
    + ((-7930819445057611652287060112299 : ℝ) / 7031250000000000000000000000
    + (36001464226329585630167833648435151 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-116956530484237900352086907473 : ℝ) / 140625000000000000000000000
    + (27701512488374047515539531 : ℝ) / 46875000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-12730424623432452013747 : ℝ) / 37500000000000000000 + (153352034569209224179781 : ℝ)
    / 703125000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-165637130887754567041 : ℝ) / 2250000000000000000 + (2165084189513726117 : ℝ)
    / 45000000000000000 * Real.sqrt 2) * s ^ 4 + ((-4893399895591 : ℝ) / 625000000000
    + (7194811323871817 : ℝ) / 1125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-6020945641 : ℝ) / 18750000000 + (181156499 : ℝ) / 375000000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (213499 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem shScTail1_eq (s : ℝ) : shScTailB1 s = shScTail1Exact s := by
  simp only [shScTailB1, shScTail1Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB1,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shScTail1Low (s : ℝ) : ℝ :=
  (6260194096034673340775466873009028696787882747 : ℝ)
    / 37500000000000000000000000000000000000000000
    + (92873858310443628442258239086637558166269541 : ℝ)
    / 562500000000000000000000000000000000000000 * s + (57103349342361448593351673120714541 : ℝ)
    / 14062500000000000000000000000000000 * s ^ 2 - (727431152818323667220140688785301 : ℝ)
    / 23437500000000000000000000000000 * s ^ 3 - (25085119327192053088492258271 : ℝ)
    / 4500000000000000000000000000 * s ^ 4 + (45562664694965938027157543 : ℝ)
    / 37500000000000000000000000 * s ^ 5 + (13577506497726734263 : ℝ) / 37500000000000000000 * s ^ 6
    + (1437777054059203 : ℝ) / 62500000000000000 * s ^ 7

private theorem shScTail1_low_le {s : ℝ} (hs : 0 ≤ s) : shScTail1Low s ≤ shScTail1Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shScTail1Exact s - shScTail1Low s =
      (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * shGapLo
      + (36001464226329585630167833648435151 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (27701512488374047515539531 : ℝ) / 46875000000000000000000 * shGapLo * s ^ 2
      + (153352034569209224179781 : ℝ) / 703125000000000000000 * shGapLo * s ^ 3
      + (2165084189513726117 : ℝ) / 45000000000000000 * shGapLo * s ^ 4 + (7194811323871817 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (181156499 : ℝ) / 375000000 * shGapLo * s ^ 6
      + (213499 : ℝ) / 13125000 * shGapLo * s ^ 7 := by
    unfold shScTail1Exact shScTail1Low shGapLo
    ring
  have hrem : 0 ≤
      (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * shGapLo
      + (36001464226329585630167833648435151 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (27701512488374047515539531 : ℝ) / 46875000000000000000000 * shGapLo * s ^ 2
      + (153352034569209224179781 : ℝ) / 703125000000000000000 * shGapLo * s ^ 3
      + (2165084189513726117 : ℝ) / 45000000000000000 * shGapLo * s ^ 4 + (7194811323871817 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (181156499 : ℝ) / 375000000 * shGapLo * s ^ 6
      + (213499 : ℝ) / 13125000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shScTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shScTail1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shScTail1Low s =
      (6260194096034673340775466873009028696787882747 : ℝ)
      / 37500000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (168613619340905591533188099967844625899053354087 : ℝ)
      / 112500000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (619116795174204695085261440347361812808683511461 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (239153341914571334877731264287146426064068986887 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (259363369110594811069790391330370979602576803287 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (776580184711146348089172382424689459615253859061 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (233017216460042694281146774373811835191592436087 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (3011354409296899010874418684865490696541273849 : ℝ)
      / 12500000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shScTail1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shScTail1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail1Low s =
      (3011354409296899010874418684865490696541273849 : ℝ)
      / 12500000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (168064383448535609387059178532882953227354160687 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (426146034661100767131479156663069025245824206661 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (112653273851964588138018753850872190485861977087 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (81644900646595783610853523029001610479115885287 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (155558742498663365327558722614882138305109380461 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (27527216438942394350949587547610608393623701687 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (704345602789853931751485705783686114041790947 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail1_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shScTail1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail1Low s =
      (704345602789853931751485705783686114041790947 : ℝ)
      / 37500000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (2055298878231470782612812095304208396131518087 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (2727237134397823917538069901043738320156278861 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (17476048352117675367118470201094632566639334487 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (19917735053246514569924248719231826271964414229 : ℝ)
      / 7500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (414192293077582952094452676006839687683441452661 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (265606906232375646502077886915288994842401059087 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (65587960256135257616476305614544126671379281041 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shScTail1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shScTail1Low s =
      (65587960256135257616476305614544126671379281041 : ℝ)
      / 112500000000000000000000000000000000000000000
      + (967544077802855784066281261932599459286269541 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (24737252632771185378498471552566547341 : ℝ) / 14062500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (52294034417697725605563776265894097 : ℝ)
      / 70312500000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (707182146353924404791085844929 : ℝ)
      / 4500000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (661278674738742885139157543 : ℝ)
      / 37500000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (37732161005921344663 : ℝ)
      / 37500000000000000000 * (s - (4 : ℝ)) ^ 6 + (1437777054059203 : ℝ) / 62500000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shScTail1Low
    ring
  rw [key]
  positivity

private theorem shScTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTail1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shScTail1_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact shScTail1_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact shScTail1_iv2 h1.le h2
  exact shScTail1_tail h2.le

private theorem shScTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTailB1 s := by
  rw [shScTail1_eq]
  exact le_trans (shScTail1_low_nonneg hs) (shScTail1_low_le hs)

private def shScTailB2 (q : ℝ) : ℝ :=
  let p := (701 : ℝ) / 200 + q
  let L := (301 : ℝ) / 200 * ((301 : ℝ) / 200 - 3)
  let U := ((301 : ℝ) / 200 + q) * ((301 : ℝ) / 200 + q - 3)
  bernB2 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shScTail2Exact (s : ℝ) : ℝ :=
  ((-14573564179445510944271140506066858179 : ℝ) / 18750000000000000000000000000000000
    + (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * Real.sqrt 2)
    + ((-63439211194203433277849649118579 : ℝ) / 56250000000000000000000000000
    + (35997031462337081472141993812010151 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-153458006703585677604231341693 : ℝ) / 187500000000000000000000000
    + (260812944609672781065564767 : ℝ) / 450000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-9006354663298872488467 : ℝ) / 28125000000000000000 + (462816473118071873845769 : ℝ)
    / 2250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-2985580217725202191 : ℝ) / 46875000000000000 + (118979835024294667 : ℝ) / 2812500000000000
    * Real.sqrt 2) * s ^ 4 + ((-2802958816517 : ℝ) / 468750000000 + (9800821613797 : ℝ)
    / 1953125000000 * Real.sqrt 2) * s ^ 5 + ((-329837763 : ℝ) / 1562500000 + (10176499 : ℝ)
    / 31250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (30497 : ℝ) / 3281250 * Real.sqrt 2) * s ^ 7

private theorem shScTail2_eq (s : ℝ) : shScTailB2 s = shScTail2Exact s := by
  simp only [shScTailB2, shScTail2Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB2,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shScTail2Low (s : ℝ) : ℝ :=
  (6260194096034673340775466873009028696787882747 : ℝ)
    / 37500000000000000000000000000000000000000000
    + (92857746616489873999601408576458167661594541 : ℝ)
    / 562500000000000000000000000000000000000000 * s + (18199580668306887353407120394300593 : ℝ)
    / 15000000000000000000000000000000000 * s ^ 2 - (6598703989208203274023379055788747 : ℝ)
    / 225000000000000000000000000000000 * s ^ 3 - (362397224120315831511237307 : ℝ)
    / 93750000000000000000000000 * s ^ 4 + (654437933933974313605667 : ℝ) / 585937500000000000000000
    * s ^ 5 + (779498764324474263 : ℝ) / 3125000000000000000 * s ^ 6 + (205377481007609 : ℝ)
    / 15625000000000000 * s ^ 7

private theorem shScTail2_low_le {s : ℝ} (hs : 0 ≤ s) : shScTail2Low s ≤ shScTail2Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shScTail2Exact s - shScTail2Low s =
      (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * shGapLo
      + (35997031462337081472141993812010151 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (260812944609672781065564767 : ℝ) / 450000000000000000000000 * shGapLo * s ^ 2
      + (462816473118071873845769 : ℝ) / 2250000000000000000000 * shGapLo * s ^ 3
      + (118979835024294667 : ℝ) / 2812500000000000 * shGapLo * s ^ 4 + (9800821613797 : ℝ)
      / 1953125000000 * shGapLo * s ^ 5 + (10176499 : ℝ) / 31250000 * shGapLo * s ^ 6 + (30497 : ℝ)
      / 3281250 * shGapLo * s ^ 7 := by
    unfold shScTail2Exact shScTail2Low shGapLo
    ring
  have hrem : 0 ≤
      (250367578115914679928864270980416231 : ℝ) / 375000000000000000000000000000000 * shGapLo
      + (35997031462337081472141993812010151 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (260812944609672781065564767 : ℝ) / 450000000000000000000000 * shGapLo * s ^ 2
      + (462816473118071873845769 : ℝ) / 2250000000000000000000 * shGapLo * s ^ 3
      + (118979835024294667 : ℝ) / 2812500000000000 * shGapLo * s ^ 4 + (9800821613797 : ℝ)
      / 1953125000000 * shGapLo * s ^ 5 + (10176499 : ℝ) / 31250000 * shGapLo * s ^ 6 + (30497 : ℝ)
      / 3281250 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shScTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shScTail2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shScTail2Low s =
      (6260194096034673340775466873009028696787882747 : ℝ)
      / 37500000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (168607174663324089756125367763772869697183354087 : ℝ)
      / 112500000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (205932269116603108229500002398299142691821170487 : ℝ)
      / 37500000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (238160396185198632957190004992137424016458986887 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (258620987337122088526973521041776716071096803287 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (260592157588459666127889950800826021255734619687 : ℝ)
      / 37500000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (240436959545072691646456355296014341970372436087 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (9707644466798946173601707730628127648333821547 : ℝ)
      / 37500000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shScTail2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shScTail2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail2Low s =
      (9707644466798946173601707730628127648333821547 : ℝ)
      / 37500000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (185572320931630458645225615866778849937329160687 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (163178801135756085764968645028364023742148068887 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (137393116989631839075235340804927327329466977087 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (109512291567107017813673973347769885999285885287 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (81612764391408765009553454670512825051604793487 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (56794691390748948168774101337097269786423701687 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (626751744199604309732482494441021357202263649 : ℝ)
      / 12500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail2_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shScTail2Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail2Low s =
      (626751744199604309732482494441021357202263649 : ℝ)
      / 12500000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (22176028378401194857518692962471421221061518087 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (4125146122237752795680879307087042640293475429 : ℝ)
      / 12500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (14510877168958766323528715828414590903199334487 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (34336763495820859604697577724512935468018242687 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (26412687478489742707819601525485762305112383629 : ℝ)
      / 12500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (158592815470455054521457669965468770545156059087 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (13533530311918703477642376322623262459879760347 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shScTail2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shScTail2Low s =
      (13533530311918703477642376322623262459879760347 : ℝ)
      / 37500000000000000000000000000000000000000000
      + (628056605399188592545161164048098705561594541 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (18502627217940756844413346968243302993 : ℝ) / 15000000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (118031139495144342317957288835411253 : ℝ)
      / 225000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (3368156204115627208542299031 : ℝ)
      / 31250000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (6749938634089981897105667 : ℝ)
      / 585937500000000000000000 * (s - (4 : ℝ)) ^ 5 + (1929612657967084663 : ℝ)
      / 3125000000000000000 * (s - (4 : ℝ)) ^ 6 + (205377481007609 : ℝ) / 15625000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shScTail2Low
    ring
  rw [key]
  positivity

private theorem shScTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTail2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shScTail2_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact shScTail2_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact shScTail2_iv2 h1.le h2
  exact shScTail2_tail h2.le

private theorem shScTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTailB2 s := by
  rw [shScTail2_eq]
  exact le_trans (shScTail2_low_nonneg hs) (shScTail2_low_le hs)

private def shScTailB3 (q : ℝ) : ℝ :=
  let p := (701 : ℝ) / 200 + q
  let L := (301 : ℝ) / 200 * ((301 : ℝ) / 200 - 3)
  let U := ((301 : ℝ) / 200 + q) * ((301 : ℝ) / 200 + q - 3)
  bernB3 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shScTail3Exact (s : ℝ) : ℝ :=
  ((-14573564179445510944271140506066858179 : ℝ) / 56250000000000000000000000000000000
    + (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * Real.sqrt 2)
    + ((-10571977804657662222900469556461 : ℝ) / 28125000000000000000000000000
    + (11997532899448192438038717991861717 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-75486989943720157294906974211 : ℝ) / 281250000000000000000000000
    + (213076147836348320696139197 : ℝ) / 1125000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-1410850916468948710523 : ℝ) / 14062500000000000000 + (362428789633628904375199 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-5076978490402269973 : ℝ) / 281250000000000000 + (68770855503867613 : ℝ) / 5625000000000000
    * Real.sqrt 2) * s ^ 4 + ((-346651220767 : ℝ) / 234375000000 + (178882802317913 : ℝ)
    / 140625000000000 * Real.sqrt 2) * s ^ 5 + ((-321569617 : ℝ) / 7031250000 + (10053959 : ℝ)
    / 140625000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (8959 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem shScTail3_eq (s : ℝ) : shScTailB3 s = shScTail3Exact s := by
  simp only [shScTailB3, shScTail3Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB3,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shScTail3Low (s : ℝ) : ℝ :=
  (6260194096034673340775466873009028696787882747 : ℝ)
    / 112500000000000000000000000000000000000000000
    + (30947211640845373185648192688759592385639847 : ℝ)
    / 562500000000000000000000000000000000000000 * s - (61278168716170279577368474923878311 : ℝ)
    / 112500000000000000000000000000000000 * s ^ 2 - (5178865689435782420214974313233837 : ℝ)
    / 562500000000000000000000000000000 * s ^ 3 - (428289325868826116640147719 : ℝ)
    / 562500000000000000000000000 * s ^ 4 + (499863918361602633263709 : ℝ)
    / 1562500000000000000000000 * s ^ 5 + (778705283331192283 : ℝ) / 14062500000000000000 * s ^ 6
    + (60333044310823 : ℝ) / 23437500000000000 * s ^ 7

private theorem shScTail3_low_le {s : ℝ} (hs : 0 ≤ s) : shScTail3Low s ≤ shScTail3Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shScTail3Exact s - shScTail3Low s =
      (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * shGapLo
      + (11997532899448192438038717991861717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (213076147836348320696139197 : ℝ) / 1125000000000000000000000 * shGapLo * s ^ 2
      + (362428789633628904375199 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (68770855503867613 : ℝ) / 5625000000000000 * shGapLo * s ^ 4 + (178882802317913 : ℝ)
      / 140625000000000 * shGapLo * s ^ 5 + (10053959 : ℝ) / 140625000 * shGapLo * s ^ 6
      + (8959 : ℝ) / 4921875 * shGapLo * s ^ 7 := by
    unfold shScTail3Exact shScTail3Low shGapLo
    ring
  have hrem : 0 ≤
      (250367578115914679928864270980416231 : ℝ) / 1125000000000000000000000000000000 * shGapLo
      + (11997532899448192438038717991861717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (213076147836348320696139197 : ℝ) / 1125000000000000000000000 * shGapLo * s ^ 2
      + (362428789633628904375199 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (68770855503867613 : ℝ) / 5625000000000000 * shGapLo * s ^ 4 + (178882802317913 : ℝ)
      / 140625000000000 * shGapLo * s ^ 5 + (10053959 : ℝ) / 140625000 * shGapLo * s ^ 6
      + (8959 : ℝ) / 4921875 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shScTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shScTail3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shScTail3Low s =
      (6260194096034673340775466873009028696787882747 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (18733414442860287553229181728855679277257039343 : ℝ)
      / 37500000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (205492271279892354683530992886517111114081170487 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (26351887648591009905142611219214790218760998543 : ℝ)
      / 7500000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (85943618696832098033321566952588210846538934429 : ℝ)
      / 22500000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (262019217434134458600309635495347189306384619687 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (9146095037343811179254497603390233287005645781 : ℝ)
      / 12500000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (10324707327025918618268423982843213207043821547 : ℝ)
      / 112500000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shScTail3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail3_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shScTail3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail3Low s =
      (10324707327025918618268423982843213207043821547 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (22417333088574998395057737534865896294144906743 : ℝ)
      / 37500000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (182930376548083916603453289125874173235688068887 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (53622828042365472507687069333374245557690659029 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (5056825211970274294749772200830766537757625381 : ℝ)
      / 2500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (111464264900319337483541759988409992334839793487 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (3256792513283821104373724627829354210341618581 : ℝ)
      / 12500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (3293236254067565168074664536687159529171790947 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail3_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shScTail3Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shScTail3Low s =
      (3293236254067565168074664536687159529171790947 : ℝ)
      / 112500000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (16794174937391522413681781863156045515330506029 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (36362518807342132329451321264561138068375426287 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (10104741686037176454154524418253764746586444829 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (12131748612887243918767286074946848206714414229 : ℝ)
      / 22500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (59907361860881226479674985593290828769527150887 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (35845441271496020415906601526774695415970353029 : ℝ)
      / 112500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (992775974166222032615514239449059558811084483 : ℝ)
      / 12500000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shScTail3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shScTail3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shScTail3Low s =
      (992775974166222032615514239449059558811084483 : ℝ)
      / 12500000000000000000000000000000000000000000
      + (133497225504879838194353977792580283945639847 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (32469373349321068148567567688514912889 : ℝ) / 112500000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (69604395149447734199132300582766163 : ℝ)
      / 562500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (13889806068464003239658557081 : ℝ)
      / 562500000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (11783614599421651763791127 : ℝ)
      / 4687500000000000000000000 * (s - (4 : ℝ)) ^ 5 + (1792300427753018683 : ℝ)
      / 14062500000000000000 * (s - (4 : ℝ)) ^ 6 + (60333044310823 : ℝ) / 23437500000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shScTail3Low
    ring
  rw [key]
  positivity

private theorem shScTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTail3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shScTail3_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact shScTail3_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact shScTail3_iv2 h1.le h2
  exact shScTail3_tail h2.le

private theorem shScTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shScTailB3 s := by
  rw [shScTail3_eq]
  exact le_trans (shScTail3_low_nonneg hs) (shScTail3_low_le hs)

private def shSpPairB0 (x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  bernB0 (shPair_c0 D 1) (shPair_c1 D 1) (shPair_c2 D 1) (shPair_c3 D 1) L

private def shSpPair0Exact (s : ℝ) : ℝ :=
  ((-163359498572756495550831460912033703179 : ℝ) / 3125000000000000000000000000000000
    + (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * Real.sqrt
    2) + ((-301760093011115357577028532777417651 : ℝ) / 4921875000000000000000000000000
    + (853850452394025180836090450919100453 : ℝ) / 19687500000000000000000000000000 * Real.sqrt
    2) * s + ((-4266601073113980980224447317899 : ℝ) / 140625000000000000000000000
    + (167708529315566948499205962237 : ℝ) / 7812500000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-5493771948620351354210597 : ℝ) / 703125000000000000000 + (15537916090848572902086791 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-50924847771973264919 : ℝ) / 46875000000000000 + (17983825919593249973 : ℝ)
    / 23437500000000000 * Real.sqrt 2) * s ^ 4 + ((-472159042800413 : ℝ) / 5859375000000
    + (1334504747298739 : ℝ) / 23437500000000 * Real.sqrt 2) * s ^ 5
    + ((-3511248851 : ℝ) / 1171875000 + (3757816351 : ℝ) / 1757812500 * Real.sqrt 2) * s ^ 6
    + ((-71672 : ℝ) / 1640625 + (17918 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem shSpPair0_eq (s : ℝ) : shSpPairB0 s = shSpPair0Exact s := by
  simp only [shSpPairB0, shSpPair0Exact, shPair_c0, shPair_c1, shPair_c2, shPair_c3, bernB0,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpPair0Low (s : ℝ) : ℝ :=
  (97210158778260817058487822919439259119141 : ℝ) / 156250000000000000000000000000000000000000000
    + (48651796692901558557680054817008831301075361 : ℝ)
    / 1968750000000000000000000000000000000000000 * s
    + (128055359182311908740784179428317799521 : ℝ) / 7031250000000000000000000000000000000 * s ^ 2
    - (115612783630057675157809296834533 : ℝ) / 281250000000000000000000000000000 * s ^ 3
    - (2945336719672123377776368399 : ℝ) / 2343750000000000000000000000 * s ^ 4
    - (136145852462568420114857 : ℝ) / 2343750000000000000000000 * s ^ 5 + (527573021999381243 : ℝ)
    / 19531250000000000000 * s ^ 6 + (217381791581849 : ℝ) / 82031250000000000 * s ^ 7

private theorem shSpPair0_low_le {s : ℝ} (hs : 0 ≤ s) : shSpPair0Low s ≤ shSpPair0Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpPair0Exact s - shSpPair0Low s =
      (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * shGapLo
      + (853850452394025180836090450919100453 : ℝ) / 19687500000000000000000000000000 * shGapLo * s
      + (167708529315566948499205962237 : ℝ) / 7812500000000000000000000 * shGapLo * s ^ 2
      + (15537916090848572902086791 : ℝ) / 2812500000000000000000 * shGapLo * s ^ 3
      + (17983825919593249973 : ℝ) / 23437500000000000 * shGapLo * s ^ 4 + (1334504747298739 : ℝ)
      / 23437500000000 * shGapLo * s ^ 5 + (3757816351 : ℝ) / 1757812500 * shGapLo * s ^ 6
      + (17918 : ℝ) / 546875 * shGapLo * s ^ 7 := by
    unfold shSpPair0Exact shSpPair0Low shGapLo
    ring
  have hrem : 0 ≤
      (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * shGapLo
      + (853850452394025180836090450919100453 : ℝ) / 19687500000000000000000000000000 * shGapLo * s
      + (167708529315566948499205962237 : ℝ) / 7812500000000000000000000 * shGapLo * s ^ 2
      + (15537916090848572902086791 : ℝ) / 2812500000000000000000 * shGapLo * s ^ 3
      + (17983825919593249973 : ℝ) / 23437500000000000 * shGapLo * s ^ 4 + (1334504747298739 : ℝ)
      / 23437500000000 * shGapLo * s ^ 5 + (3757816351 : ℝ) / 1757812500 * shGapLo * s ^ 6
      + (17918 : ℝ) / 546875 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpPair0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpPair0Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shSpPair0Low s =
      (97210158778260817058487822919439259119141 : ℝ)
      / 156250000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (973078803538052384173923889470084098734778761181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (8706784257872037421776140576625100883539257943543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (5735796189871635643803993136362885276048193201181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (8788523380016362644182033896430808259340100421181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (31640218056515008181594253173565035381166422923543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (9562131177852566207629690288490745095194314861181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (192378663346917539697047469593312191423604532269 : ℝ)
      / 1406250000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpPair0Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shSpPair0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair0_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ shSpPair0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shSpPair0Low s =
      (192378663346917539697047469593312191423604532269 : ℝ)
      / 1406250000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 7
      + (3096992610048450894226987243884616554772976433727 : ℝ)
      / 3281250000000000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (30013297970271727031901881832543662795914109563543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (15158774630774534788692797069388700398713943741181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (11128675991520677473812291427629872426848883653727 : ℝ)
      / 656250000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (249999490056798386021825467556929022380408474543543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (67572572997057121802921369825140093384494155133727 : ℝ)
      / 3281250000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (3159564591888500302841870494001849554942758997423 : ℝ)
      / 468750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpPair0Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shSpPair0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair0_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ shSpPair0Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : shSpPair0Low s =
      (3159564591888500302841870494001849554942758997423 : ℝ)
      / 468750000000000000000000000000000000000000000
      + (1454101533424656550605504739682508913461683929 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (19065230407705304782254718685679597999521 : ℝ) / 7031250000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (162759598473954914937167918451005467 : ℝ)
      / 281250000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (163684718606060547011229351601 : ℝ)
      / 2343750000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (11250135550996869139565143 : ℝ)
      / 2343750000000000000000000 * (s - (8 : ℝ)) ^ 5 + (10277990729272103729 : ℝ)
      / 58593750000000000000 * (s - (8 : ℝ)) ^ 6 + (217381791581849 : ℝ) / 82031250000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold shSpPair0Low
    ring
  rw [key]
  positivity

private theorem shSpPair0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPair0Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact shSpPair0_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact shSpPair0_iv1 h0.le h1
  exact shSpPair0_tail h1.le

private theorem shSpPair0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPairB0 s := by
  rw [shSpPair0_eq]
  exact le_trans (shSpPair0_low_nonneg hs) (shSpPair0_low_le hs)

private def shSpPairB1 (x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  let U := 6 + 8 * x + 2 * x ^ 2
  bernB1 (shPair_c0 D 1) (shPair_c1 D 1) (shPair_c2 D 1) (shPair_c3 D 1) L U

private def shSpPair1Exact (s : ℝ) : ℝ :=
  ((-490078495718269486652494382736101109537 : ℝ) / 3125000000000000000000000000000000
    + (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((-857121290287182295149609091104515453 : ℝ) / 4921875000000000000000000000000
    + (269445228405439786107177603350000151 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((-7525539138097386241358118846359 : ℝ) / 93750000000000000000000000
    + (887326888862353183876513855151 : ℝ) / 15625000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-26418530664256043581058129 : ℝ) / 1406250000000000000000 + (74733401325962950728071887 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-26676678011541602519 : ℝ) / 11718750000000000 + (56548926400116834413 : ℝ)
    / 35156250000000000 * Real.sqrt 2) * s ^ 4 + ((-201528480779461 : ℝ) / 1464843750000
    + (1138544609838641 : ℝ) / 11718750000000 * Real.sqrt 2) * s ^ 5
    + ((-3003075537 : ℝ) / 781250000 + (1066007679 : ℝ) / 390625000 * Real.sqrt 2) * s ^ 6
    + ((-21356 : ℝ) / 546875 + (16017 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem shSpPair1_eq (s : ℝ) : shSpPairB1 s = shSpPair1Exact s := by
  simp only [shSpPairB1, shSpPair1Exact, shPair_c0, shPair_c1, shPair_c2, shPair_c3, bernB1,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpPair1Low (s : ℝ) : ℝ :=
  (291630476334782451175463468758317777357423 : ℝ) / 156250000000000000000000000000000000000000000
    + (99270579296865077602589312088122337173126083 : ℝ)
    / 1968750000000000000000000000000000000000000 * s
    + (183959240545959757428949262977365280361 : ℝ) / 4687500000000000000000000000000000000 * s ^ 2
    + (1486706019277179555081247571809219 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    - (641948690184879750931801791 : ℝ) / 390625000000000000000000000 * s ^ 4
    - (208261763862176051046083 : ℝ) / 1171875000000000000000000 * s ^ 5 + (602474873236543923 : ℝ)
    / 39062500000000000000 * s ^ 6 + (129545862848029 : ℝ) / 54687500000000000 * s ^ 7

private theorem shSpPair1_low_le {s : ℝ} (hs : 0 ≤ s) : shSpPair1Low s ≤ shSpPair1Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpPair1Exact s - shSpPair1Low s =
      (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * shGapLo
      + (269445228405439786107177603350000151 : ℝ) / 2187500000000000000000000000000 * shGapLo * s
      + (887326888862353183876513855151 : ℝ) / 15625000000000000000000000 * shGapLo * s ^ 2
      + (74733401325962950728071887 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (56548926400116834413 : ℝ) / 35156250000000000 * shGapLo * s ^ 4 + (1138544609838641 : ℝ)
      / 11718750000000 * shGapLo * s ^ 5 + (1066007679 : ℝ) / 390625000 * shGapLo * s ^ 6
      + (16017 : ℝ) / 546875 * shGapLo * s ^ 7 := by
    unfold shSpPair1Exact shSpPair1Low shGapLo
    ring
  have hrem : 0 ≤
      (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * shGapLo
      + (269445228405439786107177603350000151 : ℝ) / 2187500000000000000000000000000 * shGapLo * s
      + (887326888862353183876513855151 : ℝ) / 15625000000000000000000000 * shGapLo * s ^ 2
      + (74733401325962950728071887 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (56548926400116834413 : ℝ) / 35156250000000000 * shGapLo * s ^ 4 + (1138544609838641 : ℝ)
      / 11718750000000 * shGapLo * s ^ 5 + (1066007679 : ℝ) / 390625000 * shGapLo * s ^ 6
      + (16017 : ℝ) / 546875 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpPair1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpPair1Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shSpPair1Low s =
      (291630476334782451175463468758317777357423 : ℝ)
      / 156250000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (1985540194977365191112754621152169161602336283543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (2010431758343138675456257536087035681702685981181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (12470415997514304365167221796801801124656979603543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (20807656632725979178004053700039676456249101263543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (9707458481196206337324547570273439365294807641181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (34093276300666775562178672923969471099562944583543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (233464925896788754962375788834646534172004532269 : ℝ)
      / 468750000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpPair1Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shSpPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair1_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (6 : ℝ)) :
    0 ≤ shSpPair1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (6 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpPair1Low s =
      (233464925896788754962375788834646534172004532269 : ℝ)
      / 468750000000000000000000000000000000000000000 * ((6 : ℝ) - s) ^ 7
      + (34432378009908532688114524976054825235145527073543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (4 : ℝ)) * ((6 : ℝ) - s) ^ 6
      + (11119734550086624037843731149603404684005729301181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((6 : ℝ) - s) ^ 5
      + (30924694140740402524575508454359945105899648733543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((6 : ℝ) - s) ^ 4
      + (27073740158727495343587945352878516528792909563543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((6 : ℝ) - s) ^ 3
      + (7325009726046053854086679916838062150898990131181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((6 : ℝ) - s) ^ 2
      + (16176327729725576372131378462588973009611831223543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((6 : ℝ) - s)
      + (73688162220486755964875744740126900214540762269 : ℝ)
      / 468750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpPair1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair1_iv2 {s : ℝ} (hl : (6 : ℝ) ≤ s) (hh : s ≤ (7 : ℝ)) :
    0 ≤ shSpPair1Low s := by
  have hy : 0 ≤ s - (6 : ℝ) := by linarith
  have hz : 0 ≤ (7 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpPair1Low s =
      (73688162220486755964875744740126900214540762269 : ℝ)
      / 468750000000000000000000000000000000000000000 * ((7 : ℝ) - s) ^ 7
      + (8160075904754541504189412483903494992500322468543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (6 : ℝ)) * ((7 : ℝ) - s) ^ 6
      + (1867208451457390122583531605514019781571950961181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 2 * ((7 : ℝ) - s) ^ 5
      + (3301123699379666386724628098176319654684083298543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 3 * ((7 : ℝ) - s) ^ 4
      + (1440808787777796115446808088041608188905013713543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 4 * ((7 : ℝ) - s) ^ 3
      + (82651920956501934901200882915539071292881376181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 5 * ((7 : ℝ) - s) ^ 2
      + (3123205067747921361470713873398996104974543543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 6 * ((7 : ℝ) - s)
      + (7140773414161108114586920105968474844108877269 : ℝ)
      / 468750000000000000000000000000000000000000000 * (s - (6 : ℝ)) ^ 7 := by
    unfold shSpPair1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair1_iv3 {s : ℝ} (hl : (7 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ shSpPair1Low s := by
  have hy : 0 ≤ s - (7 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpPair1Low s =
      (7140773414161108114586920105968474844108877269 : ℝ)
      / 468750000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 7
      + (2096264178695617864327083797281332608063035373543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (7 : ℝ)) * ((8 : ℝ) - s) ^ 6
      + (4434237710125245690634828815562484437794765788543 : ℝ)
      / 3281250000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 5
      + (8406996863679726799191377282576233557779196203543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 4
      + (14420748213964429577978000209051352234516326618543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 3
      + (22954062892667132120010789611889972734506157033543 : ℝ)
      / 3281250000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 2
      + (34568711566722599192666669481767587324248687448543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 6 * ((8 : ℝ) - s)
      + (339605150084644373798625869052605770545876992269 : ℝ)
      / 468750000000000000000000000000000000000000000 * (s - (7 : ℝ)) ^ 7 := by
    unfold shSpPair1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair1_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ shSpPair1Low s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : shSpPair1Low s =
      (339605150084644373798625869052605770545876992269 : ℝ)
      / 468750000000000000000000000000000000000000000
      + (3070649099144024751146266653793092189199046083 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (1780284200792693658607358761470403026787 : ℝ) / 1562500000000000000000000000000000000
      * (s - (8 : ℝ)) ^ 2 + (187789378946254900700675123442529219 : ℝ)
      / 562500000000000000000000000000000 * (s - (8 : ℝ)) ^ 3 + (56840571057813919687761274627 : ℝ)
      / 1171875000000000000000000000 * (s - (8 : ℝ)) ^ 4 + (4390222903621682398073917 : ℝ)
      / 1171875000000000000000000 * (s - (8 : ℝ)) ^ 5 + (5784309387157703923 : ℝ)
      / 39062500000000000000 * (s - (8 : ℝ)) ^ 6 + (129545862848029 : ℝ) / 54687500000000000
      * (s - (8 : ℝ)) ^ 7 := by
    unfold shSpPair1Low
    ring
  rw [key]
  positivity

private theorem shSpPair1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPair1Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact shSpPair1_iv0 hs h0
  rcases le_or_gt s ((6 : ℝ)) with h1 | h1
  · exact shSpPair1_iv1 h0.le h1
  rcases le_or_gt s ((7 : ℝ)) with h2 | h2
  · exact shSpPair1_iv2 h1.le h2
  rcases le_or_gt s ((8 : ℝ)) with h3 | h3
  · exact shSpPair1_iv3 h2.le h3
  exact shSpPair1_tail h3.le

private theorem shSpPair1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPairB1 s := by
  rw [shSpPair1_eq]
  exact le_trans (shSpPair1_low_nonneg hs) (shSpPair1_low_le hs)

private def shSpPairB2 (x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  let U := 6 + 8 * x + 2 * x ^ 2
  bernB2 (shPair_c0 D 1) (shPair_c1 D 1) (shPair_c2 D 1) (shPair_c3 D 1) L U

private def shSpPair2Exact (s : ℝ) : ℝ :=
  ((-490078495718269486652494382736101109537 : ℝ) / 3125000000000000000000000000000000
    + (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * Real.sqrt
    2) + ((-808962301541018517568132583876777953 : ℝ) / 4921875000000000000000000000000
    + (762820918038613535806975169180900453 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((-164526781151252576052152326423 : ℝ) / 2343750000000000000000000
    + (87280121217494990445485967899 : ℝ) / 1757812500000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-2597736995482630988220647 : ℝ) / 175781250000000000000 + (4899287258171332884226919 : ℝ)
    / 468750000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-190411621699079268777 : ℝ) / 125000000000000000 + (605744082286314496331 : ℝ)
    / 562500000000000000 * Real.sqrt 2) * s ^ 4 + ((-3341728236020677 : ℝ) / 46875000000000
    + (9446309759714531 : ℝ) / 187500000000000 * Real.sqrt 2) * s ^ 5
    + ((-4842302283 : ℝ) / 3125000000 + (5165129783 : ℝ) / 4687500000 * Real.sqrt 2) * s ^ 6
    + ((-2447 : ℝ) / 109375 + (7341 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem shSpPair2_eq (s : ℝ) : shSpPairB2 s = shSpPair2Exact s := by
  simp only [shSpPairB2, shSpPair2Exact, shPair_c0, shPair_c1, shPair_c2, shPair_c3, bernB2,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpPair2Low (s : ℝ) : ℝ :=
  (291630476334782451175463468758317777357423 : ℝ) / 156250000000000000000000000000000000000000000
    + (52585768515025479532138459725218180443026083 : ℝ)
    / 1968750000000000000000000000000000000000000 * s + (1254842921319332214185971034741812021 : ℝ)
    / 58593750000000000000000000000000000 * s ^ 2 + (401949549624380427585770731831409 : ℝ)
    / 140625000000000000000000000000000 * s ^ 3 - (6693371706049044735473177851 : ℝ)
    / 18750000000000000000000000000 * s ^ 4 - (781356754632240023620153 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (1371438867327168857 : ℝ) / 156250000000000000000 * s ^ 6
    + (59374176135817 : ℝ) / 43750000000000000 * s ^ 7

private theorem shSpPair2_low_le {s : ℝ} (hs : 0 ≤ s) : shSpPair2Low s ≤ shSpPair2Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpPair2Exact s - shSpPair2Low s =
      (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * shGapLo
      + (762820918038613535806975169180900453 : ℝ) / 6562500000000000000000000000000 * shGapLo * s
      + (87280121217494990445485967899 : ℝ) / 1757812500000000000000000 * shGapLo * s ^ 2
      + (4899287258171332884226919 : ℝ) / 468750000000000000000 * shGapLo * s ^ 3
      + (605744082286314496331 : ℝ) / 562500000000000000 * shGapLo * s ^ 4 + (9446309759714531 : ℝ)
      / 187500000000000 * shGapLo * s ^ 5 + (5165129783 : ℝ) / 4687500000 * shGapLo * s ^ 6
      + (7341 : ℝ) / 437500 * shGapLo * s ^ 7 := by
    unfold shSpPair2Exact shSpPair2Low shGapLo
    ring
  have hrem : 0 ≤
      (173268915880563453257467223622497243179 : ℝ) / 1562500000000000000000000000000000 * shGapLo
      + (762820918038613535806975169180900453 : ℝ) / 6562500000000000000000000000000 * shGapLo * s
      + (87280121217494990445485967899 : ℝ) / 1757812500000000000000000 * shGapLo * s ^ 2
      + (4899287258171332884226919 : ℝ) / 468750000000000000000 * shGapLo * s ^ 3
      + (605744082286314496331 : ℝ) / 562500000000000000 * shGapLo * s ^ 4 + (9446309759714531 : ℝ)
      / 187500000000000 * shGapLo * s ^ 5 + (5165129783 : ℝ) / 4687500000 * shGapLo * s ^ 6
      + (7341 : ℝ) / 437500 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpPair2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shSpPair2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpPair2Low s =
      (291630476334782451175463468758317777357423 : ℝ)
      / 156250000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (525986294190318434382352976641904222570075453543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (444309597905367881893798361892083973234778761181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (2465974457175349880847701028457883317542597113543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (3958896769659825352615282188162236224084857943543 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (1943282917989731778143427384125022815777039591181 : ℝ)
      / 1093750000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (8082517014298144761150127856292457795281379603543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (72957654798269011440640168203542871264868302269 : ℝ)
      / 468750000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpPair2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpPair2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair2_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ shSpPair2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : shSpPair2Low s =
      (72957654798269011440640168203542871264868302269 : ℝ)
      / 468750000000000000000000000000000000000000000
      + (264225824104739992062397686962834428065426083 : ℝ)
      / 1968750000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (1739240985350225419214871275495334521 : ℝ) / 58593750000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (70300934811348651779334160771409 : ℝ)
      / 140625000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (2492321728682210798725292149 : ℝ)
      / 18750000000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (3330985555208295130459847 : ℝ)
      / 18750000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (4340147674118018857 : ℝ)
      / 156250000000000000000 * (s - (2 : ℝ)) ^ 6 + (59374176135817 : ℝ) / 43750000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold shSpPair2Low
    ring
  rw [key]
  positivity

private theorem shSpPair2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPair2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shSpPair2_iv0 hs h0
  exact shSpPair2_tail h0.le

private theorem shSpPair2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPairB2 s := by
  rw [shSpPair2_eq]
  exact le_trans (shSpPair2_low_nonneg hs) (shSpPair2_low_le hs)

private def shSpPairB3 (x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  let U := 6 + 8 * x + 2 * x ^ 2
  bernB3 (shPair_c0 D 1) (shPair_c1 D 1) (shPair_c2 D 1) (shPair_c3 D 1) L U

private def shSpPair3Exact (s : ℝ) : ℝ :=
  ((-163359498572756495550831460912033703179 : ℝ) / 3125000000000000000000000000000000
    + (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * Real.sqrt
    2) + ((-253601104264951579995552025549680151 : ℝ) / 4921875000000000000000000000000
    + (717306150860907713292417528311800453 : ℝ) / 19687500000000000000000000000000 * Real.sqrt
    2) * s + ((-5699798470086112362632817267481 : ℝ) / 281250000000000000000000000
    + (2015221225318625653735960055827 : ℝ) / 140625000000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-592179107279731337014249 : ℝ) / 156250000000000000000 + (15073547836915189686824723 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-4834595755647705803 : ℝ) / 15000000000000000 + (569588166409702867 : ℝ) / 2500000000000000
    * Real.sqrt 2) * s ^ 4 + ((-177279256056243 : ℝ) / 15625000000000 + (1505126013186187 : ℝ)
    / 187500000000000 * Real.sqrt 2) * s ^ 5 + ((-2214425917 : ℝ) / 6250000000 + (2391485917 : ℝ)
    / 9375000000 * Real.sqrt 2) * s ^ 6 + ((-13031 : ℝ) / 1093750 + (39093 : ℝ) / 4375000
    * Real.sqrt 2) * s ^ 7

private theorem shSpPair3_eq (s : ℝ) : shSpPairB3 s = shSpPair3Exact s := by
  simp only [shSpPairB3, shSpPair3Exact, shPair_c0, shPair_c1, shPair_c2, shPair_c3, bernB3,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpPair3Low (s : ℝ) : ℝ :=
  (97210158778260817058487822919439259119141 : ℝ) / 156250000000000000000000000000000000000000000
    + (1966985911061960487229202454104674570975361 : ℝ)
    / 1968750000000000000000000000000000000000000 * s + (5395297843384276599353618262574642999 : ℝ)
    / 14062500000000000000000000000000000000 * s ^ 2 - (41069269062997798142927746050883 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 - (73994811766610808018305563 : ℝ)
    / 750000000000000000000000000 * s ^ 4 + (40618274962570378232773 : ℝ)
    / 6250000000000000000000000 * s ^ 5 + (2014431417941871443 : ℝ) / 312500000000000000000 * s ^ 6
    + (316185079373041 : ℝ) / 437500000000000000 * s ^ 7

private theorem shSpPair3_low_le {s : ℝ} (hs : 0 ≤ s) : shSpPair3Low s ≤ shSpPair3Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpPair3Exact s - shSpPair3Low s =
      (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * shGapLo
      + (717306150860907713292417528311800453 : ℝ) / 19687500000000000000000000000000 * shGapLo * s
      + (2015221225318625653735960055827 : ℝ) / 140625000000000000000000000 * shGapLo * s ^ 2
      + (15073547836915189686824723 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (569588166409702867 : ℝ) / 2500000000000000 * shGapLo * s ^ 4 + (1505126013186187 : ℝ)
      / 187500000000000 * shGapLo * s ^ 5 + (2391485917 : ℝ) / 9375000000 * shGapLo * s ^ 6
      + (39093 : ℝ) / 4375000 * shGapLo * s ^ 7 := by
    unfold shSpPair3Exact shSpPair3Low shGapLo
    ring
  have hrem : 0 ≤
      (173268915880563453257467223622497243179 : ℝ) / 4687500000000000000000000000000000 * shGapLo
      + (717306150860907713292417528311800453 : ℝ) / 19687500000000000000000000000000 * shGapLo * s
      + (2015221225318625653735960055827 : ℝ) / 140625000000000000000000000 * shGapLo * s ^ 2
      + (15073547836915189686824723 : ℝ) / 5625000000000000000000 * shGapLo * s ^ 3
      + (569588166409702867 : ℝ) / 2500000000000000 * shGapLo * s ^ 4 + (1505126013186187 : ℝ)
      / 187500000000000 * shGapLo * s ^ 5 + (2391485917 : ℝ) / 9375000000 * shGapLo * s ^ 6
      + (39093 : ℝ) / 4375000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpPair3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shSpPair3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpPair3Low s =
      (97210158778260817058487822919439259119141 : ℝ)
      / 156250000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 7
      + (19712728790640817892614817670954218423025151181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (133254597665257242772910657771211892795536283543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (70709462372064187071383067219982538239732371181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (92028917546086667353078597245415768346685981181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (298180706920511743618471393319288447758118773543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (86138506567115511668325996396749508957793201181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (429222936187142040481084668463276703822767423 : ℝ)
      / 468750000000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpPair3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpPair3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair3_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shSpPair3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpPair3Low s =
      (429222936187142040481084668463276703822767423 : ℝ)
      / 468750000000000000000000000000000000000000000 * ((3 : ℝ) - s) ^ 7
      + (51574404145707064091916171197777758714023616181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (112818355609799823064507126827135630997601263543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (22544919953762063390869841141369758817477226181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (8838373020003786237249532285342132668854031181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (1505824117179924192305406611034181159992508543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (3756380104945388786961098556218270470907641181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (189646124156319717702280063434887696745472423 : ℝ)
      / 468750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shSpPair3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpPair3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair3_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpPair3Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpPair3Low s =
      (189646124156319717702280063434887696745472423 : ℝ)
      / 468750000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (51999580397012608217509240093638712372261251181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (290965025869583240775594255835556832568114168543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (172120555962843384721709452861534915372914861181 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (96576016462860900628108130382259118140963888727 : ℝ)
      / 656250000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (1398145288884092212919989363756385969517905413543 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (722288181019160969757105409600929550122145276181 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (22162212501129226100360519192115219668804532269 : ℝ)
      / 1406250000000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shSpPair3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpPair3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpPair3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shSpPair3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shSpPair3Low s =
      (22162212501129226100360519192115219668804532269 : ℝ)
      / 1406250000000000000000000000000000000000000000
      + (8081338478581580203568000684727026969983929 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (460373486335889473043361753416779942999 : ℝ) / 14062500000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (2619153237462731493525160401949117 : ℝ)
      / 187500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (2397952249670553490908349637 : ℝ)
      / 750000000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (2525233736565265470872773 : ℝ)
      / 6250000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (8338133005402691443 : ℝ)
      / 312500000000000000000 * (s - (4 : ℝ)) ^ 6 + (316185079373041 : ℝ) / 437500000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpPair3Low
    ring
  rw [key]
  positivity

private theorem shSpPair3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPair3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shSpPair3_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact shSpPair3_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact shSpPair3_iv2 h1.le h2
  exact shSpPair3_tail h2.le

private theorem shSpPair3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpPairB3 s := by
  rw [shSpPair3_eq]
  exact le_trans (shSpPair3_low_nonneg hs) (shSpPair3_low_le hs)

private def shSpTailB0 (q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  bernB0 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L

private def shSpTail0Exact (s : ℝ) : ℝ :=
  ((-27740417310092958148292448619799434393 : ℝ) / 18750000000000000000000000000000000
    + (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * Real.sqrt 2)
    + ((-22115312450997955525329995647 : ℝ) / 11250000000000000000000000
    + (55223138982816975792271156877386717 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-127971703200197488810329995647 : ℝ) / 112500000000000000000000000
    + (574829960662696242858049 : ℝ) / 750000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-38979315156839906657 : ℝ) / 112500000000000000 + (2654526967601111242858049 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-14224388910204434073 : ℝ) / 250000000000000000 + (1989753204163049 : ℝ) / 45000000000000
    * Real.sqrt 2) * s ^ 4 + ((-17808037007 : ℝ) / 3750000000 + (633269800462561 : ℝ)
    / 125000000000000 * Real.sqrt 2) * s ^ 5 + ((-17808037007 : ℝ) / 112500000000 + (148387 : ℝ)
    / 450000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (148387 : ℝ) / 15750000 * Real.sqrt 2) * s ^ 7

private theorem shSpTail0_eq (s : ℝ) : shSpTailB0 s = shSpTail0Exact s := by
  simp only [shSpTailB0, shSpTail0Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB0,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpTail0Low (s : ℝ) : ℝ :=
  (4245553217170718600731981283817186426804949 : ℝ) / 37500000000000000000000000000000000000000
    + (9910264680719560203469444515288490638414847 : ℝ) / 562500000000000000000000000000000000000000
    * s - (12063708472655391746211147338595161 : ℝ) / 225000000000000000000000000000000 * s ^ 2
    - (14386347642558956176706030348198387 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (8451532108658310249028871 : ℝ) / 1500000000000000000000000 * s ^ 4
    + (90593252066049239687028871 : ℝ) / 37500000000000000000000000 * s ^ 5
    + (13861875985139719 : ℝ) / 45000000000000000 * s ^ 6 + (999290037520939 : ℝ)
    / 75000000000000000 * s ^ 7

private theorem shSpTail0_low_le {s : ℝ} (hs : 0 ≤ s) : shSpTail0Low s ≤ shSpTail0Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpTail0Exact s - shSpTail0Low s =
      (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * shGapLo
      + (55223138982816975792271156877386717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (574829960662696242858049 : ℝ) / 750000000000000000000 * shGapLo * s ^ 2
      + (2654526967601111242858049 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (1989753204163049 : ℝ) / 45000000000000 * shGapLo * s ^ 4 + (633269800462561 : ℝ)
      / 125000000000000 * shGapLo * s ^ 5 + (148387 : ℝ) / 450000 * shGapLo * s ^ 6 + (148387 : ℝ)
      / 15750000 * shGapLo * s ^ 7 := by
    unfold shSpTail0Exact shSpTail0Low shGapLo
    ring
  have hrem : 0 ≤
      (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * shGapLo
      + (55223138982816975792271156877386717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (574829960662696242858049 : ℝ) / 750000000000000000000 * shGapLo * s ^ 2
      + (2654526967601111242858049 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (1989753204163049 : ℝ) / 45000000000000 * shGapLo * s ^ 4 + (633269800462561 : ℝ)
      / 125000000000000 * shGapLo * s ^ 5 + (148387 : ℝ) / 450000 * shGapLo * s ^ 6 + (148387 : ℝ)
      / 15750000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ shSpTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpTail0Low s =
      (4245553217170718600731981283817186426804949 : ℝ) / 37500000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (113923338120911253320081869829023266363233623 : ℝ)
      / 140625000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (1366651580311455241085862903147656765774048017 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (221957987949594879352033948482681152764882093 : ℝ)
      / 56250000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (419984930013652525957674829354703377568179033 : ℝ)
      / 112500000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (28802958781968485943067047764056672450494541 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (112691556442656275941630548489566410715002909 : ℝ)
      / 187500000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (6825018230365940038209923323659865173414847 : ℝ)
      / 93750000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail0_iv1 {s : ℝ} (hl : (1 : ℝ) ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shSpTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpTail0Low s =
      (6825018230365940038209923323659865173414847 : ℝ) / 93750000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (26136318002530015042749101524303271380204269 : ℝ)
      / 62500000000000000000000000000000000000000 * (s - (1 : ℝ)) * ((2 : ℝ) - s) ^ 6
      + (133757876861886820770445880015612039920189951 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2 * ((2 : ℝ) - s) ^ 5
      + (24112373202231253685504696579030866199733623 : ℝ)
      / 22500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 * ((2 : ℝ) - s) ^ 4
      + (34503089165397134052330182563462218518541481 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4 * ((2 : ℝ) - s) ^ 3
      + (102657063448040979018163256738919597926493427 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5 * ((2 : ℝ) - s) ^ 2
      + (1952336097349519756037987305217548694619541 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 * ((2 : ℝ) - s)
      + (3854708396665176810976699196363206559634643 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold shSpTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail0_tail {s : ℝ} (hS : (2 : ℝ) ≤ s) : 0 ≤ shSpTail0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have key : shSpTail0Low s =
      (3854708396665176810976699196363206559634643 : ℝ) / 187500000000000000000000000000000000000000
      + (49711498772376396933902886240146558638414847 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (2 : ℝ))
      + (316158854184786443060097049617833873 : ℝ) / 1125000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 + (208876287744384756541901840851801613 : ℝ)
      / 1125000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 + (390043045577373512619202097 : ℝ)
      / 7500000000000000000000000 * (s - (2 : ℝ)) ^ 4 + (271182193493325867687028871 : ℝ)
      / 37500000000000000000000000 * (s - (2 : ℝ)) ^ 5 + (111279561501578033 : ℝ)
      / 225000000000000000 * (s - (2 : ℝ)) ^ 6 + (999290037520939 : ℝ) / 75000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold shSpTail0Low
    ring
  rw [key]
  positivity

private theorem shSpTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact shSpTail0_iv0 hs h0
  rcases le_or_gt s ((2 : ℝ)) with h1 | h1
  · exact shSpTail0_iv1 h0.le h1
  exact shSpTail0_tail h1.le

private theorem shSpTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTailB0 s := by
  rw [shSpTail0_eq]
  exact le_trans (shSpTail0_low_nonneg hs) (shSpTail0_low_le hs)

private def shSpTailB1 (q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  let U := 6 + 8 * q + 2 * q ^ 2
  bernB1 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shSpTail1Exact (s : ℝ) : ℝ :=
  ((-27740417310092958148292448619799434393 : ℝ) / 6250000000000000000000000000000000
    + (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * Real.sqrt 2)
    + ((-509582776241883814063039318091 : ℝ) / 93750000000000000000000000
    + (50965773990311172041780776877386717 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((-1588170065752172962449634075079 : ℝ) / 562500000000000000000000000
    + (21552084037182629481994487 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-84447315651436296869 : ℝ) / 112500000000000000 + (1154200934116677513567769 : ℝ)
    / 2250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-232864209945400544111 : ℝ) / 2250000000000000000 + (17748740440940027 : ℝ)
    / 225000000000000 * Real.sqrt 2) * s ^ 4 + ((-8582203847 : ℝ) / 1250000000
    + (7663335764724487 : ℝ) / 1125000000000000 * Real.sqrt 2) * s ^ 5
    + ((-6275745557 : ℝ) / 37500000000 + (1100197 : ℝ) / 3750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (112061 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem shSpTail1_eq (s : ℝ) : shSpTailB1 s = shSpTail1Exact s := by
  simp only [shSpTailB1, shSpTail1Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB1,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpTail1Low (s : ℝ) : ℝ :=
  (4245553217170718600731981283817186426804949 : ℝ) / 12500000000000000000000000000000000000000
    + (10498573141693121559874777337359910638414847 : ℝ)
    / 187500000000000000000000000000000000000000 * s - (128415177232180127097747026860934581 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 2 - (5665969830079776168885139409674747 : ℝ)
    / 225000000000000000000000000000000 * s ^ 3 + (181408845202222576409398399 : ℝ)
    / 22500000000000000000000000 * s ^ 4 + (103786996972281498061358473 : ℝ)
    / 37500000000000000000000000 * s ^ 5 + (92833896297878689 : ℝ) / 375000000000000000 * s ^ 6
    + (754658028632117 : ℝ) / 125000000000000000 * s ^ 7

private theorem shSpTail1_low_le {s : ℝ} (hs : 0 ≤ s) : shSpTail1Low s ≤ shSpTail1Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpTail1Exact s - shSpTail1Low s =
      (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * shGapLo
      + (50965773990311172041780776877386717 : ℝ) / 13125000000000000000000000000000 * shGapLo * s
      + (21552084037182629481994487 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 2
      + (1154200934116677513567769 : ℝ) / 2250000000000000000000 * shGapLo * s ^ 3
      + (17748740440940027 : ℝ) / 225000000000000 * shGapLo * s ^ 4 + (7663335764724487 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (1100197 : ℝ) / 3750000 * shGapLo * s ^ 6
      + (112061 : ℝ) / 26250000 * shGapLo * s ^ 7 := by
    unfold shSpTail1Exact shSpTail1Low shGapLo
    ring
  have hrem : 0 ≤
      (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * shGapLo
      + (50965773990311172041780776877386717 : ℝ) / 13125000000000000000000000000000 * shGapLo * s
      + (21552084037182629481994487 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 2
      + (1154200934116677513567769 : ℝ) / 2250000000000000000000 * shGapLo * s ^ 3
      + (17748740440940027 : ℝ) / 225000000000000 * shGapLo * s ^ 4 + (7663335764724487 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (1100197 : ℝ) / 3750000 * shGapLo * s ^ 6
      + (112061 : ℝ) / 26250000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shSpTail1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpTail1Low s =
      (4245553217170718600731981283817186426804949 : ℝ) / 12500000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (466780234086311696196607589475524396091349339 : ℝ)
      / 187500000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (4133166068862921199651720243630328794313611297 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (415609782058191062812428495038107988645008727 : ℝ)
      / 37500000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (333170500071864051895723431473505767921838421 : ℝ)
      / 37500000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (395241564302979309324005030605994374157602607 : ℝ)
      / 112500000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (101368907720733018290655626681348312475497809 : ℝ)
      / 187500000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1735512917061987998689156280063194559634643 : ℝ)
      / 62500000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpTail1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (9 : ℝ) / 4) :
    0 ≤ shSpTail1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (9 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 16384 * shSpTail1Low s =
      (1735512917061987998689156280063194559634643 : ℝ) / 62500000000000000000000000000000000000000
      * ((9 : ℝ) / 4 - s) ^ 7 + (113321516801991356730797455125297729647724859 : ℝ)
      / 750000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((9 : ℝ) / 4 - s) ^ 6
      + (378856625564316307983315847566843461350128677 : ℝ)
      / 1125000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((9 : ℝ) / 4 - s) ^ 5
      + (58841997153411534494276001840126683018304553 : ℝ)
      / 150000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((9 : ℝ) / 4 - s) ^ 4
      + (188797189713553641718196177959891170939847 : ℝ) / 750000000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 4 * ((9 : ℝ) / 4 - s) ^ 3
      + (193120707062955396092964212176892890499958223 : ℝ)
      / 2250000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((9 : ℝ) / 4 - s) ^ 2
      + (5243085002998215091207974860769285794899547 : ℝ)
      / 375000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((9 : ℝ) / 4 - s)
      + (258509040055998710398814071625258857593521 : ℝ)
      / 250000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shSpTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * shSpTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail1_iv2 {s : ℝ} (hl : (9 : ℝ) / 4 ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ shSpTail1Low s := by
  have hy : 0 ≤ s - (9 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 16384 * shSpTail1Low s =
      (258509040055998710398814071625258857593521 : ℝ) / 250000000000000000000000000000000000000000
      * ((5 : ℝ) / 2 - s) ^ 7 + (92802419088878913583560321680575107282197 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) * ((5 : ℝ) / 2 - s) ^ 6
      + (2210284225883786917498692070040001921578543 : ℝ)
      / 450000000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (12874768135065235314519409850796482715187723 : ℝ)
      / 225000000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (69169929139609694549273459658603608376869987 : ℝ)
      / 450000000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (25484104267514090087360271074923469209068349 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (228071912092644913042281103252653749301109069 : ℝ)
      / 2250000000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 6 * ((5 : ℝ) / 2 - s)
      + (4969258244976403973557825651265439472733623 : ℝ)
      / 225000000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 7 := by
    unfold shSpTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * shSpTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail1_iv3 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ shSpTail1Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * shSpTail1Low s =
      (4969258244976403973557825651265439472733623 : ℝ) / 225000000000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (146850101814938752090645295065108697667960673 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (1406145960395544203046614056295623829003497661 : ℝ)
      / 1125000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (176950427031050743265011909295606920291602607 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (1020764368050348973456777203206604766456654969 : ℝ)
      / 225000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (425539864772891275358786642308052706649069853 : ℝ)
      / 112500000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (637639842389717179073051155239810368304048017 : ℝ)
      / 375000000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (2497404723079237100998430761677243721554949 : ℝ) / 7812500000000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold shSpTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * shSpTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail1_iv4 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpTail1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * shSpTail1Low s =
      (2497404723079237100998430761677243721554949 : ℝ) / 7812500000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (621052138042218319830157948645520467359646279 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (4031464639037678153808808134057613403741275067 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (3785190652267247593169591956136036063409427919 : ℝ)
      / 112500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (260940839876807078960481484572730270566233623 : ℝ)
      / 5625000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (21189260061982219636167789368592838818219751003 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (4702945943123316360312262559622610637077580771 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (1764351950580418278582453864264656148867200869 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold shSpTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * shSpTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shSpTail1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shSpTail1Low s =
      (1764351950580418278582453864264656148867200869 : ℝ)
      / 562500000000000000000000000000000000000000
      + (981523922605431743150883976869123922638414847 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (3610599413382414325304339605358580599 : ℝ) / 1125000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (22940279948690632258169193167813917 : ℝ)
      / 25000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (122717561308140929965828003 : ℝ)
      / 900000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (402657877373307745261358473 : ℝ)
      / 37500000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (156225170702976517 : ℝ)
      / 375000000000000000 * (s - (4 : ℝ)) ^ 6 + (754658028632117 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpTail1Low
    ring
  rw [key]
  positivity

private theorem shSpTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTail1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shSpTail1_iv0 hs h0
  rcases le_or_gt s ((9 : ℝ) / 4) with h1 | h1
  · exact shSpTail1_iv1 h0.le h1
  rcases le_or_gt s ((5 : ℝ) / 2) with h2 | h2
  · exact shSpTail1_iv2 h1.le h2
  rcases le_or_gt s ((3 : ℝ)) with h3 | h3
  · exact shSpTail1_iv3 h2.le h3
  rcases le_or_gt s ((4 : ℝ)) with h4 | h4
  · exact shSpTail1_iv4 h3.le h4
  exact shSpTail1_tail h4.le

private theorem shSpTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTailB1 s := by
  rw [shSpTail1_eq]
  exact le_trans (shSpTail1_low_nonneg hs) (shSpTail1_low_le hs)

private def shSpTailB2 (q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  let U := 6 + 8 * q + 2 * q ^ 2
  bernB2 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shSpTail2Exact (s : ℝ) : ℝ :=
  ((-27740417310092958148292448619799434393 : ℝ) / 6250000000000000000000000000000000
    + (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * Real.sqrt 2)
    + ((-155427580402939579997609581669 : ℝ) / 31250000000000000000000000
    + (46708408997805368291290396877386717 : ℝ) / 13125000000000000000000000000000 * Real.sqrt
    2) * s + ((-1288207515591108409656318215453 : ℝ) / 562500000000000000000000000
    + (17595069966728200035376769 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-291252358454626777291 : ℝ) / 562500000000000000 + (4010115523892431807103543 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3
    + ((-127324564132912572479 : ℝ) / 2250000000000000000 + (9710087716533203 : ℝ) / 225000000000000
    * Real.sqrt 2) * s ^ 4 + ((-3293236499 : ℝ) / 1250000000 + (2882403569690167 : ℝ)
    / 1125000000000000 * Real.sqrt 2) * s ^ 5 + ((-434965709 : ℝ) / 12500000000 + (224459 : ℝ)
    / 3750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (9847 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem shSpTail2_eq (s : ℝ) : shSpTailB2 s = shSpTail2Exact s := by
  simp only [shSpTailB2, shSpTail2Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB2,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpTail2Low (s : ℝ) : ℝ :=
  (4245553217170718600731981283817186426804949 : ℝ) / 12500000000000000000000000000000000000000
    + (3695627200888894305426703386477110212804949 : ℝ) / 62500000000000000000000000000000000000000
    * s - (88096373402608304755822379642941747 : ℝ) / 1125000000000000000000000000000000 * s ^ 2
    - (15388740853338071121380178252152309 : ℝ) / 1125000000000000000000000000000000 * s ^ 3
    + (99968132723234251311637111 : ℝ) / 22500000000000000000000000 * s ^ 4
    + (37080712379317854341007193 : ℝ) / 37500000000000000000000000 * s ^ 5 + (6231441643200261 : ℝ)
    / 125000000000000000 * s ^ 6 + (66313147374559 : ℝ) / 125000000000000000 * s ^ 7

private theorem shSpTail2_low_le {s : ℝ} (hs : 0 ≤ s) : shSpTail2Low s ≤ shSpTail2Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpTail2Exact s - shSpTail2Low s =
      (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * shGapLo
      + (46708408997805368291290396877386717 : ℝ) / 13125000000000000000000000000000 * shGapLo * s
      + (17595069966728200035376769 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 2
      + (4010115523892431807103543 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (9710087716533203 : ℝ) / 225000000000000 * shGapLo * s ^ 4 + (2882403569690167 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (224459 : ℝ) / 3750000 * shGapLo * s ^ 6 + (9847 : ℝ)
      / 26250000 * shGapLo * s ^ 7 := by
    unfold shSpTail2Exact shSpTail2Low shGapLo
    ring
  have hrem : 0 ≤
      (422329338556650394862503898923177 : ℝ) / 125000000000000000000000000000 * shGapLo
      + (46708408997805368291290396877386717 : ℝ) / 13125000000000000000000000000000 * shGapLo * s
      + (17595069966728200035376769 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 2
      + (4010115523892431807103543 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (9710087716533203 : ℝ) / 225000000000000 * shGapLo * s ^ 4 + (2882403569690167 : ℝ)
      / 1125000000000000 * shGapLo * s ^ 5 + (224459 : ℝ) / 3750000 * shGapLo * s ^ 6 + (9847 : ℝ)
      / 26250000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ shSpTail2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpTail2Low s =
      (4245553217170718600731981283817186426804949 : ℝ) / 12500000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (155985617002752939636472751706555745363783113 : ℝ)
      / 62500000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (4234982781117113053166161519660885582313611297 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (449469797589629861771622395128190778245008727 : ℝ)
      / 37500000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (134422489794391160301613514236679031440612807 : ℝ)
      / 12500000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (603274077428800881957001668497114114957602607 : ℝ)
      / 112500000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (255549103923517558541894286719362404475497809 : ℝ)
      / 187500000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (8826924529734359143754738163763182559634643 : ℝ)
      / 62500000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpTail2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpTail2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * shSpTail2Low s =
      (8826924529734359143754738163763182559634643 : ℝ) / 62500000000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (115181726325325525495804716158691263029157197 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (489757590376547814955396072393490028753882019 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (14388117575594655559937753896125463109689951 : ℝ)
      / 22500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (165779174039309718761685444242743859778938837 : ℝ)
      / 112500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (1740525726428236114602696041607373385228283757 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (1503624506229603658920841833758047274239917001 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (455984639149117965873903733352541492867200869 : ℝ)
      / 562500000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold shSpTail2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * shSpTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shSpTail2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shSpTail2Low s =
      (455984639149117965873903733352541492867200869 : ℝ)
      / 562500000000000000000000000000000000000000
      + (281377994635703683699414049951623862638414847 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (229445611118209144442962343946246109 : ℝ) / 225000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (106568961559975491748254678982615897 : ℝ)
      / 375000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (840872421282721967403723427 : ℝ)
      / 22500000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (88631457465715280741007193 : ℝ)
      / 37500000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (8088209769687913 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 6 + (66313147374559 : ℝ) / 125000000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpTail2Low
    ring
  rw [key]
  positivity

private theorem shSpTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTail2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact shSpTail2_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact shSpTail2_iv1 h0.le h1
  exact shSpTail2_tail h1.le

private theorem shSpTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTailB2 s := by
  rw [shSpTail2_eq]
  exact le_trans (shSpTail2_low_nonneg hs) (shSpTail2_low_le hs)

private def shSpTailB3 (q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  let U := 6 + 8 * q + 2 * q ^ 2
  bernB3 (shTail_c0 p) (shTail_c1 p) (shTail_c2 p) (shTail_c3 p) L U

private def shSpTail3Exact (s : ℝ) : ℝ :=
  ((-27740417310092958148292448619799434393 : ℝ) / 18750000000000000000000000000000000
    + (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * Real.sqrt 2)
    + ((-422982706175753665922618171923 : ℝ) / 281250000000000000000000000
    + (42451044005299564540800016877386717 : ℝ) / 39375000000000000000000000000000 * Real.sqrt
    2) * s + ((-339895965839922891258334118609 : ℝ) / 562500000000000000000000000
    + (1555145113162004732084339 : ℝ) / 3750000000000000000000 * Real.sqrt 2) * s ^ 2
    + ((-21060433775214942077 : ℝ) / 187500000000000000 + (875525820910155482122747 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-90163068494897489 : ℝ) / 10000000000000000
    + (521995098802807 : ℝ) / 75000000000000 * Real.sqrt 2) * s ^ 4 + ((-342438881 : ℝ) / 1250000000
    + (102405336376243 : ℝ) / 375000000000000 * Real.sqrt 2) * s ^ 5
    + ((-203648639 : ℝ) / 37500000000 + (40087 : ℝ) / 3750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (13031 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem shSpTail3_eq (s : ℝ) : shSpTailB3 s = shSpTail3Exact s := by
  simp only [shSpTailB3, shSpTail3Exact, shTail_c0, shTail_c1, shTail_c2, shTail_c3, bernB3,
    shPhiA_c0, shPhiA_c1, shPhiA_c2, shPhiA_c3, shPhiB_c0, shPhiB_c1, shPhiB_c2, shPhiB_c3]
  ring

private def shSpTail3Low (s : ℝ) : ℝ :=
  (4245553217170718600731981283817186426804949 : ℝ) / 37500000000000000000000000000000000000000
    + (11675190063640244272685442981502750638414847 : ℝ)
    / 562500000000000000000000000000000000000000 * s - (19999738533705136389131089474982971 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 2 - (282728181962521161517834616886329 : ℝ)
    / 125000000000000000000000000000000 * s ^ 3 + (2066317816862221404185753 : ℝ)
    / 2500000000000000000000000 * s ^ 4 + (1403045042078158655559197 : ℝ)
    / 12500000000000000000000000 * s ^ 5 + (3632671517472619 : ℝ) / 375000000000000000 * s ^ 6
    + (87755318720207 : ℝ) / 125000000000000000 * s ^ 7

private theorem shSpTail3_low_le {s : ℝ} (hs : 0 ≤ s) : shSpTail3Low s ≤ shSpTail3Exact s := by
  have hlo := shGapLo_nonneg
  have hhi := shGapHi_nonneg
  have hd : shSpTail3Exact s - shSpTail3Low s =
      (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * shGapLo
      + (42451044005299564540800016877386717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (1555145113162004732084339 : ℝ) / 3750000000000000000000 * shGapLo * s ^ 2
      + (875525820910155482122747 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (521995098802807 : ℝ) / 75000000000000 * shGapLo * s ^ 4 + (102405336376243 : ℝ)
      / 375000000000000 * shGapLo * s ^ 5 + (40087 : ℝ) / 3750000 * shGapLo * s ^ 6 + (13031 : ℝ)
      / 26250000 * shGapLo * s ^ 7 := by
    unfold shSpTail3Exact shSpTail3Low shGapLo
    ring
  have hrem : 0 ≤
      (422329338556650394862503898923177 : ℝ) / 375000000000000000000000000000 * shGapLo
      + (42451044005299564540800016877386717 : ℝ) / 39375000000000000000000000000000 * shGapLo * s
      + (1555145113162004732084339 : ℝ) / 3750000000000000000000 * shGapLo * s ^ 2
      + (875525820910155482122747 : ℝ) / 11250000000000000000000 * shGapLo * s ^ 3
      + (521995098802807 : ℝ) / 75000000000000 * shGapLo * s ^ 4 + (102405336376243 : ℝ)
      / 375000000000000 * shGapLo * s ^ 5 + (40087 : ℝ) / 3750000 * shGapLo * s ^ 6 + (13031 : ℝ)
      / 26250000 * shGapLo * s ^ 7 := by
    positivity
  linarith

private theorem shSpTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ shSpTail3Low s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (16384 : ℝ) * shSpTail3Low s =
      (4245553217170718600731981283817186426804949 : ℝ) / 37500000000000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (492483848057486430167599806726815577368179033 : ℝ)
      / 562500000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 6
      + (1457555916666501130661976020158615971765515263 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 5
      + (409602317015926074332607360846321264075497809 : ℝ)
      / 112500000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 4
      + (90417906802658364725412823244836949143052399 : ℝ)
      / 37500000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 3
      + (74207864078459389369972244694872914149689951 : ℝ)
      / 112500000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 2
      + (108978725996328213463153322624500742136475973 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s)
      + (81421813569455267032803576280142278955733623 : ℝ)
      / 562500000000000000000000000000000000000000 * s ^ 7 := by
    unfold shSpTail3Low
    ring
  have hprod : 0 ≤ (16384 : ℝ) * shSpTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem shSpTail3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ shSpTail3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : shSpTail3Low s =
      (81421813569455267032803576280142278955733623 : ℝ)
      / 562500000000000000000000000000000000000000
      + (38414497415821554647205975944707934212804949 : ℝ)
      / 187500000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (178378131171611034219977048701293497 : ℝ) / 1125000000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (17854276926121045912176448949341013 : ℝ)
      / 375000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (17422210691796320026422541 : ℝ)
      / 2500000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (7257760965055209055559197 : ℝ)
      / 12500000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (11004118289970007 : ℝ)
      / 375000000000000000 * (s - (4 : ℝ)) ^ 6 + (87755318720207 : ℝ) / 125000000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold shSpTail3Low
    ring
  rw [key]
  positivity

private theorem shSpTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTail3Low s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact shSpTail3_iv0 hs h0
  exact shSpTail3_tail h0.le

private theorem shSpTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shSpTailB3 s := by
  rw [shSpTail3_eq]
  exact le_trans (shSpTail3_low_nonneg hs) (shSpTail3_low_le hs)

end SharpCases

/-! ## G. Exclusion theorems: `Δ_ε < 301 / 200`, `ν < 200 / 299` -/

section SharpExclusion

/-- Scalar lower bound `b_2(Δ, 0) ≥ 5253 / 5000` for every scalar `Δ ≥ 301 / 200`. -/
theorem casimir3d_b2_scalar_ge_5253_div_5000 {Δ : ℝ} (hΔ : (301 : ℝ) / 200 ≤ Δ) :
    (5253 : ℝ) / 5000 ≤ casimir3d_b2 Δ 0 := by
  rw [casimir3d_b2_scalar_exact (by linarith)]
  have hden : 0 < (Δ + 1) * (2 * Δ - 1) := by nlinarith
  rw [show (5253 : ℝ) / 5000 = 1 + 253 / 5000 by norm_num]
  have hq : (253 : ℝ) / 5000 ≤ (Δ - 1) ^ 2 / ((Δ + 1) * (2 * Δ - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    set s : ℝ := Δ - 301 / 200 with hs_def
    have hs : 0 ≤ s := by linarith
    have hΔs : Δ = 301 / 200 + s := by linarith
    rw [hΔs]
    nlinarith [sq_nonneg s]
  linarith

/-- Every unitary scalar block (`ℓ = 0`, `Δ ≥ 301 / 200`) has nonnegative pairing with the
re-optimised functional. -/
theorem ising3dDualAlpha7Sharp_scalar_nonneg {Δ : ℝ} (hΔ : (301 : ℝ) / 200 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Sharp j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Sharp
    (b2_lo := (5253 : ℝ) / 5000)
  · exact casimir3d_b2_scalar_ge_5253_div_5000 hΔ
  · rw [shRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (301 : ℝ) / 200 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (301 : ℝ) / 200 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((301 : ℝ) / 200 + s) * ((301 : ℝ) / 200 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hDs]
    exact shScPair_nonneg hs
  · intro t ht
    rw [shRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (301 : ℝ) / 200 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (701 : ℝ) / 200 + q := by linarith
    have hC2 : casimir3d Δ 0 = ((301 : ℝ) / 200 + s) * ((301 : ℝ) / 200 + s - 3) := by
      unfold casimir3d; have hDs : Δ = (301 : ℝ) / 200 + s := by linarith
      rw [hDs]; norm_num
    rw [hC2, hp]
    refine cubic_bernstein_nonneg
      (L := ((301 : ℝ) / 200) * ((301 : ℝ) / 200 - 3))
      (U := ((301 : ℝ) / 200 + q) * ((301 : ℝ) / 200 + q - 3))
      (by nlinarith) (by nlinarith) ?_ ?_ ?_ ?_
    · exact shScTail0_nonneg hq
    · exact shScTail1_nonneg hq
    · exact shScTail2_nonneg hq
    · exact shScTail3_nonneg hq

/-- Every unitary spinning block (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) has nonnegative pairing with the
re-optimised functional. -/
theorem ising3dDualAlpha7Sharp_spinning_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (_hev : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7Sharp j * B.crossingVec j := by
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7Sharp (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [shRadialBasisVec3D7_pair_eq]
    set m : ℝ := (ℓ : ℝ) - 2 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 3 + x := by linarith
    have hC2_lo : 6 + 3 * x + x ^ 2 ≤ casimir3d (3 + x) ℓ := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      rw [hℓm, hx_def]
      have hdiff : ((3 + (m + s)) * (3 + (m + s) - 3) + (2 + m) * (2 + m + 1)) -
          (6 + 3 * (m + s) + (m + s) ^ 2) = 5 * m + m ^ 2 := by ring
      have hnn : 0 ≤ 5 * m + m ^ 2 := by positivity
      linarith
    have hC2_hi : casimir3d (3 + x) ℓ ≤ 6 + 8 * x + 2 * x ^ 2 := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      rw [hℓm, hx_def]
      have hdiff : (6 + 8 * (m + s) + 2 * (m + s) ^ 2) -
          ((3 + (m + s)) * (3 + (m + s) - 3) + (2 + m) * (2 + m + 1)) =
          5 * s + 2 * m * s + s ^ 2 := by ring
      have hnn : 0 ≤ 5 * s + 2 * m * s + s ^ 2 := by positivity
      linarith
    rw [hDx]
    refine cubic_bernstein_nonneg (L := 6 + 3 * x + x ^ 2) (U := 6 + 8 * x + 2 * x ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact shSpPair0_nonneg hx
    · exact shSpPair1_nonneg hx
    · exact shSpPair2_nonneg hx
    · exact shSpPair3_nonneg hx
  · intro t ht
    rw [shRadialBasisVec3D7_tail_eq]
    set m : ℝ := (ℓ : ℝ) - 2 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 5 + q := by linarith
    have hC2_lo : (6 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      have hΔms : Δ = 3 + m + s := by linarith
      rw [hℓm, hΔms]
      have hdiff : ((3 + m + s) * (3 + m + s - 3) + (2 + m) * (2 + m + 1)) - 6 =
          8 * m + 3 * s + 2 * m ^ 2 + 2 * m * s + s ^ 2 := by ring
      have hnn : 0 ≤ 8 * m + 3 * s + 2 * m ^ 2 + 2 * m * s + s ^ 2 := by positivity
      linarith
    have hC2_hi : casimir3d Δ ℓ ≤ 6 + 8 * q + 2 * q ^ 2 := by
      unfold casimir3d
      have hℓm : (ℓ : ℝ) = 2 + m := by linarith
      have hΔms : Δ = 3 + m + s := by linarith
      rw [hℓm, hΔms, hq_def]
      have hdiff : (6 + 8 * (m + s + t) + 2 * (m + s + t) ^ 2) -
          ((3 + m + s) * (3 + m + s - 3) + (2 + m) * (2 + m + 1)) =
          5 * s + 8 * t + 2 * m * s + s ^ 2 + 4 * m * t + 4 * s * t + 2 * t ^ 2 := by ring
      have hnn : 0 ≤ 5 * s + 8 * t + 2 * m * s + s ^ 2 +
          4 * m * t + 4 * s * t + 2 * t ^ 2 := by positivity
      linarith
    rw [hp]
    refine cubic_bernstein_nonneg (L := (6 : ℝ)) (U := 6 + 8 * q + 2 * q ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact shSpTail0_nonneg hq
    · exact shSpTail1_nonneg hq
    · exact shSpTail2_nonneg hq
    · exact shSpTail3_nonneg hq

/-- **Headline re-optimised `Λ = 7` 3D Ising theorem (`Δ_ε < 1.505`, `ν < 0.6689`):**
every unitary 3D `SO(4, 1)` crossing-equation solution at `Δ_σ = 51815 / 100000` (all even spins,
infinite radial expansions, the hypotheses of `Unitary3DCrossingSolution7`) contains a scalar
primary `ε` with
* `Δ_ε < 301 / 200` (`1.505`)
* `ν = 1 / (3 - Δ_ε) < 200 / 299` (`≈ 0.66890`).

This tightens `bootstrap3d_ising_lambda7_gap_and_nu_bound` (`Δ_ε < 38 / 25`, `ν < 25 / 37`) under
the same hypotheses. -/
theorem bootstrap3d_ising_lambda7_sharp_gap_and_nu_bound
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (301 : ℝ) / 200 ∧
      1 / (3 - S.dim i) < (200 : ℝ) / 299 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt ising3dDualAlpha7Sharp
    ising3dDualAlpha7Sharp_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha7Sharp_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7Sharp_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

/-- The new bound is strictly below the previous `Λ = 7` bound `38 / 25`. -/
theorem lambda7_sharp_gap_lt_previous : (301 : ℝ) / 200 < 38 / 25 := by norm_num

end SharpExclusion

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
