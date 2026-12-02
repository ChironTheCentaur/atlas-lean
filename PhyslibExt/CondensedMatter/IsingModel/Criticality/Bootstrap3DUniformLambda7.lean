/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# Uniform `Δ_σ` Strip for the `Λ = 7` 3D Conformal Bootstrap

`Bootstrap3DHighOrder` proves the `Λ = 7` (10-component) 3D `SO(4, 1)` bootstrap bound
`Δ_ε < 38 / 25` at the single external dimension `Δ_σ = 51815 / 100000`. This module proves that
the **same** dual functional `ising3dDualAlpha7` excludes every scalar gap above `38 / 25`
**uniformly** for every external dimension in the strip

  `1 / 2 ≤ Δ_σ ≤ 5188 / 10000`,

which contains the free-field value `Δ_σ = 1 / 2` and the 3D Ising estimate
`Δ_σ = 0.5181489(10)` with room to spare. So the conclusion no longer depends on the precise
value of `Δ_σ`:

* **`Δ_ε < 38 / 25` (`1.52`)** and **`ν = 1 / (3 - Δ_ε) < 25 / 37`** for every unitary `Λ = 7`
  crossing solution with `Δ_σ ∈ [1 / 2, 5188 / 10000]`.

## Method

The crossing vector depends on `a = Δ_σ` only through the prefactor coefficients `crossingW`,
which are polynomials of degree at most `7` in `a`. Hence `α · V` is an exact polynomial in
`ℚ(√2)[a, C_2, p]`. The reductions of `Bootstrap3DHighOrder` (pair + tail split, cubic Bernstein
reduction in `C_2`, convex `C_2` endpoints) do not involve `a`, so they leave the same `13` test
polynomials, now in two variables `(a, s)`. Writing `a = 1 / 2 + (47 / 2500) v` with `v ∈ [0, 1]`,
each test polynomial is expanded exactly in the degree-`7` Bernstein basis
`C(7, k) v^k (1 - v)^(7 - k)` of `v`. Each of the `104` Bernstein coefficients is a univariate
degree-`7` polynomial in `s ≥ 0` with `ℚ(√2)` coefficients, certified nonnegative by subtracting
an explicit product of nonnegative factors and checking that every remaining coefficient is
nonnegative against twelve-digit rational bounds on `√2`. The identity block is handled the same
way. No grid in `a`, `Δ` or the spin is used anywhere.

## Scope note

As in `Bootstrap3DHighOrder`, every theorem is an exact consequence of the unitary 3D
`SO(4, 1)` radial-block crossing-equation hypotheses packaged in `Unitary3DCrossingSolution7`.
Nothing here derives conformal invariance or the scaling limit of the lattice `ℤ³` Ising model.
The strip is not claimed to be optimal: the same functional stops working near
`Δ_σ ≈ 0.519`, and a re-optimized functional could go further.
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

section UniformSqrtTwo

/-- Twelve-digit rational lower bound `141421356237 / 10¹¹ < √2`. -/
theorem sqrt_two_gt_141421356237 : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Twelve-digit rational upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem sqrt_two_lt_141421356238 : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Sign certificate for `A + B √2` with `B ≥ 0`, checked against the lower bound of `√2`. -/
theorem qsqrt2_nonneg_of_nonneg {A B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ A + B * ((141421356237 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonneg_left sqrt_two_gt_141421356237.le hB
  linarith

/-- Sign certificate for `A + B √2` with `B ≤ 0`, checked against the upper bound of `√2`. -/
theorem qsqrt2_nonneg_of_nonpos {A B : ℝ} (hB : B ≤ 0)
    (h : 0 ≤ A + B * ((141421356238 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonpos_left sqrt_two_lt_141421356238.le hB
  linarith

end UniformSqrtTwo

/-! ## B. `Δ_σ`-independent transverse radial derivatives

The transverse slices `G₂, G₄, G₆` of the radial basis function do not depend on the external
dimension. The private helpers of `Bootstrap3DHighOrder` are restated here verbatim. -/

section UniformRadial

private def g2Ru_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def g2Ru_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def g2Ru_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def g2Ru_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def g2Ru_4 (C2 p : ℝ) : ℝ :=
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

private def g2Ru_5 (C2 p : ℝ) : ℝ :=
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

private lemma uCas3d_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff g2Ru_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff g2Ru_0 g2Ru_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff g2Ru_0 g2Ru_1 g2Ru_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff g2Ru_0 g2Ru_1 g2Ru_2 g2Ru_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff g2Ru_1 g2Ru_2 g2Ru_3 g2Ru_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = g2Ru_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff g2Ru_2 g2Ru_3 g2Ru_4 g2Ru_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def g4Ru_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def g4Ru_1 (C2 p : ℝ) : ℝ :=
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

private def g4Ru_2 (C2 p : ℝ) : ℝ :=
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

private def g4Ru_3 (C2 p : ℝ) : ℝ :=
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

private lemma uCas3d_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := uCas3d_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff g2Ru_0 g2Ru_1 g2Ru_2 g4Ru_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff g2Ru_0 g2Ru_1 g2Ru_2 g2Ru_3 g4Ru_0 g4Ru_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff g2Ru_1 g2Ru_2 g2Ru_3 g2Ru_4 g4Ru_0 g4Ru_1 g4Ru_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = g4Ru_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff g2Ru_2 g2Ru_3 g2Ru_4 g2Ru_5 g4Ru_0 g4Ru_1 g4Ru_2 g4Ru_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def g6Ru_0 (C2 p : ℝ) : ℝ :=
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

private def g6Ru_1 (C2 p : ℝ) : ℝ :=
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

private lemma uCas3d_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = g6Ru_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = g6Ru_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := uCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := uCas3d_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = g6Ru_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold g2Ru_1 g2Ru_2 g4Ru_0 g4Ru_1 g4Ru_2 g6Ru_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = g6Ru_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold g2Ru_2 g2Ru_3 g4Ru_0 g4Ru_1 g4Ru_2 g4Ru_3 g6Ru_0 g6Ru_1; ring
  exact ⟨h0, h1⟩

end UniformRadial

/-! ## C. Exact `ℚ(√2)[Δ_σ, C_2, p]` form of the `Λ = 7` radial basis vector -/

section UniformBasis

/-- `A`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_0 (a _C2 _p : ℝ) : ℝ :=
  (-4 : ℝ) * a

/-- `B`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_0 (_a _C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

/-- `A`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_1 (a _C2 p : ℝ) : ℝ :=
  (-4 : ℝ) * p ^ 2 - (16 : ℝ) / 3 * a - (16 : ℝ) * a * p ^ 2 + (16 : ℝ) * a ^ 2
    - (32 : ℝ) / 3 * a ^ 3

/-- `B`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_1 (a _C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 3 * p + (8 : ℝ) / 3 * p ^ 3 - (4 : ℝ) * a * p + (16 : ℝ) * a ^ 2 * p

/-- `A`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_2 (a _C2 p : ℝ) : ℝ :=
  (-41 : ℝ) / 3 * p ^ 2 - (16 : ℝ) / 3 * p ^ 4 - (64 : ℝ) / 5 * a - (140 : ℝ) / 3 * a * p ^ 2
    - (32 : ℝ) / 3 * a * p ^ 4 + (160 : ℝ) / 3 * a ^ 2 + (32 : ℝ) * a ^ 2 * p ^ 2
    - (224 : ℝ) / 3 * a ^ 3 - (128 : ℝ) / 3 * a ^ 3 * p ^ 2 + (128 : ℝ) / 3 * a ^ 4
    - (128 : ℝ) / 15 * a ^ 5

/-- `B`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_2 (a _C2 p : ℝ) : ℝ :=
  (107 : ℝ) / 20 * p + (34 : ℝ) / 3 * p ^ 3 + (16 : ℝ) / 15 * p ^ 5 - (11 : ℝ) * a * p
    + (16 : ℝ) / 3 * a * p ^ 3 + (184 : ℝ) / 3 * a ^ 2 * p + (64 : ℝ) / 3 * a ^ 2 * p ^ 3
    - (160 : ℝ) / 3 * a ^ 3 * p + (64 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_3 (a _C2 p : ℝ) : ℝ :=
  (-1391 : ℝ) / 30 * p ^ 2 - (32 : ℝ) * p ^ 4 - (32 : ℝ) / 15 * p ^ 6 - (256 : ℝ) / 7 * a
    - (6526 : ℝ) / 45 * a * p ^ 2 - (176 : ℝ) / 3 * a * p ^ 4 - (128 : ℝ) / 45 * a * p ^ 6
    + (896 : ℝ) / 5 * a ^ 2 + (152 : ℝ) * a ^ 2 * p ^ 2 - (14848 : ℝ) / 45 * a ^ 3
    - (2528 : ℝ) / 9 * a ^ 3 * p ^ 2 - (256 : ℝ) / 9 * a ^ 3 * p ^ 4 + (896 : ℝ) / 3 * a ^ 4
    + (128 : ℝ) * a ^ 4 * p ^ 2 - (1280 : ℝ) / 9 * a ^ 5 - (512 : ℝ) / 15 * a ^ 5 * p ^ 2
    + (512 : ℝ) / 15 * a ^ 6 - (1024 : ℝ) / 315 * a ^ 7

/-- `B`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_3 (a _C2 p : ℝ) : ℝ :=
  (835 : ℝ) / 56 * p + (1963 : ℝ) / 45 * p ^ 3 + (80 : ℝ) / 9 * p ^ 5 + (64 : ℝ) / 315 * p ^ 7
    - (983 : ℝ) / 30 * a * p + (88 : ℝ) / 3 * a * p ^ 3 + (32 : ℝ) / 5 * a * p ^ 5
    + (9754 : ℝ) / 45 * a ^ 2 * p + (944 : ℝ) / 9 * a ^ 2 * p ^ 3 + (128 : ℝ) / 15 * a ^ 2 * p ^ 5
    - (296 : ℝ) * a ^ 3 * p - (128 : ℝ) / 3 * a ^ 3 * p ^ 3 + (224 : ℝ) * a ^ 4 * p
    + (256 : ℝ) / 9 * a ^ 4 * p ^ 3 - (384 : ℝ) / 5 * a ^ 5 * p + (512 : ℝ) / 45 * a ^ 6 * p

/-- `A`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_4 (a C2 p : ℝ) : ℝ :=
  (18 : ℝ) * p ^ 2 - (4 : ℝ) * C2 - (16 : ℝ) * a + (8 : ℝ) * a * p ^ 2 - (8 : ℝ) * a * C2
    + (16 : ℝ) * a ^ 2

/-- `B`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_4 (a C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * p - (4 : ℝ) * p ^ 3 + (4 : ℝ) * C2 * p - (22 : ℝ) * a * p

/-- `A`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_5 (a C2 p : ℝ) : ℝ :=
  (427 : ℝ) / 3 * p ^ 2 + (128 : ℝ) / 3 * p ^ 4 - (32 : ℝ) * C2 - (24 : ℝ) * C2 * p ^ 2
    - (128 : ℝ) * a - (28 : ℝ) / 3 * a * p ^ 2 + (32 : ℝ) * a * p ^ 4 - (176 : ℝ) / 3 * a * C2
    - (32 : ℝ) * a * C2 * p ^ 2 + (832 : ℝ) / 3 * a ^ 2 + (176 : ℝ) * a ^ 2 * p ^ 2
    - (192 : ℝ) * a ^ 3 + (64 : ℝ) / 3 * a ^ 3 * p ^ 2 - (64 : ℝ) / 3 * a ^ 3 * C2
    + (128 : ℝ) / 3 * a ^ 4

/-- `B`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_5 (a C2 p : ℝ) : ℝ :=
  (-29 : ℝ) / 4 * p - (170 : ℝ) / 3 * p ^ 3 - (16 : ℝ) / 3 * p ^ 5 + (122 : ℝ) / 3 * C2 * p
    + (16 : ℝ) / 3 * C2 * p ^ 3 - (199 : ℝ) * a * p - (272 : ℝ) / 3 * a * p ^ 3
    + (24 : ℝ) * a * C2 * p + (196 : ℝ) * a ^ 2 * p - (32 : ℝ) * a ^ 2 * p ^ 3
    + (32 : ℝ) * a ^ 2 * C2 * p - (304 : ℝ) / 3 * a ^ 3 * p

/-- `A`-part of component `6` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_6 (a C2 p : ℝ) : ℝ :=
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
def uBasisB_6 (a C2 p : ℝ) : ℝ :=
  (-879 : ℝ) / 16 * p - (13681 : ℝ) / 30 * p ^ 3 - (304 : ℝ) / 3 * p ^ 5 - (32 : ℝ) / 15 * p ^ 7
    + (8431 : ℝ) / 30 * C2 * p + (244 : ℝ) / 3 * C2 * p ^ 3 + (32 : ℝ) / 15 * C2 * p ^ 5
    - (25009 : ℝ) / 20 * a * p - (2636 : ℝ) / 3 * a * p ^ 3 - (1424 : ℝ) / 15 * a * p ^ 5
    + (234 : ℝ) * a * C2 * p + (160 : ℝ) / 3 * a * C2 * p ^ 3 + (2002 : ℝ) * a ^ 2 * p
    - (112 : ℝ) / 3 * a ^ 2 * p ^ 3 - (128 : ℝ) / 3 * a ^ 2 * p ^ 5 + (848 : ℝ) / 3 * a ^ 2 * C2 * p
    + (128 : ℝ) / 3 * a ^ 2 * C2 * p ^ 3 - (5672 : ℝ) / 3 * a ^ 3 * p
    - (640 : ℝ) / 3 * a ^ 3 * p ^ 3 - (64 : ℝ) / 3 * a ^ 3 * C2 * p + (2096 : ℝ) / 3 * a ^ 4 * p
    - (128 : ℝ) / 3 * a ^ 4 * p ^ 3 + (128 : ℝ) / 3 * a ^ 4 * C2 * p - (576 : ℝ) / 5 * a ^ 5 * p

/-- `A`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_7 (a C2 p : ℝ) : ℝ :=
  (643 : ℝ) / 8 * p ^ 2 - (14 : ℝ) * p ^ 4 - (19 : ℝ) * C2 + (18 : ℝ) * C2 * p ^ 2
    - (4 : ℝ) * C2 ^ 2 - (64 : ℝ) * a - (55 : ℝ) / 2 * a * p ^ 2 - (4 : ℝ) * a * p ^ 4
    - (34 : ℝ) * a * C2 + (8 : ℝ) * a * C2 * p ^ 2 - (4 : ℝ) * a * C2 ^ 2 + (96 : ℝ) * a ^ 2
    - (32 : ℝ) * a ^ 2 * p ^ 2 + (32 : ℝ) * a ^ 2 * C2 - (32 : ℝ) * a ^ 3

/-- `B`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisB_7 (a C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * p - (31 : ℝ) / 4 * p ^ 3 + (2 : ℝ) * p ^ 5 + (21 : ℝ) / 2 * C2 * p
    - (4 : ℝ) * C2 * p ^ 3 + (2 : ℝ) * C2 ^ 2 * p - (821 : ℝ) / 8 * a * p + (26 : ℝ) * a * p ^ 3
    - (26 : ℝ) * a * C2 * p + (72 : ℝ) * a ^ 2 * p

/-- `A`-part of component `8` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_8 (a C2 p : ℝ) : ℝ :=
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
def uBasisB_8 (a C2 p : ℝ) : ℝ :=
  (-12819 : ℝ) / 64 * p - (12127 : ℝ) / 24 * p ^ 3 + (42 : ℝ) * p ^ 5 + (8 : ℝ) / 3 * p ^ 7
    + (1345 : ℝ) / 4 * C2 * p - (254 : ℝ) / 3 * C2 * p ^ 3 - (16 : ℝ) / 3 * C2 * p ^ 5
    + (139 : ℝ) / 3 * C2 ^ 2 * p + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3 - (107603 : ℝ) / 48 * a * p
    - (1201 : ℝ) / 3 * a * p ^ 3 + (268 : ℝ) / 3 * a * p ^ 5 - (147 : ℝ) * a * C2 * p
    - (352 : ℝ) / 3 * a * C2 * p ^ 3 + (28 : ℝ) * a * C2 ^ 2 * p + (30097 : ℝ) / 12 * a ^ 2 * p
    - (50 : ℝ) / 3 * a ^ 2 * p ^ 3 + (16 : ℝ) * a ^ 2 * p ^ 5 + (284 : ℝ) * a ^ 2 * C2 * p
    - (32 : ℝ) * a ^ 2 * C2 * p ^ 3 + (16 : ℝ) * a ^ 2 * C2 ^ 2 * p - (1415 : ℝ) * a ^ 3 * p
    + (464 : ℝ) / 3 * a ^ 3 * p ^ 3 - (464 : ℝ) / 3 * a ^ 3 * C2 * p + (832 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `9` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def uBasisA_9 (a C2 p : ℝ) : ℝ :=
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
def uBasisB_9 (a C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * p + (107 : ℝ) / 16 * p ^ 3 + (118 : ℝ) / 9 * p ^ 5 - (4 : ℝ) / 9 * p ^ 7
    + (2549 : ℝ) / 144 * C2 * p - (445 : ℝ) / 18 * C2 * p ^ 3 + (4 : ℝ) / 3 * C2 * p ^ 5
    + (209 : ℝ) / 18 * C2 ^ 2 * p - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3 + (4 : ℝ) / 9 * C2 ^ 3 * p
    - (14603 : ℝ) / 32 * a * p + (911 : ℝ) / 6 * a * p ^ 3 - (10 : ℝ) * a * p ^ 5
    - (639 : ℝ) / 4 * a * C2 * p + (20 : ℝ) * a * C2 * p ^ 3 - (10 : ℝ) * a * C2 ^ 2 * p
    + (1053 : ℝ) / 2 * a ^ 2 * p - (72 : ℝ) * a ^ 2 * p ^ 3 + (72 : ℝ) * a ^ 2 * C2 * p
    - (400 : ℝ) / 3 * a ^ 3 * p

theorem uRadialBasisVec3D7_eq_0 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 0 =
      uBasisA_0 a C2 p + uBasisB_0 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    uBasisA_0,
    uBasisB_0]
  ring

theorem uRadialBasisVec3D7_eq_1 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 1 =
      uBasisA_1 a C2 p + uBasisB_1 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    uBasisA_1,
    uBasisB_1]
  ring

theorem uRadialBasisVec3D7_eq_2 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 2 =
      uBasisA_2 a C2 p + uBasisB_2 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    uBasisA_2,
    uBasisB_2]
  ring

theorem uRadialBasisVec3D7_eq_3 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 3 =
      uBasisA_3 a C2 p + uBasisB_3 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    uBasisA_3,
    uBasisB_3]
  ring

theorem uRadialBasisVec3D7_eq_4 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 4 =
      uBasisA_4 a C2 p + uBasisB_4 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := uCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff uBasisA_4 uBasisB_4 g2Ru_0 g2Ru_1
  ring

theorem uRadialBasisVec3D7_eq_5 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 5 =
      uBasisA_5 a C2 p + uBasisB_5 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := uCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff uBasisA_5 uBasisB_5 g2Ru_0 g2Ru_1 g2Ru_2 g2Ru_3
  ring

theorem uRadialBasisVec3D7_eq_6 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 6 =
      uBasisA_6 a C2 p + uBasisB_6 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := uCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff uBasisA_6 uBasisB_6 g2Ru_0 g2Ru_1 g2Ru_2 g2Ru_3 g2Ru_4 g2Ru_5
  ring

theorem uRadialBasisVec3D7_eq_7 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 7 =
      uBasisA_7 a C2 p + uBasisB_7 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := uCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := uCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff uBasisA_7 uBasisB_7 g2Ru_0 g2Ru_1 g4Ru_0 g4Ru_1
  ring

theorem uRadialBasisVec3D7_eq_8 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 8 =
      uBasisA_8 a C2 p + uBasisB_8 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := uCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := uCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff uBasisA_8 uBasisB_8 g2Ru_0 g2Ru_1 g2Ru_2 g2Ru_3
    g4Ru_0 g4Ru_1 g4Ru_2 g4Ru_3
  ring

theorem uRadialBasisVec3D7_eq_9 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 9 =
      uBasisA_9 a C2 p + uBasisB_9 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := uCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := uCas3d_G4_radial C2 p
  obtain ⟨g60, g61⟩ := uCas3d_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff uBasisA_9 uBasisB_9 g2Ru_0 g2Ru_1 g4Ru_0 g4Ru_1 g6Ru_0 g6Ru_1
  ring

end UniformBasis

/-! ## D. The `Λ = 7` functional as an exact polynomial in `Δ_σ` -/

section UniformPhi

/-- Exact `C_2^0` coefficient of `uPhiA` as a polynomial in `(Δ_σ, p)`. -/
def uPhiA_c0 (a p : ℝ) : ℝ :=
  (-483694769 : ℝ) / 48000000 * p ^ 2 + (310631 : ℝ) / 200000 * p ^ 4 - (87619 : ℝ) / 750000 * p ^ 6
    + (16908 : ℝ) / 21875 * a - (355932041 : ℝ) / 36000000 * a * p ^ 2
    + (608381 : ℝ) / 900000 * a * p ^ 4 - (5319 : ℝ) / 62500 * a * p ^ 6
    + (83632 : ℝ) / 46875 * a ^ 2 + (1192859 : ℝ) / 300000 * a ^ 2 * p ^ 2
    - (4583 : ℝ) / 6250 * a ^ 2 * p ^ 4 - (839324 : ℝ) / 140625 * a ^ 3
    + (458197 : ℝ) / 225000 * a ^ 3 * p ^ 2 - (12317 : ℝ) / 28125 * a ^ 3 * p ^ 4
    - (5308 : ℝ) / 9375 * a ^ 4 + (6572 : ℝ) / 9375 * a ^ 4 * p ^ 2 - (7624 : ℝ) / 28125 * a ^ 5
    - (688 : ℝ) / 1875 * a ^ 5 * p ^ 2 + (13168 : ℝ) / 46875 * a ^ 6 - (31712 : ℝ) / 984375 * a ^ 7

/-- Exact `C_2^0` coefficient of `uPhiB` as a polynomial in `(Δ_σ, p)`. -/
def uPhiB_c0 (a p : ℝ) : ℝ :=
  (926065111 : ℝ) / 268800000 * p + (27805379 : ℝ) / 14400000 * p ^ 3 - (2227 : ℝ) / 45000 * p ^ 5
    + (1713 : ℝ) / 175000 * p ^ 7 + (5213293 : ℝ) / 640000 * a * p
    - (393997 : ℝ) / 120000 * a * p ^ 3 + (264089 : ℝ) / 750000 * a * p ^ 5
    + (143306791 : ℝ) / 18000000 * a ^ 2 * p - (614753 : ℝ) / 450000 * a ^ 2 * p ^ 3
    + (16433 : ℝ) / 93750 * a ^ 2 * p ^ 5 + (3031 : ℝ) / 100000 * a ^ 3 * p
    + (2243 : ℝ) / 18750 * a ^ 3 * p ^ 3 - (2719 : ℝ) / 9375 * a ^ 4 * p
    + (9944 : ℝ) / 28125 * a ^ 4 * p ^ 3 - (8868 : ℝ) / 15625 * a ^ 5 * p
    + (15856 : ℝ) / 140625 * a ^ 6 * p

/-- Exact `C_2^1` coefficient of `uPhiA` as a polynomial in `(Δ_σ, p)`. -/
def uPhiA_c1 (a p : ℝ) : ℝ :=
  (191383 : ℝ) / 100000 - (1469533 : ℝ) / 1200000 * p ^ 2 + (4411 : ℝ) / 37500 * p ^ 4
    + (8566123 : ℝ) / 2250000 * a - (644899 : ℝ) / 900000 * a * p ^ 2
    + (3001 : ℝ) / 37500 * a * p ^ 4 - (10577 : ℝ) / 7500 * a ^ 2 + (583 : ℝ) / 1250 * a ^ 2 * p ^ 2
    - (9827 : ℝ) / 18750 * a ^ 3 + (1582 : ℝ) / 9375 * a ^ 3 * p ^ 2 + (56 : ℝ) / 1875 * a ^ 4
    + (448 : ℝ) / 15625 * a ^ 5

/-- Exact `C_2^1` coefficient of `uPhiB` as a polynomial in `(Δ_σ, p)`. -/
def uPhiB_c1 (a p : ℝ) : ℝ :=
  (-97592497 : ℝ) / 72000000 * p + (270517 : ℝ) / 1800000 * p ^ 3 - (1623 : ℝ) / 125000 * p ^ 5
    + (653591 : ℝ) / 400000 * a * p - (20627 : ℝ) / 75000 * a * p ^ 3
    + (3227 : ℝ) / 5000 * a ^ 2 * p - (343 : ℝ) / 3125 * a ^ 2 * p ^ 3
    - (2779 : ℝ) / 18750 * a ^ 3 * p - (224 : ℝ) / 3125 * a ^ 4 * p

/-- Exact `C_2^2` coefficient of `uPhiA` as a polynomial in `(Δ_σ, p)`. -/
def uPhiA_c2 (a p : ℝ) : ℝ :=
  (3079 : ℝ) / 18750 - (1877 : ℝ) / 50000 * p ^ 2 + (5959 : ℝ) / 45000 * a
    - (943 : ℝ) / 37500 * a * p ^ 2 - (174 : ℝ) / 3125 * a ^ 2 - (119 : ℝ) / 9375 * a ^ 3

/-- Exact `C_2^2` coefficient of `uPhiB` as a polynomial in `(Δ_σ, p)`. -/
def uPhiB_c2 (a p : ℝ) : ℝ :=
  (-20899 : ℝ) / 360000 * p + (467 : ℝ) / 75000 * p ^ 3 + (2811 : ℝ) / 50000 * a * p
    + (119 : ℝ) / 6250 * a ^ 2 * p

/-- Exact `C_2^3` coefficient of `uPhiA` as a polynomial in `(Δ_σ, p)`. -/
def uPhiA_c3 (a _p : ℝ) : ℝ :=
  (229 : ℝ) / 75000 + (229 : ℝ) / 112500 * a

/-- Exact `C_2^3` coefficient of `uPhiB` as a polynomial in `(Δ_σ, p)`. -/
def uPhiB_c3 (_a p : ℝ) : ℝ :=
  (-229 : ℝ) / 225000 * p

/-- Rational part `A(Δ_σ, C_2, p)` of `ising3dDualAlpha7 · radialBasisVec3D7 = A + B √2`. -/
def uPhiA (a C2 p : ℝ) : ℝ :=
  uPhiA_c0 a p + uPhiA_c1 a p * C2 + uPhiA_c2 a p * C2 ^ 2 + uPhiA_c3 a p * C2 ^ 3

/-- `√2` part `B(Δ_σ, C_2, p)` of `ising3dDualAlpha7 · radialBasisVec3D7 = A + B √2`. -/
def uPhiB (a C2 p : ℝ) : ℝ :=
  uPhiB_c0 a p + uPhiB_c1 a p * C2 + uPhiB_c2 a p * C2 ^ 2 + uPhiB_c3 a p * C2 ^ 3

private lemma uSum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7 · radialBasisVec3D7 a` for every `a`. -/
theorem uRadialBasisVec3D7_dot_eq (a C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 a C2 p j) =
      uPhiA a C2 p + uPhiB a C2 p * Real.sqrt 2 := by
  rw [uSum_fin10]
  rw [uRadialBasisVec3D7_eq_0, uRadialBasisVec3D7_eq_1, uRadialBasisVec3D7_eq_2,
    uRadialBasisVec3D7_eq_3, uRadialBasisVec3D7_eq_4, uRadialBasisVec3D7_eq_5,
    uRadialBasisVec3D7_eq_6, uRadialBasisVec3D7_eq_7, uRadialBasisVec3D7_eq_8,
    uRadialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7, uPhiA, uPhiB,
    uPhiA_c0, uPhiA_c1, uPhiA_c2, uPhiA_c3, uPhiB_c0, uPhiB_c1, uPhiB_c2, uPhiB_c3,
    uBasisA_0, uBasisA_1, uBasisA_2, uBasisA_3, uBasisA_4,
    uBasisA_5, uBasisA_6, uBasisA_7, uBasisA_8, uBasisA_9,
    uBasisB_0, uBasisB_1, uBasisB_2, uBasisB_3, uBasisB_4,
    uBasisB_5, uBasisB_6, uBasisB_7, uBasisB_8, uBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def uPair_c0 (a D b2_lo : ℝ) : ℝ :=
  (uPhiA_c0 a D + b2_lo * (17 * uPhiA_c0 a (D + 2) - 24 * uPhiB_c0 a (D + 2))) +
  (uPhiB_c0 a D + b2_lo * (17 * uPhiB_c0 a (D + 2) - 12 * uPhiA_c0 a (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def uPair_c1 (a D b2_lo : ℝ) : ℝ :=
  (uPhiA_c1 a D + b2_lo * (17 * uPhiA_c1 a (D + 2) - 24 * uPhiB_c1 a (D + 2))) +
  (uPhiB_c1 a D + b2_lo * (17 * uPhiB_c1 a (D + 2) - 12 * uPhiA_c1 a (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def uPair_c2 (a D b2_lo : ℝ) : ℝ :=
  (uPhiA_c2 a D + b2_lo * (17 * uPhiA_c2 a (D + 2) - 24 * uPhiB_c2 a (D + 2))) +
  (uPhiB_c2 a D + b2_lo * (17 * uPhiB_c2 a (D + 2) - 12 * uPhiA_c2 a (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def uPair_c3 (a D b2_lo : ℝ) : ℝ :=
  (uPhiA_c3 a D + b2_lo * (17 * uPhiA_c3 a (D + 2) - 24 * uPhiB_c3 a (D + 2))) +
  (uPhiB_c3 a D + b2_lo * (17 * uPhiB_c3 a (D + 2) - 12 * uPhiA_c3 a (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem uRadialBasisVec3D7_pair_eq (a C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 a C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 a C2 (D + 2) j) =
    uPair_c0 a D b2_lo + uPair_c1 a D b2_lo * C2 +
      uPair_c2 a D b2_lo * C2 ^ 2 + uPair_c3 a D b2_lo * C2 ^ 3 := by
  rw [uRadialBasisVec3D7_dot_eq, uRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold uPhiA uPhiB uPair_c0 uPair_c1 uPair_c2 uPair_c3
  linear_combination
    -12 * b2_lo * (uPhiB_c0 a (D + 2) + uPhiB_c1 a (D + 2) * C2 +
      uPhiB_c2 a (D + 2) * C2 ^ 2 + uPhiB_c3 a (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def uTail_c0 (a p : ℝ) : ℝ := uPhiA_c0 a p + uPhiB_c0 a p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def uTail_c1 (a p : ℝ) : ℝ := uPhiA_c1 a p + uPhiB_c1 a p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def uTail_c2 (a p : ℝ) : ℝ := uPhiA_c2 a p + uPhiB_c2 a p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def uTail_c3 (a p : ℝ) : ℝ := uPhiA_c3 a p + uPhiB_c3 a p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem uRadialBasisVec3D7_tail_eq (a C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * radialBasisVec3D7 a C2 p j) =
      uTail_c0 a p + uTail_c1 a p * C2 + uTail_c2 a p * C2 ^ 2 + uTail_c3 a p * C2 ^ 3 := by
  rw [uRadialBasisVec3D7_dot_eq]
  unfold uPhiA uPhiB uTail_c0 uTail_c1 uTail_c2 uTail_c3
  ring

end UniformPhi

/-! ## E. The strip and the identity block -/

section UniformIdentity

/-- Lower end of the certified external-dimension strip: the free-field value `Δ_σ = 1 / 2`. -/
def uniformStripLo : ℝ := 1 / 2

/-- Upper end of the certified external-dimension strip, `Δ_σ = 5188 / 10000`. -/
def uniformStripHi : ℝ := 5188 / 10000

/-- **Degree-`7` Bernstein nonnegativity on `[0, 1]`:** nonnegative Bernstein coefficients give
a nonnegative polynomial on `v ∈ [0, 1]`. -/
theorem bernstein7_nonneg {v b0 b1 b2 b3 b4 b5 b6 b7 : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4) (h5 : 0 ≤ b5)
    (h6 : 0 ≤ b6) (h7 : 0 ≤ b7) :
    0 ≤ (1 - v) ^ 7 * b0 + 7 * v * (1 - v) ^ 6 * b1 + 21 * v ^ 2 * (1 - v) ^ 5 * b2 +
      35 * v ^ 3 * (1 - v) ^ 4 * b3 + 35 * v ^ 4 * (1 - v) ^ 3 * b4 +
      21 * v ^ 5 * (1 - v) ^ 2 * b5 + 7 * v ^ 6 * (1 - v) * b6 + v ^ 7 * b7 := by
  have hw : 0 ≤ 1 - v := by linarith
  positivity

/-- Every `a` in the strip is `1 / 2 + (47 / 2500) v` for some `v ∈ [0, 1]`. -/
theorem uniformStrip_param {a : ℝ} (ha0 : uniformStripLo ≤ a) (ha1 : a ≤ uniformStripHi) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ a = 1 / 2 + 47 / 2500 * v := by
  unfold uniformStripLo at ha0
  unfold uniformStripHi at ha1
  refine ⟨(a - 1 / 2) * (2500 / 47), ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · ring

/-- Exact value of `ising3dDualAlpha7 · identity3dCrossingVec7 a`, a degree-`7` polynomial. -/
def uIdentityVal (a : ℝ) : ℝ :=
  (16908 : ℝ) / 21875 * a + (83632 : ℝ) / 46875 * a ^ 2 - (839324 : ℝ) / 140625 * a ^ 3
    - (5308 : ℝ) / 9375 * a ^ 4 - (7624 : ℝ) / 28125 * a ^ 5 + (13168 : ℝ) / 46875 * a ^ 6
    - (31712 : ℝ) / 984375 * a ^ 7

theorem uIdentity_eq (a : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7 j * identity3dCrossingVec7 a j) = uIdentityVal a := by
  have hid_eq : identity3dCrossingVec7 a = radialBasisVec3D7 a 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, uRadialBasisVec3D7_dot_eq]
  unfold uPhiA uPhiB uPhiA_c0 uPhiA_c1 uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3
    uIdentityVal
  ring

/-- Bernstein form of `uIdentityVal - 1 / 1000` on the strip. -/
private theorem uIdentity_bern (v : ℝ) :
    uIdentityVal (1 / 2 + 47 / 2500 * v) - 1 / 1000 = (1 - v) ^ 7 * (1143 : ℝ) / 25000
      + 7 * v * (1 - v) ^ 6 * (456038417 : ℝ) / 11484375000
      + 21 * v ^ 2 * (1 - v) ^ 5 * (2168115574123 : ℝ) / 64599609375000
      + 35 * v ^ 3 * (1 - v) ^ 4 * (2447367954890891 : ℝ) / 89721679687500000
      + 35 * v ^ 4 * (1 - v) ^ 3 * (15591393875216121 : ℝ) / 747680664062500000
      + 21 * v ^ 5 * (1 - v) ^ 2 * (450684709725140524903 : ℝ) / 31542778015136718750000
      + 7 * v ^ 6 * (1 - v) * (132849018717389139663139 : ℝ) / 17523765563964843750000000
      + v ^ 7 * (217777430730905270613709 : ℝ) / 298023223876953125000000000
      := by
  unfold uIdentityVal
  ring

/-- **Uniform identity positivity:** `ising3dDualAlpha7 · identity3dCrossingVec7 a > 1 / 1000`
for every `a` in the strip. -/
theorem uniform_identity_pos {a : ℝ} (ha0 : uniformStripLo ≤ a) (ha1 : a ≤ uniformStripHi) :
    0 < ∑ j : Fin 10, ising3dDualAlpha7 j * identity3dCrossingVec7 a j := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [uIdentity_eq]
  have h := uIdentity_bern v
  have hw : 0 ≤ 1 - v := by linarith
  have hsum : 0 ≤ uIdentityVal (1 / 2 + 47 / 2500 * v) - 1 / 1000 := by
    rw [h]
    positivity
  linarith

end UniformIdentity

/-! ## F. The `13` test polynomials with a free external dimension

These mirror the private test polynomials of `Bootstrap3DHighOrder` with `Δ_σ` left free. -/

section UniformCases

private def uScPairVal (a s : ℝ) : ℝ :=
  let D := (38 : ℝ) / 25 + s
  let C2 := D * (D - 3)
  uPair_c0 a D ((21 : ℝ) / 20) + uPair_c1 a D ((21 : ℝ) / 20) * C2 +
    uPair_c2 a D ((21 : ℝ) / 20) * C2 ^ 2 + uPair_c3 a D ((21 : ℝ) / 20) * C2 ^ 3

private def uScTailB (k : Fin 4) (a q : ℝ) : ℝ :=
  let p := (88 : ℝ) / 25 + q
  let L := ((38 : ℝ) / 25) * ((38 : ℝ) / 25 - 3)
  let U := ((38 : ℝ) / 25 + q) * ((38 : ℝ) / 25 + q - 3)
  match k with
  | ⟨0, _⟩ => bernB0 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L
  | ⟨1, _⟩ => bernB1 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U
  | ⟨2, _⟩ => bernB2 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U
  | ⟨3, _⟩ => bernB3 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U

private def uSpPairB (k : Fin 4) (a x : ℝ) : ℝ :=
  let D := 3 + x
  let L := 6 + 3 * x + x ^ 2
  let U := 6 + 8 * x + 2 * x ^ 2
  match k with
  | ⟨0, _⟩ => bernB0 (uPair_c0 a D 1) (uPair_c1 a D 1) (uPair_c2 a D 1) (uPair_c3 a D 1) L
  | ⟨1, _⟩ => bernB1 (uPair_c0 a D 1) (uPair_c1 a D 1) (uPair_c2 a D 1) (uPair_c3 a D 1) L U
  | ⟨2, _⟩ => bernB2 (uPair_c0 a D 1) (uPair_c1 a D 1) (uPair_c2 a D 1) (uPair_c3 a D 1) L U
  | ⟨3, _⟩ => bernB3 (uPair_c0 a D 1) (uPair_c1 a D 1) (uPair_c2 a D 1) (uPair_c3 a D 1) L U

private def uSpTailB (k : Fin 4) (a q : ℝ) : ℝ :=
  let p := 5 + q
  let L := (6 : ℝ)
  let U := 6 + 8 * q + 2 * q ^ 2
  match k with
  | ⟨0, _⟩ => bernB0 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L
  | ⟨1, _⟩ => bernB1 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U
  | ⟨2, _⟩ => bernB2 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U
  | ⟨3, _⟩ => bernB3 (uTail_c0 a p) (uTail_c1 a p) (uTail_c2 a p) (uTail_c3 a p) L U

/-! ### Test polynomial `scPair` -/

private def uBeta_scPair_0 (s : ℝ) : ℝ :=
  ((-5332223849819281064401 : ℝ) / 549316406250000000 + (30164120972312323830379 : ℝ) /
    4394531250000000000 * Real.sqrt 2) + ((-4916550723350417665999 : ℝ) / 351562500000000000 +
    (21636580926148308303383 : ℝ) / 2187500000000000000 * Real.sqrt 2) * s + ((-89516673568776959071
    : ℝ) / 9375000000000000 + (95010410744432854147 : ℝ) / 14062500000000000 * Real.sqrt 2) * s ^ 2
    + ((-32445760801448783 : ℝ) / 9375000000000 + (11480504068868377 : ℝ) / 4687500000000 *
    Real.sqrt 2) * s ^ 3 + ((-723327705401173 : ℝ) / 1125000000000 + (255625224932437 : ℝ) /
    562500000000 * Real.sqrt 2) * s ^ 4
    + ((-17641591091 : ℝ) / 292968750 + (2389849528211 : ℝ) / 56250000000 * Real.sqrt 2) * s ^ 5
    + ((-195685039 : ℝ) / 70312500 + (34586483 : ℝ) / 17578125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_0 s := by
  have hc0 : 0 ≤ ((-273014294728242442963514054423 : ℝ) / 28125000000000000000000000 +
      (30164120972312323830379 : ℝ) / 4394531250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-31472832649542843962272545583 : ℝ) / 2250000000000000000000000 +
      (21636580926148308303383 : ℝ) / 2187500000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-716606327169498973219253 : ℝ) / 75000000000000000000 + (95010410744432854147
      : ℝ) / 14062500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-10390939114366780401721 : ℝ) / 3000000000000000000 + (11480504068868377 : ℝ) /
      4687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-5784131541645146567 : ℝ) / 9000000000000000 + (255625224932437 : ℝ) /
      562500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-180250232051867 : ℝ) / 3000000000000 + (2389849528211 : ℝ) / 56250000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-25040330399 : ℝ) / 9000000000 + (34586483 : ℝ) / 17578125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (186 : ℝ) / 125) * (s + (627 : ℝ) / 1000) * (s + (581 : ℝ)
      / 10000) * ((s - (1441 : ℝ) / 250) ^ 2 + ((1467 : ℝ) / 1000) ^ 2) * ((s + (2269 : ℝ) / 500) ^
      2 + ((683 : ℝ) / 250) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-273014294728242442963514054423 : ℝ) / 28125000000000000000000000 +
      (30164120972312323830379 : ℝ) / 4394531250000000000 * Real.sqrt 2) +
      ((-31472832649542843962272545583 : ℝ) / 2250000000000000000000000 + (21636580926148308303383
      : ℝ) / 2187500000000000000 * Real.sqrt 2) * s + ((-716606327169498973219253 : ℝ) /
      75000000000000000000 + (95010410744432854147 : ℝ) / 14062500000000000 * Real.sqrt 2) * s ^ 2 +
      ((-10390939114366780401721 : ℝ) / 3000000000000000000 + (11480504068868377 : ℝ) /
      4687500000000 * Real.sqrt 2) * s ^ 3 + ((-5784131541645146567 : ℝ) / 9000000000000000 +
      (255625224932437 : ℝ) / 562500000000 * Real.sqrt 2) * s ^ 4 + ((-180250232051867 : ℝ) /
      3000000000000 + (2389849528211 : ℝ) / 56250000000 * Real.sqrt 2) * s ^ 5
      + ((-25040330399 : ℝ) / 9000000000 + (34586483 : ℝ) / 17578125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_0 s - (293 : ℝ) / 100000 * (s + (186 : ℝ) / 125) * (s + (627 : ℝ) /
      1000) * (s + (581 : ℝ) / 10000) * ((s - (1441 : ℝ) / 250) ^ 2 + ((1467 : ℝ) / 1000) ^ 2) * ((s
      + (2269 : ℝ) / 500) ^ 2 + ((683 : ℝ) / 250) ^ 2) = ((-273014294728242442963514054423 : ℝ) /
      28125000000000000000000000 + (30164120972312323830379 : ℝ) / 4394531250000000000 *
      Real.sqrt 2) + ((-31472832649542843962272545583 : ℝ) / 2250000000000000000000000 +
      (21636580926148308303383 : ℝ) / 2187500000000000000 * Real.sqrt 2) * s +
      ((-716606327169498973219253 : ℝ) / 75000000000000000000 + (95010410744432854147 : ℝ) /
      14062500000000000 * Real.sqrt 2) * s ^ 2 + ((-10390939114366780401721 : ℝ) /
      3000000000000000000 + (11480504068868377 : ℝ) / 4687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-5784131541645146567 : ℝ) / 9000000000000000 + (255625224932437 : ℝ) / 562500000000 *
      Real.sqrt 2) * s ^ 4 + ((-180250232051867 : ℝ) / 3000000000000 + (2389849528211 : ℝ) /
      56250000000 * Real.sqrt 2) * s ^ 5
      + ((-25040330399 : ℝ) / 9000000000 + (34586483 : ℝ) / 17578125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_0
    ring
  linarith

private def uBeta_scPair_1 (s : ℝ) : ℝ :=
  ((-6549664169149436725725989 : ℝ) / 672912597656250000000 + (2646502138916171608267583 : ℝ) /
    384521484375000000000 * Real.sqrt 2) + ((-143795633793854511976789 : ℝ) / 10253906250000000000 +
    (2440829225667481761417661 : ℝ) / 246093750000000000000 * Real.sqrt 2) * s +
    ((-4711076477289711051349 : ℝ) / 492187500000000000 + (833363017814173372601 : ℝ) /
    123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-8533292023111561253 : ℝ) / 2460937500000000 +
    (48310310583209158399 : ℝ) / 19687500000000000 * Real.sqrt 2) * s ^ 3 + ((-126757282976311009
    : ℝ) / 196875000000000 + (6399488519955181 : ℝ) / 14062500000000 * Real.sqrt 2) * s ^ 4 +
    ((-1545082276526 : ℝ) / 25634765625 + (59802018909587 : ℝ) / 1406250000000 * Real.sqrt 2) *
    s ^ 5 + ((-17131220677 : ℝ) / 6152343750 + (865081268 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_1 s := by
  have hc0 : 0 ≤ ((-429244765607448653050146155819 : ℝ) / 44100000000000000000000000 +
      (2646502138916171608267583 : ℝ) / 384521484375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-7363917657759083333397592391 : ℝ) / 525000000000000000000000 +
      (2440829225667481761417661 : ℝ) / 246093750000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-150853363972100914500763229 : ℝ) / 15750000000000000000000 +
      (833363017814173372601 : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-21862698875501906480873 : ℝ) / 6300000000000000000 + (48310310583209158399 : ℝ)
      / 19687500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-4054503766879413299 : ℝ) / 6300000000000000 + (6399488519955181 : ℝ) /
      14062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-6314649763064921 : ℝ) / 105000000000000 + (59802018909587 : ℝ) / 1406250000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4384185456037 : ℝ) / 1575000000000 + (865081268 : ℝ) / 439453125 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (743 : ℝ) / 500) * (s + (5 : ℝ) / 8) * (s + (501 : ℝ) /
      10000) * ((s - (577 : ℝ) / 100) ^ 2 + ((183 : ℝ) / 125) ^ 2) * ((s + (4537 : ℝ) / 1000) ^ 2 +
      ((2731 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-429244765607448653050146155819 : ℝ) / 44100000000000000000000000 +
      (2646502138916171608267583 : ℝ) / 384521484375000000000 * Real.sqrt 2) +
      ((-7363917657759083333397592391 : ℝ) / 525000000000000000000000 + (2440829225667481761417661
      : ℝ) / 246093750000000000000 * Real.sqrt 2) * s + ((-150853363972100914500763229 : ℝ) /
      15750000000000000000000 + (833363017814173372601 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 2 + ((-21862698875501906480873 : ℝ) / 6300000000000000000 + (48310310583209158399 : ℝ) /
      19687500000000000 * Real.sqrt 2) * s ^ 3 + ((-4054503766879413299 : ℝ) / 6300000000000000 +
      (6399488519955181 : ℝ) / 14062500000000 * Real.sqrt 2) * s ^ 4 + ((-6314649763064921 : ℝ) /
      105000000000000 + (59802018909587 : ℝ) / 1406250000000 * Real.sqrt 2) * s ^ 5
      + ((-4384185456037 : ℝ) / 1575000000000 + (865081268 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_1 s - (293 : ℝ) / 100000 * (s + (743 : ℝ) / 500) * (s + (5 : ℝ) / 8) *
      (s + (501 : ℝ) / 10000) * ((s - (577 : ℝ) / 100) ^ 2 + ((183 : ℝ) / 125) ^ 2) * ((s + (4537
      : ℝ) / 1000) ^ 2 + ((2731 : ℝ) / 1000) ^ 2) = ((-429244765607448653050146155819 : ℝ) /
      44100000000000000000000000 + (2646502138916171608267583 : ℝ) / 384521484375000000000 *
      Real.sqrt 2) + ((-7363917657759083333397592391 : ℝ) / 525000000000000000000000 +
      (2440829225667481761417661 : ℝ) / 246093750000000000000 * Real.sqrt 2) * s +
      ((-150853363972100914500763229 : ℝ) / 15750000000000000000000 + (833363017814173372601 : ℝ) /
      123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-21862698875501906480873 : ℝ) /
      6300000000000000000 + (48310310583209158399 : ℝ) / 19687500000000000 * Real.sqrt 2) * s ^ 3 +
      ((-4054503766879413299 : ℝ) / 6300000000000000 + (6399488519955181 : ℝ) / 14062500000000 *
      Real.sqrt 2) * s ^ 4 + ((-6314649763064921 : ℝ) / 105000000000000 + (59802018909587 : ℝ) /
      1406250000000 * Real.sqrt 2) * s ^ 5
      + ((-4384185456037 : ℝ) / 1575000000000 + (865081268 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_1
    ring
  linarith

private def uBeta_scPair_2 (s : ℝ) : ℝ :=
  ((-492555845408037972042397099 : ℝ) / 50468444824218750000000 + (56864289842005140067229029 : ℝ) /
    8239746093750000000000 * Real.sqrt 2) + ((-1441930336279433736774691 : ℝ) /
    102539062500000000000 + (73426885423280557135684781 : ℝ) / 7382812500000000000000 * Real.sqrt 2)
    * s + ((-236127760250325057470539 : ℝ) / 24609375000000000000 + (83538981248316972222791 : ℝ) /
    12304687500000000000 * Real.sqrt 2) * s ^ 2 + ((-427480049209594440841 : ℝ) / 123046875000000000
    + (907550036260391912299 : ℝ) / 369140625000000000 * Real.sqrt 2) * s ^ 3 +
    ((-3173310755961212591 : ℝ) / 4921875000000000 + (1121462518768230179 : ℝ) / 2460937500000000 *
    Real.sqrt 2) * s ^ 4 + ((-12887718766829 : ℝ) / 213623046875 + (3491707178271743 : ℝ) /
    82031250000000 * Real.sqrt 2) * s ^ 5
    + ((-3808888987 : ℝ) / 1367187500 + (865500461 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_2 s := by
  have hc0 : 0 ≤ ((-3228051509086531988998154268893503 : ℝ) / 330750000000000000000000000000 +
      (56864289842005140067229029 : ℝ) / 8239746093750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-295369343755380030772421025599 : ℝ) / 21000000000000000000000000 +
      (73426885423280557135684781 : ℝ) / 7382812500000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-604881058714888304058671281 : ℝ) / 63000000000000000000000 +
      (83538981248316972222791 : ℝ) / 12304687500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-6845155921354447621921 : ℝ) / 1968750000000000000 + (907550036260391912299 : ℝ)
      / 369140625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-101503081450851502207 : ℝ) / 157500000000000000 + (1121462518768230179 : ℝ) /
      2460937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-52671197167048709 : ℝ) / 875000000000000 + (3491707178271743 : ℝ) /
      82031250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-487368121361 : ℝ) / 175000000000 + (865500461 : ℝ) / 439453125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (371 : ℝ) / 250) * (s + (623 : ℝ) / 1000) * (s + (421 : ℝ)
      / 10000) * ((s - (722 : ℝ) / 125) ^ 2 + ((1461 : ℝ) / 1000) ^ 2) * ((s + (567 : ℝ) / 125) ^ 2
      + ((2729 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3228051509086531988998154268893503 : ℝ) / 330750000000000000000000000000 +
      (56864289842005140067229029 : ℝ) / 8239746093750000000000 * Real.sqrt 2) +
      ((-295369343755380030772421025599 : ℝ) / 21000000000000000000000000 +
      (73426885423280557135684781 : ℝ) / 7382812500000000000000 * Real.sqrt 2) * s +
      ((-604881058714888304058671281 : ℝ) / 63000000000000000000000 + (83538981248316972222791 : ℝ)
      / 12304687500000000000 * Real.sqrt 2) * s ^ 2 + ((-6845155921354447621921 : ℝ) /
      1968750000000000000 + (907550036260391912299 : ℝ) / 369140625000000000 * Real.sqrt 2) * s ^ 3
      + ((-101503081450851502207 : ℝ) / 157500000000000000 + (1121462518768230179 : ℝ) /
      2460937500000000 * Real.sqrt 2) * s ^ 4 + ((-52671197167048709 : ℝ) / 875000000000000 +
      (3491707178271743 : ℝ) / 82031250000000 * Real.sqrt 2) * s ^ 5
      + ((-487368121361 : ℝ) / 175000000000 + (865500461 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_2 s - (293 : ℝ) / 100000 * (s + (371 : ℝ) / 250) * (s + (623 : ℝ) /
      1000) * (s + (421 : ℝ) / 10000) * ((s - (722 : ℝ) / 125) ^ 2 + ((1461 : ℝ) / 1000) ^ 2) * ((s
      + (567 : ℝ) / 125) ^ 2 + ((2729 : ℝ) / 1000) ^ 2) = ((-3228051509086531988998154268893503 : ℝ)
      / 330750000000000000000000000000 + (56864289842005140067229029 : ℝ) / 8239746093750000000000 *
      Real.sqrt 2) + ((-295369343755380030772421025599 : ℝ) / 21000000000000000000000000 +
      (73426885423280557135684781 : ℝ) / 7382812500000000000000 * Real.sqrt 2) * s +
      ((-604881058714888304058671281 : ℝ) / 63000000000000000000000 + (83538981248316972222791 : ℝ)
      / 12304687500000000000 * Real.sqrt 2) * s ^ 2 + ((-6845155921354447621921 : ℝ) /
      1968750000000000000 + (907550036260391912299 : ℝ) / 369140625000000000 * Real.sqrt 2) * s ^ 3
      + ((-101503081450851502207 : ℝ) / 157500000000000000 + (1121462518768230179 : ℝ) /
      2460937500000000 * Real.sqrt 2) * s ^ 4 + ((-52671197167048709 : ℝ) / 875000000000000 +
      (3491707178271743 : ℝ) / 82031250000000 * Real.sqrt 2) * s ^ 5
      + ((-487368121361 : ℝ) / 175000000000 + (865500461 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_2
    ring
  linarith

private def uBeta_scPair_3 (s : ℝ) : ℝ :=
  ((-8231519671269921460801225601 : ℝ) / 841140747070312500000000 + (118788162134838965991745649
    : ℝ) / 17166137695312500000000 * Real.sqrt 2) + ((-33888656058463108014771497 : ℝ) /
    2403259277343750000000 + (255657945888559360605524143 : ℝ) / 25634765625000000000000 *
    Real.sqrt 2) * s + ((-7396971268295661332771803 : ℝ) / 769042968750000000000 +
    (5233884310798556807798753 : ℝ) / 769042968750000000000 * Real.sqrt 2) * s ^ 2 +
    ((-6692139954993834369619 : ℝ) / 1922607421875000000 + (151547473166129868465283 : ℝ) /
    61523437500000000000 * Real.sqrt 2) * s ^ 3 + ((-132403948364809829867 : ℝ) / 205078125000000000
    + (140377055508377451863 : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 4 + ((-77398557347147
    : ℝ) / 1281738281250 + (10484896362835637 : ℝ) / 246093750000000 * Real.sqrt 2) * s ^ 5
    + ((-8574390103 : ℝ) / 3076171875 + (865919654 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_3 s := by
  have hc0 : 0 ≤ ((-1078931865996442848753621403043287 : ℝ) / 110250000000000000000000000000 +
      (118788162134838965991745649 : ℝ) / 17166137695312500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2221382687403851255194505618777 : ℝ) / 157500000000000000000000000 +
      (255657945888559360605524143 : ℝ) / 25634765625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-3789700354528266245377541711 : ℝ) / 393750000000000000000000 +
      (5233884310798556807798753 : ℝ) / 769042968750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-13716479060338932291707837 : ℝ) / 3937500000000000000000 +
      (151547473166129868465283 : ℝ) / 61523437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2117578160969672643497 : ℝ) / 3281250000000000000 + (140377055508377451863 : ℝ)
      / 307617187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-79080544943358653 : ℝ) / 1312500000000000 + (10484896362835637 : ℝ) /
      246093750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1097107990109 : ℝ) / 393750000000 + (865919654 : ℝ) / 439453125 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (741 : ℝ) / 500) * (s + (621 : ℝ) / 1000) * (s + (171 : ℝ)
      / 5000) * ((s - (2891 : ℝ) / 500) ^ 2 + ((1457 : ℝ) / 1000) ^ 2) * ((s + (2267 : ℝ) / 500) ^ 2
      + ((2727 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1078931865996442848753621403043287 : ℝ) / 110250000000000000000000000000 +
      (118788162134838965991745649 : ℝ) / 17166137695312500000000 * Real.sqrt 2) +
      ((-2221382687403851255194505618777 : ℝ) / 157500000000000000000000000 +
      (255657945888559360605524143 : ℝ) / 25634765625000000000000 * Real.sqrt 2) * s +
      ((-3789700354528266245377541711 : ℝ) / 393750000000000000000000 + (5233884310798556807798753
      : ℝ) / 769042968750000000000 * Real.sqrt 2) * s ^ 2 + ((-13716479060338932291707837 : ℝ) /
      3937500000000000000000 + (151547473166129868465283 : ℝ) / 61523437500000000000 * Real.sqrt 2)
      * s ^ 3 + ((-2117578160969672643497 : ℝ) / 3281250000000000000 + (140377055508377451863 : ℝ) /
      307617187500000000 * Real.sqrt 2) * s ^ 4 + ((-79080544943358653 : ℝ) / 1312500000000000 +
      (10484896362835637 : ℝ) / 246093750000000 * Real.sqrt 2) * s ^ 5
      + ((-1097107990109 : ℝ) / 393750000000 + (865919654 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_3 s - (293 : ℝ) / 100000 * (s + (741 : ℝ) / 500) * (s + (621 : ℝ) /
      1000) * (s + (171 : ℝ) / 5000) * ((s - (2891 : ℝ) / 500) ^ 2 + ((1457 : ℝ) / 1000) ^ 2) * ((s
      + (2267 : ℝ) / 500) ^ 2 + ((2727 : ℝ) / 1000) ^ 2) = ((-1078931865996442848753621403043287
      : ℝ) / 110250000000000000000000000000 + (118788162134838965991745649 : ℝ) /
      17166137695312500000000 * Real.sqrt 2) + ((-2221382687403851255194505618777 : ℝ) /
      157500000000000000000000000 + (255657945888559360605524143 : ℝ) / 25634765625000000000000 *
      Real.sqrt 2) * s + ((-3789700354528266245377541711 : ℝ) / 393750000000000000000000 +
      (5233884310798556807798753 : ℝ) / 769042968750000000000 * Real.sqrt 2) * s ^ 2 +
      ((-13716479060338932291707837 : ℝ) / 3937500000000000000000 + (151547473166129868465283 : ℝ) /
      61523437500000000000 * Real.sqrt 2) * s ^ 3 + ((-2117578160969672643497 : ℝ) /
      3281250000000000000 + (140377055508377451863 : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 4
      + ((-79080544943358653 : ℝ) / 1312500000000000 + (10484896362835637 : ℝ) / 246093750000000 *
      Real.sqrt 2) * s ^ 5
      + ((-1097107990109 : ℝ) / 393750000000 + (865919654 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_3
    ring
  linarith

private def uBeta_scPair_4 (s : ℝ) : ℝ :=
  ((-25793272565722455661026756509 : ℝ) / 2628564834594726562500000 + (11911009564480553487289755731
    : ℝ) / 1716613769531250000000000 * Real.sqrt 2) + ((-13592937567490420228357921633 : ℝ) /
    961303710937500000000000 + (25636349855719152114352017469 : ℝ) / 2563476562500000000000000 *
    Real.sqrt 2) * s + ((-741499338086519780417788307 : ℝ) / 76904296875000000000000 +
    (262330644151102018754724433 : ℝ) / 38452148437500000000000 * Real.sqrt 2) * s ^ 2 +
    ((-1340985397897723672781011 : ℝ) / 384521484375000000000 + (474491008723473020410709 : ℝ) /
    192260742187500000000 * Real.sqrt 2) * s ^ 3 + ((-132586837239809881093 : ℝ) /
    205078125000000000 + (140571533568489026327 : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 4 +
    ((-77470848064819 : ℝ) / 1281738281250 + (10494677793238949 : ℝ) / 246093750000000 *
    Real.sqrt 2) * s ^ 5
    + ((-34315119941 : ℝ) / 12304687500 + (866338847 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_4 s := by
  have hc0 : 0 ≤ ((-27046400598169487145362115600186809 : ℝ) / 2756250000000000000000000000000 +
      (11911009564480553487289755731 : ℝ) / 1716613769531250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-13921961501862665767077410345317 : ℝ) / 984375000000000000000000000 +
      (25636349855719152114352017469 : ℝ) / 2563476562500000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-379891878859508985514081280059 : ℝ) / 39375000000000000000000000 +
      (262330644151102018754724433 : ℝ) / 38452148437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-171783722121238659427610033 : ℝ) / 49218750000000000000000 +
      (474491008723473020410709 : ℝ) / 192260742187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1060255591102826898119 : ℝ) / 1640625000000000000 + (140571533568489026327 : ℝ)
      / 307617187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-79154330923527781 : ℝ) / 1312500000000000 + (10494677793238949 : ℝ) /
      246093750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4390564672873 : ℝ) / 1575000000000 + (866338847 : ℝ) / 439453125 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (1481 : ℝ) / 1000) * (s + (619 : ℝ) / 1000) * (s + (263
      : ℝ) / 10000) * ((s - (1447 : ℝ) / 250) ^ 2 + ((727 : ℝ) / 500) ^ 2) * ((s + (4533 : ℝ) /
      1000) ^ 2 + ((1363 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-27046400598169487145362115600186809 : ℝ) / 2756250000000000000000000000000 +
      (11911009564480553487289755731 : ℝ) / 1716613769531250000000000 * Real.sqrt 2) +
      ((-13921961501862665767077410345317 : ℝ) / 984375000000000000000000000 +
      (25636349855719152114352017469 : ℝ) / 2563476562500000000000000 * Real.sqrt 2) * s +
      ((-379891878859508985514081280059 : ℝ) / 39375000000000000000000000 +
      (262330644151102018754724433 : ℝ) / 38452148437500000000000 * Real.sqrt 2) * s ^ 2 +
      ((-171783722121238659427610033 : ℝ) / 49218750000000000000000 + (474491008723473020410709 : ℝ)
      / 192260742187500000000 * Real.sqrt 2) * s ^ 3 + ((-1060255591102826898119 : ℝ) /
      1640625000000000000 + (140571533568489026327 : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 4
      + ((-79154330923527781 : ℝ) / 1312500000000000 + (10494677793238949 : ℝ) / 246093750000000 *
      Real.sqrt 2) * s ^ 5
      + ((-4390564672873 : ℝ) / 1575000000000 + (866338847 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_4 s - (293 : ℝ) / 100000 * (s + (1481 : ℝ) / 1000) * (s + (619 : ℝ) /
      1000) * (s + (263 : ℝ) / 10000) * ((s - (1447 : ℝ) / 250) ^ 2 + ((727 : ℝ) / 500) ^ 2) * ((s +
      (4533 : ℝ) / 1000) ^ 2 + ((1363 : ℝ) / 500) ^ 2) = ((-27046400598169487145362115600186809 : ℝ)
      / 2756250000000000000000000000000 + (11911009564480553487289755731 : ℝ) /
      1716613769531250000000000 * Real.sqrt 2) + ((-13921961501862665767077410345317 : ℝ) /
      984375000000000000000000000 + (25636349855719152114352017469 : ℝ) / 2563476562500000000000000
      * Real.sqrt 2) * s + ((-379891878859508985514081280059 : ℝ) / 39375000000000000000000000 +
      (262330644151102018754724433 : ℝ) / 38452148437500000000000 * Real.sqrt 2) * s ^ 2 +
      ((-171783722121238659427610033 : ℝ) / 49218750000000000000000 + (474491008723473020410709 : ℝ)
      / 192260742187500000000 * Real.sqrt 2) * s ^ 3 + ((-1060255591102826898119 : ℝ) /
      1640625000000000000 + (140571533568489026327 : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 4
      + ((-79154330923527781 : ℝ) / 1312500000000000 + (10494677793238949 : ℝ) / 246093750000000 *
      Real.sqrt 2) * s ^ 5
      + ((-4390564672873 : ℝ) / 1575000000000 + (866338847 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_4
    ring
  linarith

private def uBeta_scPair_5 (s : ℝ) : ℝ :=
  ((-3879490784368768172965468482619 : ℝ) / 394284725189208984375000000 +
    (3135118215759538556520298334411 : ℝ) / 450611114501953125000000000 * Real.sqrt 2) +
    ((-56793844471220963533825230407 : ℝ) / 4005432128906250000000000 +
    (2892050186396952050007526025729 : ℝ) / 288391113281250000000000000 * Real.sqrt 2) * s +
    ((-9291323686824214839004903367 : ℝ) / 961303710937500000000000 + (410888446735653266621151937
    : ℝ) / 60081481933593750000000 * Real.sqrt 2) * s ^ 2 + ((-134354738211679141227643 : ℝ) /
    38452148437500000000 + (2281909336572485249648941 : ℝ) / 922851562500000000000 * Real.sqrt 2) *
    s ^ 3 + ((-79661968998155205577 : ℝ) / 123046875000000000 + (28153249846757379851 : ℝ) /
    61523437500000000 * Real.sqrt 2) * s ^ 4 + ((-2584772825133 : ℝ) / 42724609375 +
    (700297721735011 : ℝ) / 16406250000000 * Real.sqrt 2) * s ^ 5
    + ((-1144422649 : ℝ) / 410156250 + (173351608 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_5 s := by
  have hc0 : 0 ≤ ((-1016990302630641871062088582274612011 : ℝ) / 103359375000000000000000000000000 +
      (3135118215759538556520298334411 : ℝ) / 450611114501953125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-465346352100410943749051524566019 : ℝ) / 32812500000000000000000000000 +
      (2892050186396952050007526025729 : ℝ) / 288391113281250000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-2380098201546685683129729933827 : ℝ) / 246093750000000000000000000 +
      (410888446735653266621151937 : ℝ) / 60081481933593750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-68844800477602109918233841 : ℝ) / 19687500000000000000000 +
      (2281909336572485249648941 : ℝ) / 922851562500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-637034785527998706491 : ℝ) / 984375000000000000 + (28153249846757379851 : ℝ) /
      61523437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-5281879347660259 : ℝ) / 87500000000000 + (700297721735011 : ℝ) / 16406250000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-73211392351 : ℝ) / 26250000000 + (173351608 : ℝ) / 87890625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (1479 : ℝ) / 1000) * (s + (617 : ℝ) / 1000) * (s + (23
      : ℝ) / 1250) * ((s - (2897 : ℝ) / 500) ^ 2 + ((1451 : ℝ) / 1000) ^ 2) * ((s + (4531 : ℝ) /
      1000) ^ 2 + ((681 : ℝ) / 250) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1016990302630641871062088582274612011 : ℝ) / 103359375000000000000000000000000
      + (3135118215759538556520298334411 : ℝ) / 450611114501953125000000000 * Real.sqrt 2) +
      ((-465346352100410943749051524566019 : ℝ) / 32812500000000000000000000000 +
      (2892050186396952050007526025729 : ℝ) / 288391113281250000000000000 * Real.sqrt 2) * s +
      ((-2380098201546685683129729933827 : ℝ) / 246093750000000000000000000 +
      (410888446735653266621151937 : ℝ) / 60081481933593750000000 * Real.sqrt 2) * s ^ 2 +
      ((-68844800477602109918233841 : ℝ) / 19687500000000000000000 + (2281909336572485249648941 : ℝ)
      / 922851562500000000000 * Real.sqrt 2) * s ^ 3 + ((-637034785527998706491 : ℝ) /
      984375000000000000 + (28153249846757379851 : ℝ) / 61523437500000000 * Real.sqrt 2) * s ^ 4 +
      ((-5281879347660259 : ℝ) / 87500000000000 + (700297721735011 : ℝ) / 16406250000000 *
      Real.sqrt 2) * s ^ 5
      + ((-73211392351 : ℝ) / 26250000000 + (173351608 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_5 s - (293 : ℝ) / 100000 * (s + (1479 : ℝ) / 1000) * (s + (617 : ℝ) /
      1000) * (s + (23 : ℝ) / 1250) * ((s - (2897 : ℝ) / 500) ^ 2 + ((1451 : ℝ) / 1000) ^ 2) * ((s +
      (4531 : ℝ) / 1000) ^ 2 + ((681 : ℝ) / 250) ^ 2) = ((-1016990302630641871062088582274612011
      : ℝ) / 103359375000000000000000000000000 + (3135118215759538556520298334411 : ℝ) /
      450611114501953125000000000 * Real.sqrt 2) + ((-465346352100410943749051524566019 : ℝ) /
      32812500000000000000000000000 + (2892050186396952050007526025729 : ℝ) /
      288391113281250000000000000 * Real.sqrt 2) * s + ((-2380098201546685683129729933827 : ℝ) /
      246093750000000000000000000 + (410888446735653266621151937 : ℝ) / 60081481933593750000000 *
      Real.sqrt 2) * s ^ 2 + ((-68844800477602109918233841 : ℝ) / 19687500000000000000000 +
      (2281909336572485249648941 : ℝ) / 922851562500000000000 * Real.sqrt 2) * s ^ 3 +
      ((-637034785527998706491 : ℝ) / 984375000000000000 + (28153249846757379851 : ℝ) /
      61523437500000000 * Real.sqrt 2) * s ^ 4 + ((-5281879347660259 : ℝ) / 87500000000000 +
      (700297721735011 : ℝ) / 16406250000000 * Real.sqrt 2) * s ^ 5
      + ((-73211392351 : ℝ) / 26250000000 + (173351608 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_5
    ring
  linarith

private def uBeta_scPair_6 (s : ℝ) : ℝ :=
  ((-259334978013325600158829389020923 : ℝ) / 26285648345947265625000000000 +
    (52393732880041995758525202589489 : ℝ) / 7510185241699218750000000000 * Real.sqrt 2) +
    ((-406792204746823239800725433297 : ℝ) / 28610229492187500000000000 +
    (48333907439319205141397392129523 : ℝ) / 4806518554687500000000000000 * Real.sqrt 2) * s +
    ((-18627920195634815783200250279 : ℝ) / 1922607421875000000000000 +
    (6590202612608587135711342327 : ℝ) / 961303710937500000000000 * Real.sqrt 2) * s ^ 2 +
    ((-269222790261131476090133 : ℝ) / 76904296875000000000 + (190522466199019327878229 : ℝ) /
    76904296875000000000 * Real.sqrt 2) * s ^ 3 + ((-11395995586545503897 : ℝ) / 17578125000000000 +
    (28192240542338894827 : ℝ) / 61523437500000000 * Real.sqrt 2) * s ^ 4 + ((-7761556741466 : ℝ) /
    128173828125 + (2102852092238857 : ℝ) / 49218750000000 * Real.sqrt 2) * s ^ 5
    + ((-34350238999 : ℝ) / 12304687500 + (867177233 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_6 s := by
  have hc0 : 0 ≤ ((-33194971928469914355120121262725019 : ℝ) / 3364562988281250000000000000000 +
      (52393732880041995758525202589489 : ℝ) / 7510185241699218750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-13019842028046014201650043787379 : ℝ) / 915527343750000000000000000 +
      (48333907439319205141397392129523 : ℝ) / 4806518554687500000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-596471652843247126447746587053 : ℝ) / 61523437500000000000000000 +
      (6590202612608587135711342327 : ℝ) / 961303710937500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-17244089904105319954595387 : ℝ) / 4921875000000000000000 +
      (190522466199019327878229 : ℝ) / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-364524057613817137579 : ℝ) / 562500000000000000 + (28192240542338894827 : ℝ) /
      61523437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-15860412142743943 : ℝ) / 262500000000000 + (2102852092238857 : ℝ) /
      49218750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-2197406050111 : ℝ) / 787500000000 + (867177233 : ℝ) / 439453125 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (1477 : ℝ) / 1000) * (s + (123 : ℝ) / 200) * (s + (53 : ℝ)
      / 5000) * ((s - (29 : ℝ) / 5) ^ 2 + ((181 : ℝ) / 125) ^ 2) * ((s + (453 : ℝ) / 100) ^ 2 +
      ((1361 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-33194971928469914355120121262725019 : ℝ) / 3364562988281250000000000000000 +
      (52393732880041995758525202589489 : ℝ) / 7510185241699218750000000000 * Real.sqrt 2) +
      ((-13019842028046014201650043787379 : ℝ) / 915527343750000000000000000 +
      (48333907439319205141397392129523 : ℝ) / 4806518554687500000000000000 * Real.sqrt 2) * s +
      ((-596471652843247126447746587053 : ℝ) / 61523437500000000000000000 +
      (6590202612608587135711342327 : ℝ) / 961303710937500000000000 * Real.sqrt 2) * s ^ 2 +
      ((-17244089904105319954595387 : ℝ) / 4921875000000000000000 + (190522466199019327878229 : ℝ) /
      76904296875000000000 * Real.sqrt 2) * s ^ 3 + ((-364524057613817137579 : ℝ) /
      562500000000000000 + (28192240542338894827 : ℝ) / 61523437500000000 * Real.sqrt 2) * s ^ 4 +
      ((-15860412142743943 : ℝ) / 262500000000000 + (2102852092238857 : ℝ) / 49218750000000 *
      Real.sqrt 2) * s ^ 5
      + ((-2197406050111 : ℝ) / 787500000000 + (867177233 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_6 s - (293 : ℝ) / 100000 * (s + (1477 : ℝ) / 1000) * (s + (123 : ℝ) /
      200) * (s + (53 : ℝ) / 5000) * ((s - (29 : ℝ) / 5) ^ 2 + ((181 : ℝ) / 125) ^ 2) * ((s + (453
      : ℝ) / 100) ^ 2 + ((1361 : ℝ) / 500) ^ 2) = ((-33194971928469914355120121262725019 : ℝ) /
      3364562988281250000000000000000 + (52393732880041995758525202589489 : ℝ) /
      7510185241699218750000000000 * Real.sqrt 2) + ((-13019842028046014201650043787379 : ℝ) /
      915527343750000000000000000 + (48333907439319205141397392129523 : ℝ) /
      4806518554687500000000000000 * Real.sqrt 2) * s + ((-596471652843247126447746587053 : ℝ) /
      61523437500000000000000000 + (6590202612608587135711342327 : ℝ) / 961303710937500000000000 *
      Real.sqrt 2) * s ^ 2 + ((-17244089904105319954595387 : ℝ) / 4921875000000000000000 +
      (190522466199019327878229 : ℝ) / 76904296875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-364524057613817137579 : ℝ) / 562500000000000000 + (28192240542338894827 : ℝ) /
      61523437500000000 * Real.sqrt 2) * s ^ 4 + ((-15860412142743943 : ℝ) / 262500000000000 +
      (2102852092238857 : ℝ) / 49218750000000 * Real.sqrt 2) * s ^ 5
      + ((-2197406050111 : ℝ) / 787500000000 + (867177233 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_6
    ring
  linarith

private def uBeta_scPair_7 (s : ℝ) : ℝ :=
  ((-530692880082899616120202746736763 : ℝ) / 53644180297851562500000000000 +
    (93814207848740053800251036997797 : ℝ) / 13411045074462890625000000000 * Real.sqrt 2) +
    ((-305938038552191011709671536053 : ℝ) / 21457672119140625000000000 +
    (168289479810569300435040473497 : ℝ) / 16689300537109375000000000 * Real.sqrt 2) * s +
    ((-111150608209416527702315873 : ℝ) / 11444091796875000000000 + (471873470760582808022511113
    : ℝ) / 68664550781250000000000 * Real.sqrt 2) * s ^ 2 + ((-3211155031247042298353 : ℝ) /
    915527343750000000 + (36359327430702409551899 : ℝ) / 14648437500000000000 * Real.sqrt 2) * s ^ 3
    + ((-11411728970142956051 : ℝ) / 17578125000000000 + (4033039834561004413 : ℝ) /
    8789062500000000 * Real.sqrt 2) * s ^ 4 + ((-11098285149547 : ℝ) / 183105468750 +
    (1503437385535187 : ℝ) / 35156250000000 * Real.sqrt 2) * s ^ 5
    + ((-1227421376 : ℝ) / 439453125 + (867596426 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-3964 : ℝ) / 78125 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_scPair_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scPair_7 s := by
  have hc0 : 0 ≤ ((-8694878800191900016702201524333953117 : ℝ) / 878906250000000000000000000000000 +
      (93814207848740053800251036997797 : ℝ) / 13411045074462890625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2506712723416194886923848348799301 : ℝ) / 175781250000000000000000000000 +
      (168289479810569300435040473497 : ℝ) / 16689300537109375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-455559784489054493478045012683 : ℝ) / 46875000000000000000000000 +
      (471873470760582808022511113 : ℝ) / 68664550781250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-411358007172034802006059 : ℝ) / 117187500000000000000 + (36359327430702409551899
      : ℝ) / 14648437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-22814299709162126977 : ℝ) / 35156250000000000 + (4033039834561004413 : ℝ) /
      8789062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-11339424168613603 : ℝ) / 187500000000000 + (1503437385535187 : ℝ) /
      35156250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-628134419467 : ℝ) / 225000000000 + (867596426 : ℝ) / 439453125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (293 : ℝ) / 100000 * (s + (59 : ℝ) / 40) * (s + (613 : ℝ) / 1000) * (s + (143 : ℝ) /
      50000) * ((s - (2903 : ℝ) / 500) ^ 2 + ((361 : ℝ) / 250) ^ 2) * ((s + (4529 : ℝ) / 1000) ^ 2 +
      ((68 : ℝ) / 25) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-8694878800191900016702201524333953117 : ℝ) / 878906250000000000000000000000000
      + (93814207848740053800251036997797 : ℝ) / 13411045074462890625000000000 * Real.sqrt 2) +
      ((-2506712723416194886923848348799301 : ℝ) / 175781250000000000000000000000 +
      (168289479810569300435040473497 : ℝ) / 16689300537109375000000000 * Real.sqrt 2) * s +
      ((-455559784489054493478045012683 : ℝ) / 46875000000000000000000000 +
      (471873470760582808022511113 : ℝ) / 68664550781250000000000 * Real.sqrt 2) * s ^ 2 +
      ((-411358007172034802006059 : ℝ) / 117187500000000000000 + (36359327430702409551899 : ℝ) /
      14648437500000000000 * Real.sqrt 2) * s ^ 3 + ((-22814299709162126977 : ℝ) / 35156250000000000
      + (4033039834561004413 : ℝ) / 8789062500000000 * Real.sqrt 2) * s ^ 4 + ((-11339424168613603
      : ℝ) / 187500000000000 + (1503437385535187 : ℝ) / 35156250000000 * Real.sqrt 2) * s ^ 5
      + ((-628134419467 : ℝ) / 225000000000 + (867596426 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scPair_7 s - (293 : ℝ) / 100000 * (s + (59 : ℝ) / 40) * (s + (613 : ℝ) / 1000)
      * (s + (143 : ℝ) / 50000) * ((s - (2903 : ℝ) / 500) ^ 2 + ((361 : ℝ) / 250) ^ 2) * ((s + (4529
      : ℝ) / 1000) ^ 2 + ((68 : ℝ) / 25) ^ 2) = ((-8694878800191900016702201524333953117 : ℝ) /
      878906250000000000000000000000000 + (93814207848740053800251036997797 : ℝ) /
      13411045074462890625000000000 * Real.sqrt 2) + ((-2506712723416194886923848348799301 : ℝ) /
      175781250000000000000000000000 + (168289479810569300435040473497 : ℝ) /
      16689300537109375000000000 * Real.sqrt 2) * s + ((-455559784489054493478045012683 : ℝ) /
      46875000000000000000000000 + (471873470760582808022511113 : ℝ) / 68664550781250000000000 *
      Real.sqrt 2) * s ^ 2 + ((-411358007172034802006059 : ℝ) / 117187500000000000000 +
      (36359327430702409551899 : ℝ) / 14648437500000000000 * Real.sqrt 2) * s ^ 3 +
      ((-22814299709162126977 : ℝ) / 35156250000000000 + (4033039834561004413 : ℝ) /
      8789062500000000 * Real.sqrt 2) * s ^ 4 + ((-11339424168613603 : ℝ) / 187500000000000 +
      (1503437385535187 : ℝ) / 35156250000000 * Real.sqrt 2) * s ^ 5
      + ((-628134419467 : ℝ) / 225000000000 + (867596426 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
      + ((-134173 : ℝ) / 2500000 + (373607 : ℝ) / 9843750 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scPair_7
    ring
  linarith

private theorem u_scPair_bern (v s : ℝ) :
    uScPairVal (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_scPair_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_scPair_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_scPair_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_scPair_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_scPair_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_scPair_5 s + 7 * v ^ 6 * (1 - v) * uBeta_scPair_6 s
      + v ^ 7 * uBeta_scPair_7 s
      := by
  unfold uScPairVal uPair_c0 uPair_c1 uPair_c2 uPair_c3 uPhiA_c0 uPhiA_c1 uPhiA_c2 uPhiA_c3 uPhiB_c0
    uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_scPair_0 uBeta_scPair_1 uBeta_scPair_2 uBeta_scPair_3
    uBeta_scPair_4 uBeta_scPair_5 uBeta_scPair_6 uBeta_scPair_7
  ring

private theorem u_scPair_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uScPairVal a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_scPair_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_scPair_0_nonneg hs) (uBeta_scPair_1_nonneg hs) (uBeta_scPair_2_nonneg hs)
    (uBeta_scPair_3_nonneg hs) (uBeta_scPair_4_nonneg hs) (uBeta_scPair_5_nonneg hs)
    (uBeta_scPair_6_nonneg hs) (uBeta_scPair_7_nonneg hs)

/-! ### Test polynomial `scTail0` -/

private def uBeta_scTail0_0 (s : ℝ) : ℝ :=
  ((-133752654800828011 : ℝ) / 549316406250000 + (93023079709581149579 : ℝ) / 439453125000000000 *
    Real.sqrt 2) + ((-10718616535236181 : ℝ) / 29296875000000 + (58205906932484778779 : ℝ) /
    196875000000000000 * Real.sqrt 2) * s + ((-632769020151781 : ℝ) / 2250000000000 +
    (698410324295827 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 2
    + ((-53059602398 : ℝ) / 439453125 + (435247047684863 : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 3
    + ((-7965781421 : ℝ) / 281250000 + (32440777633 : ℝ) / 1757812500 * Real.sqrt 2) * s ^ 4
    + ((-1314863 : ℝ) / 390625 + (7724731523 : ℝ) / 2812500000 * Real.sqrt 2) * s ^ 5
    + ((-119533 : ℝ) / 750000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_0 s := by
  have hc0 : 0 ≤ ((-671834870985499205845565924775692166629287 : ℝ) /
      2250000000000000000000000000000000000000 + (93023079709581149579 : ℝ) / 439453125000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-31323540234109372613943872516324847421 : ℝ) /
      75000000000000000000000000000000000 + (58205906932484778779 : ℝ) / 196875000000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-3158407372985234199868078216918703 : ℝ) / 11250000000000000000000000000000 +
      (698410324295827 : ℝ) / 3515625000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-122990644182135070886480676947 : ℝ) / 1125000000000000000000000000 +
      (435247047684863 : ℝ) / 5625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-5867220193962204503540407 : ℝ) / 225000000000000000000000 + (32440777633 : ℝ) /
      1757812500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-9699104692625841527 : ℝ) / 2500000000000000000 + (7724731523 : ℝ) / 2812500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-254516191 : ℝ) / 750000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-343 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (343 : ℝ) / 25000 * (s + (16341 : ℝ) / 10000) * ((s + (3674 : ℝ) / 625) ^ 2 + ((699
      : ℝ) / 400) ^ 2) * ((s - (5787 : ℝ) / 2000) ^ 2 + ((4783 : ℝ) / 10000000) ^ 2) * ((s + (2757
      : ℝ) / 1000) ^ 2 + ((4523 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-671834870985499205845565924775692166629287 : ℝ) /
      2250000000000000000000000000000000000000 + (93023079709581149579 : ℝ) / 439453125000000000 *
      Real.sqrt 2) + ((-31323540234109372613943872516324847421 : ℝ) /
      75000000000000000000000000000000000 + (58205906932484778779 : ℝ) / 196875000000000000 *
      Real.sqrt 2) * s + ((-3158407372985234199868078216918703 : ℝ) /
      11250000000000000000000000000000 + (698410324295827 : ℝ) / 3515625000000 * Real.sqrt 2) *
      s ^ 2 + ((-122990644182135070886480676947 : ℝ) / 1125000000000000000000000000 +
      (435247047684863 : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 3 + ((-5867220193962204503540407
      : ℝ) / 225000000000000000000000 + (32440777633 : ℝ) / 1757812500 * Real.sqrt 2) * s ^ 4 +
      ((-9699104692625841527 : ℝ) / 2500000000000000000 + (7724731523 : ℝ) / 2812500000 *
      Real.sqrt 2) * s ^ 5
      + ((-254516191 : ℝ) / 750000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-343 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_0 s - (343 : ℝ) / 25000 * (s + (16341 : ℝ) / 10000) * ((s + (3674 : ℝ)
      / 625) ^ 2 + ((699 : ℝ) / 400) ^ 2) * ((s - (5787 : ℝ) / 2000) ^ 2 + ((4783 : ℝ) / 10000000) ^
      2) * ((s + (2757 : ℝ) / 1000) ^ 2 + ((4523 : ℝ) / 10000) ^ 2) =
      ((-671834870985499205845565924775692166629287 : ℝ) / 2250000000000000000000000000000000000000
      + (93023079709581149579 : ℝ) / 439453125000000000 * Real.sqrt 2) +
      ((-31323540234109372613943872516324847421 : ℝ) / 75000000000000000000000000000000000 +
      (58205906932484778779 : ℝ) / 196875000000000000 * Real.sqrt 2) * s +
      ((-3158407372985234199868078216918703 : ℝ) / 11250000000000000000000000000000 +
      (698410324295827 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 2 +
      ((-122990644182135070886480676947 : ℝ) / 1125000000000000000000000000 + (435247047684863 : ℝ)
      / 5625000000000 * Real.sqrt 2) * s ^ 3 + ((-5867220193962204503540407 : ℝ) /
      225000000000000000000000 + (32440777633 : ℝ) / 1757812500 * Real.sqrt 2) * s ^ 4 +
      ((-9699104692625841527 : ℝ) / 2500000000000000000 + (7724731523 : ℝ) / 2812500000 *
      Real.sqrt 2) * s ^ 5
      + ((-254516191 : ℝ) / 750000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-343 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_0
    ring
  linarith

private def uBeta_scTail0_1 (s : ℝ) : ℝ :=
  ((-8219888096086400253307 : ℝ) / 33645629882812500000 + (65258072016838999331 : ℝ) /
    307617187500000000 * Real.sqrt 2) + ((-10078414388525827861 : ℝ) / 27465820312500000 +
    (29178435356431313993 : ℝ) / 98437500000000000 * Real.sqrt 2) * s + ((-6936908393103714181 : ℝ)
    / 24609375000000000 + (24508102264358999 : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 2 +
    ((-310080282545429 : ℝ) / 2563476562500 + (3053267872940407 : ℝ) / 39375000000000 * Real.sqrt 2)
    * s ^ 3
    + ((-18615698126611 : ℝ) / 656250000000 + (90956877913 : ℝ) / 4921875000 * Real.sqrt 2) * s ^ 4
    + ((-5760775394 : ℝ) / 1708984375 + (21640402859 : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 5
    + ((-261853427 : ℝ) / 1640625000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_1 s := by
  have hc0 : 0 ≤ ((-164981444602094122898244777925855842451 : ℝ) /
      551250000000000000000000000000000000 + (65258072016838999331 : ℝ) / 307617187500000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2355676673619895557700580300420369 : ℝ) / 5625000000000000000000000000000 +
      (29178435356431313993 : ℝ) / 98437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1109102000415422639598912526603 : ℝ) / 3937500000000000000000000000 +
      (24508102264358999 : ℝ) / 123046875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-14382794084635686112136119 : ℝ) / 131250000000000000000000 + (3053267872940407
      : ℝ) / 39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-342477767656162907561 : ℝ) / 13125000000000000000 + (90956877913 : ℝ) /
      4921875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1698478421051421 : ℝ) / 437500000000000 + (21640402859 : ℝ) / 7875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-8907430727 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-337 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (337 : ℝ) / 25000 * (s + (16583 : ℝ) / 10000) * ((s + (15057 : ℝ) / 2500) ^ 2 +
      ((15123 : ℝ) / 10000) ^ 2) * ((s - (2901 : ℝ) / 1000) ^ 2 + ((2437 : ℝ) / 50000) ^ 2) * ((s +
      (13577 : ℝ) / 5000) ^ 2 + ((4507 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-164981444602094122898244777925855842451 : ℝ) /
      551250000000000000000000000000000000 + (65258072016838999331 : ℝ) / 307617187500000000 *
      Real.sqrt 2) + ((-2355676673619895557700580300420369 : ℝ) / 5625000000000000000000000000000 +
      (29178435356431313993 : ℝ) / 98437500000000000 * Real.sqrt 2) * s +
      ((-1109102000415422639598912526603 : ℝ) / 3937500000000000000000000000 + (24508102264358999
      : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 2 + ((-14382794084635686112136119 : ℝ) /
      131250000000000000000000 + (3053267872940407 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-342477767656162907561 : ℝ) / 13125000000000000000 + (90956877913 : ℝ) / 4921875000 *
      Real.sqrt 2) * s ^ 4 + ((-1698478421051421 : ℝ) / 437500000000000 + (21640402859 : ℝ) /
      7875000000 * Real.sqrt 2) * s ^ 5
      + ((-8907430727 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-337 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_1 s - (337 : ℝ) / 25000 * (s + (16583 : ℝ) / 10000) * ((s + (15057 : ℝ)
      / 2500) ^ 2 + ((15123 : ℝ) / 10000) ^ 2) * ((s - (2901 : ℝ) / 1000) ^ 2 + ((2437 : ℝ) / 50000)
      ^ 2) * ((s + (13577 : ℝ) / 5000) ^ 2 + ((4507 : ℝ) / 10000) ^ 2) =
      ((-164981444602094122898244777925855842451 : ℝ) / 551250000000000000000000000000000000 +
      (65258072016838999331 : ℝ) / 307617187500000000 * Real.sqrt 2) +
      ((-2355676673619895557700580300420369 : ℝ) / 5625000000000000000000000000000 +
      (29178435356431313993 : ℝ) / 98437500000000000 * Real.sqrt 2) * s +
      ((-1109102000415422639598912526603 : ℝ) / 3937500000000000000000000000 + (24508102264358999
      : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 2 + ((-14382794084635686112136119 : ℝ) /
      131250000000000000000000 + (3053267872940407 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-342477767656162907561 : ℝ) / 13125000000000000000 + (90956877913 : ℝ) / 4921875000 *
      Real.sqrt 2) * s ^ 4 + ((-1698478421051421 : ℝ) / 437500000000000 + (21640402859 : ℝ) /
      7875000000 * Real.sqrt 2) * s ^ 5
      + ((-8907430727 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-337 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_1
    ring
  linarith

private def uBeta_scTail0_2 (s : ℝ) : ℝ :=
  ((-12371260383212445654931 : ℝ) / 50468444824218750000 + (1226259412779464601252803 : ℝ) /
    5767822265625000000000 * Real.sqrt 2) + ((-141515056819952744093 : ℝ) / 384521484375000000 +
    (109702970544528318996181 : ℝ) / 369140625000000000000 * Real.sqrt 2) * s +
    ((-1986555984935844637 : ℝ) / 7031250000000000 + (15357495341605507607 : ℝ) / 76904296875000000
    * Real.sqrt 2) * s ^ 2 + ((-93194118681851 : ℝ) / 769042968750 + (5737163500599636389 : ℝ) /
    73828125000000000 * Real.sqrt 2) * s ^ 3 + ((-139834412191253 : ℝ) / 4921875000000 +
    (142312240639217 : ℝ) / 7690429687500 * Real.sqrt 2) * s ^ 4
    + ((-5769025163 : ℝ) / 1708984375 + (33830594821747 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
    + ((-524456833 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_2 s := by
  have hc0 : 0 ≤ ((-397190367776264187033181261003925289223 : ℝ) /
      1323000000000000000000000000000000000 + (1226259412779464601252803 : ℝ) /
      5767822265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-13225669037056731421159307675194453 : ℝ) / 31500000000000000000000000000000 +
      (109702970544528318996181 : ℝ) / 369140625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-317478514025432092499017507303 : ℝ) / 1125000000000000000000000000 +
      (15357495341605507607 : ℝ) / 76904296875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-17295915338641639386528931 : ℝ) / 157500000000000000000000 +
      (5737163500599636389 : ℝ) / 73828125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-4119208420829488419151 : ℝ) / 157500000000000000000 + (142312240639217 : ℝ) /
      7690429687500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-6797196745481837 : ℝ) / 1750000000000000 + (33830594821747 : ℝ) / 12304687500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-8898715229 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-339 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (339 : ℝ) / 25000 * (s + (3287 : ℝ) / 2000) * ((s + (59323 : ℝ) / 10000) ^ 2 + ((797
      : ℝ) / 500) ^ 2) * ((s - (2901 : ℝ) / 1000) ^ 2 + ((1137 : ℝ) / 100000) ^ 2) * ((s + (27533
      : ℝ) / 10000) ^ 2 + ((2257 : ℝ) / 5000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-397190367776264187033181261003925289223 : ℝ) /
      1323000000000000000000000000000000000 + (1226259412779464601252803 : ℝ) /
      5767822265625000000000 * Real.sqrt 2) + ((-13225669037056731421159307675194453 : ℝ) /
      31500000000000000000000000000000 + (109702970544528318996181 : ℝ) / 369140625000000000000 *
      Real.sqrt 2) * s + ((-317478514025432092499017507303 : ℝ) / 1125000000000000000000000000 +
      (15357495341605507607 : ℝ) / 76904296875000000 * Real.sqrt 2) * s ^ 2 +
      ((-17295915338641639386528931 : ℝ) / 157500000000000000000000 + (5737163500599636389 : ℝ) /
      73828125000000000 * Real.sqrt 2) * s ^ 3 + ((-4119208420829488419151 : ℝ) /
      157500000000000000000 + (142312240639217 : ℝ) / 7690429687500 * Real.sqrt 2) * s ^ 4 +
      ((-6797196745481837 : ℝ) / 1750000000000000 + (33830594821747 : ℝ) / 12304687500000 *
      Real.sqrt 2) * s ^ 5
      + ((-8898715229 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-339 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_2 s - (339 : ℝ) / 25000 * (s + (3287 : ℝ) / 2000) * ((s + (59323 : ℝ) /
      10000) ^ 2 + ((797 : ℝ) / 500) ^ 2) * ((s - (2901 : ℝ) / 1000) ^ 2 + ((1137 : ℝ) / 100000) ^
      2) * ((s + (27533 : ℝ) / 10000) ^ 2 + ((2257 : ℝ) / 5000) ^ 2) =
      ((-397190367776264187033181261003925289223 : ℝ) / 1323000000000000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 5767822265625000000000 * Real.sqrt 2) +
      ((-13225669037056731421159307675194453 : ℝ) / 31500000000000000000000000000000 +
      (109702970544528318996181 : ℝ) / 369140625000000000000 * Real.sqrt 2) * s +
      ((-317478514025432092499017507303 : ℝ) / 1125000000000000000000000000 + (15357495341605507607
      : ℝ) / 76904296875000000 * Real.sqrt 2) * s ^ 2 + ((-17295915338641639386528931 : ℝ) /
      157500000000000000000000 + (5737163500599636389 : ℝ) / 73828125000000000 * Real.sqrt 2) *
      s ^ 3 + ((-4119208420829488419151 : ℝ) / 157500000000000000000 + (142312240639217 : ℝ) /
      7690429687500 * Real.sqrt 2) * s ^ 4 + ((-6797196745481837 : ℝ) / 1750000000000000 +
      (33830594821747 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-8898715229 : ℝ) / 26250000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-339 : ℝ) / 25000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_2
    ring
  linarith

private def uBeta_scTail0_3 (s : ℝ) : ℝ :=
  ((-10344008606375529337755313 : ℝ) / 42057037353515625000000 + (102411637007530797489631 : ℝ) /
    480651855468750000000 * Real.sqrt 2) + ((-22177126975547872142639 : ℝ) / 60081481933593750000 +
    (6546880443665531147227 : ℝ) / 21972656250000000000 * Real.sqrt 2) * s +
    ((-3629699980483942465871 : ℝ) / 12817382812500000000 + (15397520250581434757 : ℝ) /
    76904296875000000 * Real.sqrt 2) * s ^ 2 + ((-2917637714107299227 : ℝ) / 24032592773437500 +
    (638830692106759927 : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3 + ((-875320025010772657 : ℝ)
    / 30761718750000000 + (285009517689677 : ℝ) / 15380859375000 * Real.sqrt 2) * s ^ 4
    + ((-5777274932 : ℝ) / 1708984375 + (67696192953607 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-131301703 : ℝ) / 820312500 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_3 s := by
  have hc0 : 0 ≤
      ((-6635054227627885672271692895854187900000000000000000102090883475659351681558734375519 : ℝ)
      / 22050000000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 480651855468750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤
      ((-1326077431309115869766057661379300000000000000000000023808334428163549350729658197 : ℝ) /
      3150000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (6546880443665531147227 : ℝ) / 21972656250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-14858829214126083177551258180000000000000000000000000243786344675286704268159
      : ℝ) / 52500000000000000000000000000000000000000000000000000000000000000000000000 +
      (15397520250581434757 : ℝ) / 76904296875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-866606536266389765721013000000000000000000000000000010593132552738203013 : ℝ) /
      7875000000000000000000000000000000000000000000000000000000000000000000 + (638830692106759927
      : ℝ) / 8203125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-164920427958324823061600000000000000000000000000000001158779509256187 : ℝ) /
      6300000000000000000000000000000000000000000000000000000000000000000 + (285009517689677 : ℝ) /
      15380859375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-544105202352052000000000000000000000000000000000000001366184001 : ℝ) /
      140000000000000000000000000000000000000000000000000000000000000 + (67696192953607 : ℝ) /
      24609375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1113179197 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-687 : ℝ) / 50000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (687 : ℝ) / 50000 * (s + (8293 : ℝ) / 5000) * ((s + (58937 : ℝ) / 10000) ^ 2 +
      ((18489 : ℝ) / 10000) ^ 2) * ((s - (5807 : ℝ) / 2000) ^ 2 + ((533 : ℝ) /
      20000000000000000000000000000) ^ 2) * ((s + (27013 : ℝ) / 10000) ^ 2 + ((4477 : ℝ) / 10000) ^
      2) := by
    positivity
  have hrem : 0 ≤
      ((-6635054227627885672271692895854187900000000000000000102090883475659351681558734375519 : ℝ)
      / 22050000000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 480651855468750000000 * Real.sqrt 2) +
      ((-1326077431309115869766057661379300000000000000000000023808334428163549350729658197 : ℝ) /
      3150000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (6546880443665531147227 : ℝ) / 21972656250000000000 * Real.sqrt 2) * s +
      ((-14858829214126083177551258180000000000000000000000000243786344675286704268159 : ℝ) /
      52500000000000000000000000000000000000000000000000000000000000000000000000 +
      (15397520250581434757 : ℝ) / 76904296875000000 * Real.sqrt 2) * s ^ 2 +
      ((-866606536266389765721013000000000000000000000000000010593132552738203013 : ℝ) /
      7875000000000000000000000000000000000000000000000000000000000000000000 + (638830692106759927
      : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-164920427958324823061600000000000000000000000000000001158779509256187 : ℝ) /
      6300000000000000000000000000000000000000000000000000000000000000000 + (285009517689677 : ℝ) /
      15380859375000 * Real.sqrt 2) * s ^ 4 +
      ((-544105202352052000000000000000000000000000000000000001366184001 : ℝ) /
      140000000000000000000000000000000000000000000000000000000000000 + (67696192953607 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-1113179197 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-687 : ℝ) / 50000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_3 s - (687 : ℝ) / 50000 * (s + (8293 : ℝ) / 5000) * ((s + (58937 : ℝ) /
      10000) ^ 2 + ((18489 : ℝ) / 10000) ^ 2) * ((s - (5807 : ℝ) / 2000) ^ 2 + ((533 : ℝ) /
      20000000000000000000000000000) ^ 2) * ((s + (27013 : ℝ) / 10000) ^ 2 + ((4477 : ℝ) / 10000) ^
      2) = ((-6635054227627885672271692895854187900000000000000000102090883475659351681558734375519
      : ℝ) / 22050000000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 480651855468750000000 * Real.sqrt 2) +
      ((-1326077431309115869766057661379300000000000000000000023808334428163549350729658197 : ℝ) /
      3150000000000000000000000000000000000000000000000000000000000000000000000000000 +
      (6546880443665531147227 : ℝ) / 21972656250000000000 * Real.sqrt 2) * s +
      ((-14858829214126083177551258180000000000000000000000000243786344675286704268159 : ℝ) /
      52500000000000000000000000000000000000000000000000000000000000000000000000 +
      (15397520250581434757 : ℝ) / 76904296875000000 * Real.sqrt 2) * s ^ 2 +
      ((-866606536266389765721013000000000000000000000000000010593132552738203013 : ℝ) /
      7875000000000000000000000000000000000000000000000000000000000000000000 + (638830692106759927
      : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-164920427958324823061600000000000000000000000000000001158779509256187 : ℝ) /
      6300000000000000000000000000000000000000000000000000000000000000000 + (285009517689677 : ℝ) /
      15380859375000 * Real.sqrt 2) * s ^ 4 +
      ((-544105202352052000000000000000000000000000000000000001366184001 : ℝ) /
      140000000000000000000000000000000000000000000000000000000000000 + (67696192953607 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-1113179197 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-687 : ℝ) / 50000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_3
    ring
  linarith

private def uBeta_scTail0_4 (s : ℝ) : ℝ :=
  ((-5189367678584929964423569 : ℝ) / 21028518676757812500000 + (256589495832354519641981317 : ℝ) /
    1201629638671875000000000 * Real.sqrt 2) + ((-3558836834721764515513 : ℝ) / 9613037109375000000
    + (114867705636508192757174959 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
    ((-14552380377057693966833 : ℝ) / 51269531250000000000 + (48242621158261851849649 : ℝ) /
    240325927734375000000 * Real.sqrt 2) * s ^ 2 + ((-730741798223774227 : ℝ) / 6008148193359375 +
    (2000630367544420095451 : ℝ) / 25634765625000000000 * Real.sqrt 2) * s ^ 3 +
    ((-219168924672197657 : ℝ) / 7690429687500000 + (20385382336561 : ℝ) / 1098632812500 *
    Real.sqrt 2) * s ^ 4
    + ((-5785524701 : ℝ) / 1708984375 + (4837947776051 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
    + ((-525956791 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_4 s := by
  have hc0 : 0 ≤ ((-83129504773093084371243850990900709369 : ℝ) /
      275625000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      1201629638671875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-265926756871624847523721360294183657 : ℝ) / 630000000000000000000000000000000 +
      (114867705636508192757174959 : ℝ) / 384521484375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-14897954569827407624032719049493 : ℝ) / 52500000000000000000000000000 +
      (48242621158261851849649 : ℝ) / 240325927734375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-10857069385468867273784413 : ℝ) / 98437500000000000000000 +
      (2000630367544420095451 : ℝ) / 25634765625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-82577519999684461354889 : ℝ) / 3150000000000000000000 + (20385382336561 : ℝ) /
      1098632812500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-544434963094507273 : ℝ) / 140000000000000000 + (4837947776051 : ℝ) /
      1757812500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1113552541 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (271 : ℝ) / 20000 * (s + (206 : ℝ) / 125) * ((s + (59633 : ℝ) / 10000) ^ 2 + ((15613
      : ℝ) / 10000) ^ 2) * ((s - (14537 : ℝ) / 5000) ^ 2 + ((2353 : ℝ) / 1000000) ^ 2) * ((s +
      (27281 : ℝ) / 10000) ^ 2 + ((4487 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-83129504773093084371243850990900709369 : ℝ) /
      275625000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      1201629638671875000000000 * Real.sqrt 2) + ((-265926756871624847523721360294183657 : ℝ) /
      630000000000000000000000000000000 + (114867705636508192757174959 : ℝ) /
      384521484375000000000000 * Real.sqrt 2) * s + ((-14897954569827407624032719049493 : ℝ) /
      52500000000000000000000000000 + (48242621158261851849649 : ℝ) / 240325927734375000000 *
      Real.sqrt 2) * s ^ 2 + ((-10857069385468867273784413 : ℝ) / 98437500000000000000000 +
      (2000630367544420095451 : ℝ) / 25634765625000000000 * Real.sqrt 2) * s ^ 3 +
      ((-82577519999684461354889 : ℝ) / 3150000000000000000000 + (20385382336561 : ℝ) /
      1098632812500 * Real.sqrt 2) * s ^ 4 + ((-544434963094507273 : ℝ) / 140000000000000000 +
      (4837947776051 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-1113552541 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_4 s - (271 : ℝ) / 20000 * (s + (206 : ℝ) / 125) * ((s + (59633 : ℝ) /
      10000) ^ 2 + ((15613 : ℝ) / 10000) ^ 2) * ((s - (14537 : ℝ) / 5000) ^ 2 + ((2353 : ℝ) /
      1000000) ^ 2) * ((s + (27281 : ℝ) / 10000) ^ 2 + ((4487 : ℝ) / 10000) ^ 2) =
      ((-83129504773093084371243850990900709369 : ℝ) / 275625000000000000000000000000000000 +
      (256589495832354519641981317 : ℝ) / 1201629638671875000000000 * Real.sqrt 2) +
      ((-265926756871624847523721360294183657 : ℝ) / 630000000000000000000000000000000 +
      (114867705636508192757174959 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
      ((-14897954569827407624032719049493 : ℝ) / 52500000000000000000000000000 +
      (48242621158261851849649 : ℝ) / 240325927734375000000 * Real.sqrt 2) * s ^ 2 +
      ((-10857069385468867273784413 : ℝ) / 98437500000000000000000 + (2000630367544420095451 : ℝ) /
      25634765625000000000 * Real.sqrt 2) * s ^ 3 + ((-82577519999684461354889 : ℝ) /
      3150000000000000000000 + (20385382336561 : ℝ) / 1098632812500 * Real.sqrt 2) * s ^ 4 +
      ((-544434963094507273 : ℝ) / 140000000000000000 + (4837947776051 : ℝ) / 1757812500000 *
      Real.sqrt 2) * s ^ 5
      + ((-1113552541 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_4
    ring
  linarith

private def uBeta_scTail0_5 (s : ℝ) : ℝ :=
  ((-2440679128484196890203289611 : ℝ) / 9857118129730224609375000 + (385727892648917055654507739
    : ℝ) / 1802444458007812500000000 * Real.sqrt 2) + ((-1115426902633551062277613 : ℝ) /
    3004074096679687500000 + (172748735203165062036671089 : ℝ) / 576782226562500000000000 *
    Real.sqrt 2) * s + ((-182325571479007190237261 : ℝ) / 640869140625000000000 +
    (9673656894568147005899 : ℝ) / 48065185546875000000 * Real.sqrt 2) * s ^ 2 +
    ((-585660934660914079 : ℝ) / 4806518554687500 + (3608863250671956927809 : ℝ) /
    46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-175606419957392189 : ℝ) / 6152343750000000 +
    (57156397268993 : ℝ) / 3076171875000 * Real.sqrt 2) * s ^ 4
    + ((-1158754894 : ℝ) / 341796875 + (13553283475363 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-52670677 : ℝ) / 328125000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_5 s := by
  have hc0 : 0 ≤ ((-15962171426519715118444194205322784677 : ℝ) /
      52920000000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      1802444458007812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-533248298679122933218341902266801 : ℝ) / 1260000000000000000000000000000 +
      (172748735203165062036671089 : ℝ) / 576782226562500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-2988079649814440609256689171 : ℝ) / 10500000000000000000000000 +
      (9673656894568147005899 : ℝ) / 48065185546875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-10879813305226510453259 : ℝ) / 98437500000000000000 + (3608863250671956927809
      : ℝ) / 46142578125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-661503044455302586169 : ℝ) / 25200000000000000000 + (57156397268993 : ℝ) /
      3076171875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-217890088799713 : ℝ) / 56000000000000 + (13553283475363 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-7137464953 : ℝ) / 21000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (11 : ℝ) / 800 * (s + (15909 : ℝ) / 10000) * ((s + (58779 : ℝ) / 10000) ^ 2 + ((3457
      : ℝ) / 2000) ^ 2) * ((s - (29061 : ℝ) / 10000) ^ 2 + ((1517 : ℝ) / 100000) ^ 2) * ((s + (27549
      : ℝ) / 10000) ^ 2 + ((4477 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-15962171426519715118444194205322784677 : ℝ) /
      52920000000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      1802444458007812500000000 * Real.sqrt 2) + ((-533248298679122933218341902266801 : ℝ) /
      1260000000000000000000000000000 + (172748735203165062036671089 : ℝ) / 576782226562500000000000
      * Real.sqrt 2) * s + ((-2988079649814440609256689171 : ℝ) / 10500000000000000000000000 +
      (9673656894568147005899 : ℝ) / 48065185546875000000 * Real.sqrt 2) * s ^ 2 +
      ((-10879813305226510453259 : ℝ) / 98437500000000000000 + (3608863250671956927809 : ℝ) /
      46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-661503044455302586169 : ℝ) /
      25200000000000000000 + (57156397268993 : ℝ) / 3076171875000 * Real.sqrt 2) * s ^ 4 +
      ((-217890088799713 : ℝ) / 56000000000000 + (13553283475363 : ℝ) / 4921875000000 * Real.sqrt 2)
      * s ^ 5 + ((-7137464953 : ℝ) / 21000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_5 s - (11 : ℝ) / 800 * (s + (15909 : ℝ) / 10000) * ((s + (58779 : ℝ) /
      10000) ^ 2 + ((3457 : ℝ) / 2000) ^ 2) * ((s - (29061 : ℝ) / 10000) ^ 2 + ((1517 : ℝ) / 100000)
      ^ 2) * ((s + (27549 : ℝ) / 10000) ^ 2 + ((4477 : ℝ) / 10000) ^ 2) =
      ((-15962171426519715118444194205322784677 : ℝ) / 52920000000000000000000000000000000 +
      (385727892648917055654507739 : ℝ) / 1802444458007812500000000 * Real.sqrt 2) +
      ((-533248298679122933218341902266801 : ℝ) / 1260000000000000000000000000000 +
      (172748735203165062036671089 : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s +
      ((-2988079649814440609256689171 : ℝ) / 10500000000000000000000000 + (9673656894568147005899
      : ℝ) / 48065185546875000000 * Real.sqrt 2) * s ^ 2 + ((-10879813305226510453259 : ℝ) /
      98437500000000000000 + (3608863250671956927809 : ℝ) / 46142578125000000000 * Real.sqrt 2) *
      s ^ 3 + ((-661503044455302586169 : ℝ) / 25200000000000000000 + (57156397268993 : ℝ) /
      3076171875000 * Real.sqrt 2) * s ^ 4 + ((-217890088799713 : ℝ) / 56000000000000 +
      (13553283475363 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-7137464953 : ℝ) / 21000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_5
    ring
  linarith

private def uBeta_scTail0_6 (s : ℝ) : ℝ :=
  ((-2612123939115530055969046627 : ℝ) / 10514259338378906250000000 +
    (161072748665527826627049698489 : ℝ) / 751018524169921875000000000 * Real.sqrt 2) +
    ((-2237455118305306938799981 : ℝ) / 6008148193359375000000 + (72165477174105084766103863499 : ℝ)
    / 240325927734375000000000000 * Real.sqrt 2) * s + ((-1096484718142435580455271 : ℝ) /
    3845214843750000000000 + (9698848226949021273947 : ℝ) / 48065185546875000000 * Real.sqrt 2) *
    s ^ 2 + ((-97788339448968443 : ℝ) / 801086425781250 + (1205536139264548184059 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-9770991454031771 : ℝ) / 341796875000000 +
    (28616941858901 : ℝ) / 1538085937500 * Real.sqrt 2) * s ^ 4
    + ((-5802024239 : ℝ) / 1708984375 + (6780163848991 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
    + ((-527456749 : ℝ) / 3281250000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_6 s := by
  have hc0 : 0 ≤ ((-1669969563788532837384357158397736544957 : ℝ) /
      5512500000000000000000000000000000000 + (161072748665527826627049698489 : ℝ) /
      751018524169921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1336584671087432737330621084320277913 : ℝ) / 3150000000000000000000000000000000
      + (72165477174105084766103863499 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-179689719602983414379628674046449 : ℝ) / 630000000000000000000000000000 +
      (9698848226949021273947 : ℝ) / 48065185546875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-3721863870844016539090750499 : ℝ) / 33600000000000000000000000 +
      (1205536139264548184059 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-18403907414969184584561 : ℝ) / 700000000000000000000 + (28616941858901 : ℝ) /
      1538085937500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-2180038970443601773 : ℝ) / 560000000000000000 + (6780163848991 : ℝ) /
      2460937500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-17842884859 : ℝ) / 52500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (11 : ℝ) / 800 * (s + (2039 : ℝ) / 1250) * ((s + (7343 : ℝ) / 1250) ^ 2 + ((4287
      : ℝ) / 2500) ^ 2) * ((s - (5819 : ℝ) / 2000) ^ 2 + ((1007 : ℝ) / 10000000) ^ 2) * ((s + (1708
      : ℝ) / 625) ^ 2 + ((889 : ℝ) / 2000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1669969563788532837384357158397736544957 : ℝ) /
      5512500000000000000000000000000000000 + (161072748665527826627049698489 : ℝ) /
      751018524169921875000000000 * Real.sqrt 2) + ((-1336584671087432737330621084320277913 : ℝ) /
      3150000000000000000000000000000000 + (72165477174105084766103863499 : ℝ) /
      240325927734375000000000000 * Real.sqrt 2) * s + ((-179689719602983414379628674046449 : ℝ) /
      630000000000000000000000000000 + (9698848226949021273947 : ℝ) / 48065185546875000000 *
      Real.sqrt 2) * s ^ 2 + ((-3721863870844016539090750499 : ℝ) / 33600000000000000000000000 +
      (1205536139264548184059 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-18403907414969184584561 : ℝ) / 700000000000000000000 + (28616941858901 : ℝ) / 1538085937500
      * Real.sqrt 2) * s ^ 4 + ((-2180038970443601773 : ℝ) / 560000000000000000 + (6780163848991
      : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-17842884859 : ℝ) / 52500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_6 s - (11 : ℝ) / 800 * (s + (2039 : ℝ) / 1250) * ((s + (7343 : ℝ) /
      1250) ^ 2 + ((4287 : ℝ) / 2500) ^ 2) * ((s - (5819 : ℝ) / 2000) ^ 2 + ((1007 : ℝ) / 10000000)
      ^ 2) * ((s + (1708 : ℝ) / 625) ^ 2 + ((889 : ℝ) / 2000) ^ 2) =
      ((-1669969563788532837384357158397736544957 : ℝ) / 5512500000000000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 751018524169921875000000000 * Real.sqrt 2) +
      ((-1336584671087432737330621084320277913 : ℝ) / 3150000000000000000000000000000000 +
      (72165477174105084766103863499 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) * s +
      ((-179689719602983414379628674046449 : ℝ) / 630000000000000000000000000000 +
      (9698848226949021273947 : ℝ) / 48065185546875000000 * Real.sqrt 2) * s ^ 2 +
      ((-3721863870844016539090750499 : ℝ) / 33600000000000000000000000 + (1205536139264548184059
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-18403907414969184584561 : ℝ) /
      700000000000000000000 + (28616941858901 : ℝ) / 1538085937500 * Real.sqrt 2) * s ^ 4 +
      ((-2180038970443601773 : ℝ) / 560000000000000000 + (6780163848991 : ℝ) / 2460937500000 *
      Real.sqrt 2) * s ^ 5
      + ((-17842884859 : ℝ) / 52500000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-11 : ℝ) / 800 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_6
    ring
  linarith

private def uBeta_scTail0_7 (s : ℝ) : ℝ :=
  ((-668592484662153275178472521619 : ℝ) / 2682209014892578125000000000 +
    (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) +
    ((-3339400343610272185343 : ℝ) / 8940696716308593750 + (2261025935546143931438556449 : ℝ) /
    7510185241699218750000000 * Real.sqrt 2) * s + ((-4906350081701120935639 : ℝ) /
    17166137695312500000 + (1389156901574828378399 : ℝ) / 6866455078125000000 * Real.sqrt 2) * s ^ 2
    + ((-83971535757767977 : ℝ) / 686645507812500 + (172589055734303095103 : ℝ) /
    2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-25164202699258907 : ℝ) / 878906250000000 +
    (40936807063427 : ℝ) / 2197265625000 * Real.sqrt 2) * s ^ 4
    + ((-830039144 : ℝ) / 244140625 + (9690990314857 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-9432263 : ℝ) / 58593750 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail0_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail0_7 s := by
  have hc0 : 0 ≤ ((-6827980077180867465845172421952547617 : ℝ) / 22500000000000000000000000000000000
      + (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-159541575540486870838297256016467 : ℝ) / 375000000000000000000000000000 +
      (2261025935546143931438556449 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-128749103557278016763781572671 : ℝ) / 450000000000000000000000000 +
      (1389156901574828378399 : ℝ) / 6866455078125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-4996244639056999634967097 : ℝ) / 45000000000000000000000 +
      (172589055734303095103 : ℝ) / 2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-59209706308933671887 : ℝ) / 2250000000000000000 + (40936807063427 : ℝ) /
      2197265625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-48690888936829 : ℝ) / 12500000000000 + (9690990314857 : ℝ) / 3515625000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-5099815403 : ℝ) / 15000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (271 : ℝ) / 20000 * (s + (3259 : ℝ) / 2000) * ((s + (59801 : ℝ) / 10000) ^ 2 + ((909
      : ℝ) / 625) ^ 2) * ((s - (583 : ℝ) / 200) ^ 2 + ((1739 : ℝ) / 50000) ^ 2) * ((s + (27257 : ℝ)
      / 10000) ^ 2 + ((4427 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-6827980077180867465845172421952547617 : ℝ) /
      22500000000000000000000000000000000 + (720655445656078361022717277 : ℝ) /
      3352761268615722656250000 * Real.sqrt 2) + ((-159541575540486870838297256016467 : ℝ) /
      375000000000000000000000000000 + (2261025935546143931438556449 : ℝ) /
      7510185241699218750000000 * Real.sqrt 2) * s + ((-128749103557278016763781572671 : ℝ) /
      450000000000000000000000000 + (1389156901574828378399 : ℝ) / 6866455078125000000 *
      Real.sqrt 2) * s ^ 2 + ((-4996244639056999634967097 : ℝ) / 45000000000000000000000 +
      (172589055734303095103 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3 +
      ((-59209706308933671887 : ℝ) / 2250000000000000000 + (40936807063427 : ℝ) / 2197265625000 *
      Real.sqrt 2) * s ^ 4 + ((-48690888936829 : ℝ) / 12500000000000 + (9690990314857 : ℝ) /
      3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-5099815403 : ℝ) / 15000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail0_7 s - (271 : ℝ) / 20000 * (s + (3259 : ℝ) / 2000) * ((s + (59801 : ℝ) /
      10000) ^ 2 + ((909 : ℝ) / 625) ^ 2) * ((s - (583 : ℝ) / 200) ^ 2 + ((1739 : ℝ) / 50000) ^ 2) *
      ((s + (27257 : ℝ) / 10000) ^ 2 + ((4427 : ℝ) / 10000) ^ 2) =
      ((-6827980077180867465845172421952547617 : ℝ) / 22500000000000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) +
      ((-159541575540486870838297256016467 : ℝ) / 375000000000000000000000000000 +
      (2261025935546143931438556449 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-128749103557278016763781572671 : ℝ) / 450000000000000000000000000 + (1389156901574828378399
      : ℝ) / 6866455078125000000 * Real.sqrt 2) * s ^ 2 + ((-4996244639056999634967097 : ℝ) /
      45000000000000000000000 + (172589055734303095103 : ℝ) / 2197265625000000000 * Real.sqrt 2) *
      s ^ 3 + ((-59209706308933671887 : ℝ) / 2250000000000000000 + (40936807063427 : ℝ) /
      2197265625000 * Real.sqrt 2) * s ^ 4 + ((-48690888936829 : ℝ) / 12500000000000 +
      (9690990314857 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-5099815403 : ℝ) / 15000000000 + (18843 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6
      + ((-271 : ℝ) / 20000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail0_7
    ring
  linarith

private theorem u_scTail0_bern (v s : ℝ) :
    uScTailB 0 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_scTail0_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_scTail0_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_scTail0_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_scTail0_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_scTail0_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_scTail0_5 s + 7 * v ^ 6 * (1 - v) * uBeta_scTail0_6 s
      + v ^ 7 * uBeta_scTail0_7 s
      := by
  unfold uScTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_scTail0_0 uBeta_scTail0_1
    uBeta_scTail0_2 uBeta_scTail0_3 uBeta_scTail0_4 uBeta_scTail0_5 uBeta_scTail0_6 uBeta_scTail0_7
  ring

private theorem u_scTail0_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uScTailB 0 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_scTail0_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_scTail0_0_nonneg hs) (uBeta_scTail0_1_nonneg hs) (uBeta_scTail0_2_nonneg hs)
    (uBeta_scTail0_3_nonneg hs) (uBeta_scTail0_4_nonneg hs) (uBeta_scTail0_5_nonneg hs)
    (uBeta_scTail0_6_nonneg hs) (uBeta_scTail0_7_nonneg hs)

/-! ### Test polynomial `scTail1` -/

private def uBeta_scTail1_0 (s : ℝ) : ℝ :=
  ((-133752654800828011 : ℝ) / 183105468750000 + (93023079709581149579 : ℝ) / 146484375000000000 *
    Real.sqrt 2) + ((-96426819327029089 : ℝ) / 87890625000000 + (872697137297535206101 : ℝ) /
    984375000000000000 * Real.sqrt 2) * s + ((-9352689403426603 : ℝ) / 11250000000000 +
    (45746920455285389 : ℝ) / 78125000000000 * Real.sqrt 2) * s ^ 2 + ((-6429107292719 : ℝ) /
    18750000000 + (618839405859799 : ℝ) / 2812500000000 * Real.sqrt 2) * s ^ 3
    + ((-167354867669 : ℝ) / 2250000000 + (1383354964777 : ℝ) / 28125000000 * Real.sqrt 2) * s ^ 4
    + ((-24600847 : ℝ) / 3125000 + (37007562503 : ℝ) / 5625000000 * Real.sqrt 2) * s ^ 5
    + ((-80123 : ℝ) / 250000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_0 s := by
  have hc0 : 0 ≤ ((-106979276204920040372654704267837909 : ℝ) / 120000000000000000000000000000000 +
      (93023079709581149579 : ℝ) / 146484375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-112683194278071577689136364680249 : ℝ) / 90000000000000000000000000000 +
      (872697137297535206101 : ℝ) / 984375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-298106296860299363595140984567 : ℝ) / 360000000000000000000000000 +
      (45746920455285389 : ℝ) / 78125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-3729667548619353931091957 : ℝ) / 12000000000000000000000 + (618839405859799 : ℝ)
      / 2812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-50042577048650198467 : ℝ) / 720000000000000000 + (1383354964777 : ℝ) /
      28125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-74255658888919 : ℝ) / 8000000000000 + (37007562503 : ℝ) / 5625000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-695152763 : ℝ) / 1000000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2279 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2279 : ℝ) / 100000 * (s + (21061 : ℝ) / 5000) * (s + (4733 : ℝ) / 2000) * (s +
      (7237 : ℝ) / 5000) * ((s + (18091 : ℝ) / 2500) ^ 2 + ((9929 : ℝ) / 10000) ^ 2) * ((s - (3787
      : ℝ) / 1250) ^ 2 + ((521 : ℝ) / 20000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-106979276204920040372654704267837909 : ℝ) / 120000000000000000000000000000000 +
      (93023079709581149579 : ℝ) / 146484375000000000 * Real.sqrt 2) +
      ((-112683194278071577689136364680249 : ℝ) / 90000000000000000000000000000 +
      (872697137297535206101 : ℝ) / 984375000000000000 * Real.sqrt 2) * s +
      ((-298106296860299363595140984567 : ℝ) / 360000000000000000000000000 + (45746920455285389 : ℝ)
      / 78125000000000 * Real.sqrt 2) * s ^ 2 + ((-3729667548619353931091957 : ℝ) /
      12000000000000000000000 + (618839405859799 : ℝ) / 2812500000000 * Real.sqrt 2) * s ^ 3 +
      ((-50042577048650198467 : ℝ) / 720000000000000000 + (1383354964777 : ℝ) / 28125000000 *
      Real.sqrt 2) * s ^ 4 + ((-74255658888919 : ℝ) / 8000000000000 + (37007562503 : ℝ) / 5625000000
      * Real.sqrt 2) * s ^ 5
      + ((-695152763 : ℝ) / 1000000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-2279 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_0 s - (2279 : ℝ) / 100000 * (s + (21061 : ℝ) / 5000) * (s + (4733 : ℝ)
      / 2000) * (s + (7237 : ℝ) / 5000) * ((s + (18091 : ℝ) / 2500) ^ 2 + ((9929 : ℝ) / 10000) ^ 2)
      * ((s - (3787 : ℝ) / 1250) ^ 2 + ((521 : ℝ) / 20000) ^ 2) =
      ((-106979276204920040372654704267837909 : ℝ) / 120000000000000000000000000000000 +
      (93023079709581149579 : ℝ) / 146484375000000000 * Real.sqrt 2) +
      ((-112683194278071577689136364680249 : ℝ) / 90000000000000000000000000000 +
      (872697137297535206101 : ℝ) / 984375000000000000 * Real.sqrt 2) * s +
      ((-298106296860299363595140984567 : ℝ) / 360000000000000000000000000 + (45746920455285389 : ℝ)
      / 78125000000000 * Real.sqrt 2) * s ^ 2 + ((-3729667548619353931091957 : ℝ) /
      12000000000000000000000 + (618839405859799 : ℝ) / 2812500000000 * Real.sqrt 2) * s ^ 3 +
      ((-50042577048650198467 : ℝ) / 720000000000000000 + (1383354964777 : ℝ) / 28125000000 *
      Real.sqrt 2) * s ^ 4 + ((-74255658888919 : ℝ) / 8000000000000 + (37007562503 : ℝ) / 5625000000
      * Real.sqrt 2) * s ^ 5
      + ((-695152763 : ℝ) / 1000000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-2279 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_0
    ring
  linarith

private def uBeta_scTail1_1 (s : ℝ) : ℝ :=
  ((-8219888096086400253307 : ℝ) / 11215209960937500000 + (65258072016838999331 : ℝ) /
    102539062500000000 * Real.sqrt 2) + ((-423114638093559474407 : ℝ) / 384521484375000000 +
    (62497177642947867329 : ℝ) / 70312500000000000 * Real.sqrt 2) * s + ((-20506043531672958487 : ℝ)
    / 24609375000000000 + (8599880681175157 : ℝ) / 14648437500000 * Real.sqrt 2) * s ^ 2 +
    ((-140892811194113 : ℝ) / 410156250000 + (8682027262091021 : ℝ) / 39375000000000 * Real.sqrt 2)
    * s ^ 3 + ((-733318710784399 : ℝ) / 9843750000000 + (9696052185241 : ℝ) / 196875000000 *
    Real.sqrt 2) * s ^ 4
    + ((-646711252531 : ℝ) / 82031250000 + (1036718261 : ℝ) / 157500000 * Real.sqrt 2) * s ^ 5
    + ((-1053159077 : ℝ) / 3281250000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_1 s := by
  have hc0 : 0 ≤ ((-2052589819900053575220671036618796779903119839690317611697 : ℝ) /
      2296875000000000000000000000000000000000000000000000000 + (65258072016838999331 : ℝ) /
      102539062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2471225509585603795914818777944013638875188588425227223 : ℝ) /
      1968750000000000000000000000000000000000000000000000 + (62497177642947867329 : ℝ) /
      70312500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-326902251501372208560231915229047799894610304809341 : ℝ) /
      393750000000000000000000000000000000000000000000 + (8599880681175157 : ℝ) / 14648437500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-16351909232363899223912082102705533030500184941 : ℝ) /
      52500000000000000000000000000000000000000000 + (8682027262091021 : ℝ) / 39375000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-438443624238346752976000029998739741041071 : ℝ) /
      6300000000000000000000000000000000000000 + (9696052185241 : ℝ) / 196875000000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-9757336991451620000000000221479543593 : ℝ) /
      1050000000000000000000000000000000000 + (1036718261 : ℝ) / 157500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-36492261557 : ℝ) / 52500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1133 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1133 : ℝ) / 50000 * (s + (10323 : ℝ) / 2500) * (s + (11843 : ℝ) / 5000) * (s +
      (14491 : ℝ) / 10000) * ((s + (36569 : ℝ) / 5000) ^ 2 + ((4863 : ℝ) / 5000) ^ 2) * ((s - (379
      : ℝ) / 125) ^ 2 + ((3051 : ℝ) / 1000000000000000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-2052589819900053575220671036618796779903119839690317611697 : ℝ) /
      2296875000000000000000000000000000000000000000000000000 + (65258072016838999331 : ℝ) /
      102539062500000000 * Real.sqrt 2) + ((-2471225509585603795914818777944013638875188588425227223
      : ℝ) / 1968750000000000000000000000000000000000000000000000 + (62497177642947867329 : ℝ) /
      70312500000000000 * Real.sqrt 2) * s + ((-326902251501372208560231915229047799894610304809341
      : ℝ) / 393750000000000000000000000000000000000000000000 + (8599880681175157 : ℝ) /
      14648437500000 * Real.sqrt 2) * s ^ 2 + ((-16351909232363899223912082102705533030500184941
      : ℝ) / 52500000000000000000000000000000000000000000 + (8682027262091021 : ℝ) / 39375000000000
      * Real.sqrt 2) * s ^ 3 + ((-438443624238346752976000029998739741041071 : ℝ) /
      6300000000000000000000000000000000000000 + (9696052185241 : ℝ) / 196875000000 * Real.sqrt 2) *
      s ^ 4 + ((-9757336991451620000000000221479543593 : ℝ) / 1050000000000000000000000000000000000
      + (1036718261 : ℝ) / 157500000 * Real.sqrt 2) * s ^ 5
      + ((-36492261557 : ℝ) / 52500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1133 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_1 s - (1133 : ℝ) / 50000 * (s + (10323 : ℝ) / 2500) * (s + (11843 : ℝ)
      / 5000) * (s + (14491 : ℝ) / 10000) * ((s + (36569 : ℝ) / 5000) ^ 2 + ((4863 : ℝ) / 5000) ^ 2)
      * ((s - (379 : ℝ) / 125) ^ 2 + ((3051 : ℝ) / 1000000000000000) ^ 2) =
      ((-2052589819900053575220671036618796779903119839690317611697 : ℝ) /
      2296875000000000000000000000000000000000000000000000000 + (65258072016838999331 : ℝ) /
      102539062500000000 * Real.sqrt 2) + ((-2471225509585603795914818777944013638875188588425227223
      : ℝ) / 1968750000000000000000000000000000000000000000000000 + (62497177642947867329 : ℝ) /
      70312500000000000 * Real.sqrt 2) * s + ((-326902251501372208560231915229047799894610304809341
      : ℝ) / 393750000000000000000000000000000000000000000000 + (8599880681175157 : ℝ) /
      14648437500000 * Real.sqrt 2) * s ^ 2 + ((-16351909232363899223912082102705533030500184941
      : ℝ) / 52500000000000000000000000000000000000000000 + (8682027262091021 : ℝ) / 39375000000000
      * Real.sqrt 2) * s ^ 3 + ((-438443624238346752976000029998739741041071 : ℝ) /
      6300000000000000000000000000000000000000 + (9696052185241 : ℝ) / 196875000000 * Real.sqrt 2) *
      s ^ 4 + ((-9757336991451620000000000221479543593 : ℝ) / 1050000000000000000000000000000000000
      + (1036718261 : ℝ) / 157500000 * Real.sqrt 2) * s ^ 5
      + ((-36492261557 : ℝ) / 52500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1133 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_1
    ring
  linarith

private def uBeta_scTail1_2 (s : ℝ) : ℝ :=
  ((-12371260383212445654931 : ℝ) / 16822814941406250000 + (1226259412779464601252803 : ℝ) /
    1922607421875000000000 * Real.sqrt 2) + ((-424365827682824342579 : ℝ) / 384521484375000000 +
    (7310250675220781936923 : ℝ) / 8203125000000000000 * Real.sqrt 2) * s + ((-41106393821828408737
    : ℝ) / 49218750000000000 + (120711725457414168647 : ℝ) / 205078125000000000 * Real.sqrt 2) *
    s ^ 2 + ((-4032836301595349 : ℝ) / 11718750000000 + (2718857070223141613 : ℝ) /
    12304687500000000 * Real.sqrt 2) * s ^ 3 + ((-9792805963573 : ℝ) / 131250000000 +
    (866843431124233 : ℝ) / 17578125000000 * Real.sqrt 2) * s ^ 4
    + ((-40478141957 : ℝ) / 5126953125 + (23152363279091 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-1054703779 : ℝ) / 3281250000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_2 s := by
  have hc0 : 0 ≤ ((-31033671656450069419632471699280283 : ℝ) / 34453125000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 1922607421875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-123878960178765778311793198550261 : ℝ) / 98437500000000000000000000000 +
      (7310250675220781936923 : ℝ) / 8203125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-655519285652113435144948136209 : ℝ) / 787500000000000000000000000 +
      (120711725457414168647 : ℝ) / 205078125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-2341886766537830662747811 : ℝ) / 7500000000000000000000 + (2718857070223141613
      : ℝ) / 12304687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-18267650206759266221 : ℝ) / 262500000000000000 + (866843431124233 : ℝ) /
      17578125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-9767842655712793 : ℝ) / 1050000000000000 + (23152363279091 : ℝ) / 3515625000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-9142030441 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (453 : ℝ) / 20000 * (s + (36981 : ℝ) / 10000) * (s + (11701 : ℝ) / 5000) * (s +
      (3139 : ℝ) / 2000) * ((s + (9397 : ℝ) / 1250) ^ 2 + ((1571 : ℝ) / 1250) ^ 2) * ((s - (30411
      : ℝ) / 10000) ^ 2 + ((3181 : ℝ) / 50000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-31033671656450069419632471699280283 : ℝ) / 34453125000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 1922607421875000000000 * Real.sqrt 2) +
      ((-123878960178765778311793198550261 : ℝ) / 98437500000000000000000000000 +
      (7310250675220781936923 : ℝ) / 8203125000000000000 * Real.sqrt 2) * s +
      ((-655519285652113435144948136209 : ℝ) / 787500000000000000000000000 + (120711725457414168647
      : ℝ) / 205078125000000000 * Real.sqrt 2) * s ^ 2 + ((-2341886766537830662747811 : ℝ) /
      7500000000000000000000 + (2718857070223141613 : ℝ) / 12304687500000000 * Real.sqrt 2) * s ^ 3
      + ((-18267650206759266221 : ℝ) / 262500000000000000 + (866843431124233 : ℝ) / 17578125000000 *
      Real.sqrt 2) * s ^ 4 + ((-9767842655712793 : ℝ) / 1050000000000000 + (23152363279091 : ℝ) /
      3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-9142030441 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_2 s - (453 : ℝ) / 20000 * (s + (36981 : ℝ) / 10000) * (s + (11701 : ℝ)
      / 5000) * (s + (3139 : ℝ) / 2000) * ((s + (9397 : ℝ) / 1250) ^ 2 + ((1571 : ℝ) / 1250) ^ 2) *
      ((s - (30411 : ℝ) / 10000) ^ 2 + ((3181 : ℝ) / 50000) ^ 2) =
      ((-31033671656450069419632471699280283 : ℝ) / 34453125000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 1922607421875000000000 * Real.sqrt 2) +
      ((-123878960178765778311793198550261 : ℝ) / 98437500000000000000000000000 +
      (7310250675220781936923 : ℝ) / 8203125000000000000 * Real.sqrt 2) * s +
      ((-655519285652113435144948136209 : ℝ) / 787500000000000000000000000 + (120711725457414168647
      : ℝ) / 205078125000000000 * Real.sqrt 2) * s ^ 2 + ((-2341886766537830662747811 : ℝ) /
      7500000000000000000000 + (2718857070223141613 : ℝ) / 12304687500000000 * Real.sqrt 2) * s ^ 3
      + ((-18267650206759266221 : ℝ) / 262500000000000000 + (866843431124233 : ℝ) / 17578125000000 *
      Real.sqrt 2) * s ^ 4 + ((-9767842655712793 : ℝ) / 1050000000000000 + (23152363279091 : ℝ) /
      3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-9142030441 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_2
    ring
  linarith

private def uBeta_scTail1_3 (s : ℝ) : ℝ :=
  ((-10344008606375529337755313 : ℝ) / 14019012451171875000000 + (102411637007530797489631 : ℝ) /
    160217285156250000000 * Real.sqrt 2) + ((-76003735133695645927199 : ℝ) / 68664550781250000000 +
    (27484560500532763851563 : ℝ) / 30761718750000000000 * Real.sqrt 2) * s +
    ((-32188232227513005180521 : ℝ) / 38452148437500000000 + (43223519620475524741 : ℝ) /
    73242187500000000 * Real.sqrt 2) * s ^ 2 + ((-2945960447099945649 : ℝ) / 8544921875000000 +
    (27245930582085392053 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3 + ((-459751723526574761
    : ℝ) / 6152343750000000 + (6075792177181393 : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 4 +
    ((-216196430031 : ℝ) / 27343750000 + (81073014983893 : ℝ) / 12304687500000 * Real.sqrt 2) *
    s ^ 5 + ((-352082827 : ℝ) / 1093750000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_3 s := by
  have hc0 : 0 ≤ ((-20729598931294271668721578899606316087 : ℝ) /
      22968750000000000000000000000000000 + (102411637007530797489631 : ℝ) / 160217285156250000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1774928270610396650282581014665653 : ℝ) / 1406250000000000000000000000000 +
      (27484560500532763851563 : ℝ) / 30761718750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1643054360921469474766339675897 : ℝ) / 1968750000000000000000000000 +
      (43223519620475524741 : ℝ) / 73242187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-109506663516358977250811 : ℝ) / 350000000000000000000 + (27245930582085392053
      : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1371945267530732271967 : ℝ) / 19687500000000000000 + (6075792177181393 : ℝ) /
      123046875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-8142279944797113 : ℝ) / 875000000000000 + (81073014983893 : ℝ) / 12304687500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3045228073 : ℝ) / 4375000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1139 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1139 : ℝ) / 50000 * (s + (18429 : ℝ) / 5000) * (s + (23727 : ℝ) / 10000) * (s +
      (3081 : ℝ) / 2000) * ((s + (37291 : ℝ) / 5000) ^ 2 + ((149 : ℝ) / 100) ^ 2) * ((s - (6091 : ℝ)
      / 2000) ^ 2 + ((709 : ℝ) / 50000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-20729598931294271668721578899606316087 : ℝ) /
      22968750000000000000000000000000000 + (102411637007530797489631 : ℝ) / 160217285156250000000 *
      Real.sqrt 2) + ((-1774928270610396650282581014665653 : ℝ) / 1406250000000000000000000000000 +
      (27484560500532763851563 : ℝ) / 30761718750000000000 * Real.sqrt 2) * s +
      ((-1643054360921469474766339675897 : ℝ) / 1968750000000000000000000000 + (43223519620475524741
      : ℝ) / 73242187500000000 * Real.sqrt 2) * s ^ 2 + ((-109506663516358977250811 : ℝ) /
      350000000000000000000 + (27245930582085392053 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3
      + ((-1371945267530732271967 : ℝ) / 19687500000000000000 + (6075792177181393 : ℝ) /
      123046875000000 * Real.sqrt 2) * s ^ 4 + ((-8142279944797113 : ℝ) / 875000000000000 +
      (81073014983893 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-3045228073 : ℝ) / 4375000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1139 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_3 s - (1139 : ℝ) / 50000 * (s + (18429 : ℝ) / 5000) * (s + (23727 : ℝ)
      / 10000) * (s + (3081 : ℝ) / 2000) * ((s + (37291 : ℝ) / 5000) ^ 2 + ((149 : ℝ) / 100) ^ 2) *
      ((s - (6091 : ℝ) / 2000) ^ 2 + ((709 : ℝ) / 50000) ^ 2) =
      ((-20729598931294271668721578899606316087 : ℝ) / 22968750000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 160217285156250000000 * Real.sqrt 2) +
      ((-1774928270610396650282581014665653 : ℝ) / 1406250000000000000000000000000 +
      (27484560500532763851563 : ℝ) / 30761718750000000000 * Real.sqrt 2) * s +
      ((-1643054360921469474766339675897 : ℝ) / 1968750000000000000000000000 + (43223519620475524741
      : ℝ) / 73242187500000000 * Real.sqrt 2) * s ^ 2 + ((-109506663516358977250811 : ℝ) /
      350000000000000000000 + (27245930582085392053 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3
      + ((-1371945267530732271967 : ℝ) / 19687500000000000000 + (6075792177181393 : ℝ) /
      123046875000000 * Real.sqrt 2) * s ^ 4 + ((-8142279944797113 : ℝ) / 875000000000000 +
      (81073014983893 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-3045228073 : ℝ) / 4375000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1139 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_3
    ring
  linarith

private def uBeta_scTail1_4 (s : ℝ) : ℝ :=
  ((-5189367678584929964423569 : ℝ) / 7009506225585937500000 + (256589495832354519641981317 : ℝ) /
    400543212890625000000000 * Real.sqrt 2) + ((-53359989840323321651071 : ℝ) / 48065185546875000000
    + (344448464352893505414655309 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
    ((-25809823867115360725733 : ℝ) / 30761718750000000000 + (126396582253684655837607 : ℝ) /
    213623046875000000000 * Real.sqrt 2) * s ^ 2 + ((-17707913157048768701 : ℝ) / 51269531250000000
    + (8532317151612179357321 : ℝ) / 38452148437500000000 * Real.sqrt 2) * s ^ 3 +
    ((-460466027529968419 : ℝ) / 6152343750000000 + (6083697093710911 : ℝ) / 123046875000000 *
    Real.sqrt 2) * s ^ 4 + ((-324764154437 : ℝ) / 41015625000 + (162225689323697 : ℝ) /
    24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-1057793183 : ℝ) / 3281250000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_4 s := by
  have hc0 : 0 ≤ ((-1611424176869052324865869828249711883 : ℝ) / 1794433593750000000000000000000000
      + (256589495832354519641981317 : ℝ) / 400543212890625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-38927011065957512822619880088151481 : ℝ) / 30761718750000000000000000000000 +
      (344448464352893505414655309 : ℝ) / 384521484375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-5147924917277957763742719331621 : ℝ) / 6152343750000000000000000000 +
      (126396582253684655837607 : ℝ) / 213623046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-25719964332539872084422881 : ℝ) / 82031250000000000000000 +
      (8532317151612179357321 : ℝ) / 38452148437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-17197018407646142330071 : ℝ) / 246093750000000000000 + (6083697093710911 : ℝ) /
      123046875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-76370646936374839 : ℝ) / 8203125000000000 + (162225689323697 : ℝ) /
      24609375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-9114398807 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-287 : ℝ) / 12500 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (287 : ℝ) / 12500 * (s + (2399 : ℝ) / 625) * (s + (501 : ℝ) / 200) * (s + (13829
      : ℝ) / 10000) * ((s + (2911 : ℝ) / 400) ^ 2 + ((17273 : ℝ) / 10000) ^ 2) * ((s - (1899 : ℝ) /
      625) ^ 2 + ((71 : ℝ) / 125000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1611424176869052324865869828249711883 : ℝ) / 1794433593750000000000000000000000
      + (256589495832354519641981317 : ℝ) / 400543212890625000000000 * Real.sqrt 2) +
      ((-38927011065957512822619880088151481 : ℝ) / 30761718750000000000000000000000 +
      (344448464352893505414655309 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
      ((-5147924917277957763742719331621 : ℝ) / 6152343750000000000000000000 +
      (126396582253684655837607 : ℝ) / 213623046875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-25719964332539872084422881 : ℝ) / 82031250000000000000000 + (8532317151612179357321 : ℝ) /
      38452148437500000000 * Real.sqrt 2) * s ^ 3 + ((-17197018407646142330071 : ℝ) /
      246093750000000000000 + (6083697093710911 : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 4 +
      ((-76370646936374839 : ℝ) / 8203125000000000 + (162225689323697 : ℝ) / 24609375000000 *
      Real.sqrt 2) * s ^ 5
      + ((-9114398807 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-287 : ℝ) / 12500 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_4 s - (287 : ℝ) / 12500 * (s + (2399 : ℝ) / 625) * (s + (501 : ℝ) /
      200) * (s + (13829 : ℝ) / 10000) * ((s + (2911 : ℝ) / 400) ^ 2 + ((17273 : ℝ) / 10000) ^ 2) *
      ((s - (1899 : ℝ) / 625) ^ 2 + ((71 : ℝ) / 125000) ^ 2) =
      ((-1611424176869052324865869828249711883 : ℝ) / 1794433593750000000000000000000000 +
      (256589495832354519641981317 : ℝ) / 400543212890625000000000 * Real.sqrt 2) +
      ((-38927011065957512822619880088151481 : ℝ) / 30761718750000000000000000000000 +
      (344448464352893505414655309 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
      ((-5147924917277957763742719331621 : ℝ) / 6152343750000000000000000000 +
      (126396582253684655837607 : ℝ) / 213623046875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-25719964332539872084422881 : ℝ) / 82031250000000000000000 + (8532317151612179357321 : ℝ) /
      38452148437500000000 * Real.sqrt 2) * s ^ 3 + ((-17197018407646142330071 : ℝ) /
      246093750000000000000 + (6083697093710911 : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 4 +
      ((-76370646936374839 : ℝ) / 8203125000000000 + (162225689323697 : ℝ) / 24609375000000 *
      Real.sqrt 2) * s ^ 5
      + ((-9114398807 : ℝ) / 13125000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-287 : ℝ) / 12500 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_4
    ring
  linarith

private def uBeta_scTail1_5 (s : ℝ) : ℝ :=
  ((-2440679128484196890203289611 : ℝ) / 3285706043243408203125000 + (385727892648917055654507739
    : ℝ) / 600814819335937500000000 * Real.sqrt 2) + ((-5226353113311867847532191 : ℝ) /
    4693865776062011718750 + (19185687849448774509155241 : ℝ) / 21362304687500000000000 *
    Real.sqrt 2) * s + ((-40420642056941612708089021 : ℝ) / 48065185546875000000000 +
    (6336266590175859263933 : ℝ) / 10681152343750000000 * Real.sqrt 2) * s ^ 2 +
    ((-295668506854191899 : ℝ) / 854492187500000 + (3420127957931139201517 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-30745379526007549 : ℝ) / 410156250000000 +
    (1218323753491637 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 4 + ((-130093465531 : ℝ) /
    16406250000 + (16230552102137 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
    + ((-211867577 : ℝ) / 656250000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_5 s := by
  have hc0 : 0 ≤ ((-624796814940475951823187418556947660541 : ℝ) /
      689062500000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      600814819335937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-12488377593329921989436185426436363 : ℝ) / 9843750000000000000000000000000 +
      (19185687849448774509155241 : ℝ) / 21362304687500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-660651287940093298119328797169 : ℝ) / 787500000000000000000000000 +
      (6336266590175859263933 : ℝ) / 10681152343750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1374823320337451549332639 : ℝ) / 4375000000000000000000 +
      (3420127957931139201517 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1834633104238910320537 : ℝ) / 26250000000000000000 + (1218323753491637 : ℝ) /
      24609375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-24457133742669097 : ℝ) / 2625000000000000 + (16230552102137 : ℝ) / 2460937500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-7314785621 : ℝ) / 10500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1147 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1147 : ℝ) / 50000 * (s + (18517 : ℝ) / 5000) * (s + (11729 : ℝ) / 5000) * (s +
      (15427 : ℝ) / 10000) * ((s + (74001 : ℝ) / 10000) ^ 2 + ((321 : ℝ) / 200) ^ 2) * ((s - (30487
      : ℝ) / 10000) ^ 2 + ((3191 : ℝ) / 50000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-624796814940475951823187418556947660541 : ℝ) /
      689062500000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      600814819335937500000000 * Real.sqrt 2) + ((-12488377593329921989436185426436363 : ℝ) /
      9843750000000000000000000000000 + (19185687849448774509155241 : ℝ) / 21362304687500000000000 *
      Real.sqrt 2) * s + ((-660651287940093298119328797169 : ℝ) / 787500000000000000000000000 +
      (6336266590175859263933 : ℝ) / 10681152343750000000 * Real.sqrt 2) * s ^ 2 +
      ((-1374823320337451549332639 : ℝ) / 4375000000000000000000 + (3420127957931139201517 : ℝ) /
      15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-1834633104238910320537 : ℝ) /
      26250000000000000000 + (1218323753491637 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 4 +
      ((-24457133742669097 : ℝ) / 2625000000000000 + (16230552102137 : ℝ) / 2460937500000 *
      Real.sqrt 2) * s ^ 5
      + ((-7314785621 : ℝ) / 10500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1147 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_5 s - (1147 : ℝ) / 50000 * (s + (18517 : ℝ) / 5000) * (s + (11729 : ℝ)
      / 5000) * (s + (15427 : ℝ) / 10000) * ((s + (74001 : ℝ) / 10000) ^ 2 + ((321 : ℝ) / 200) ^ 2)
      * ((s - (30487 : ℝ) / 10000) ^ 2 + ((3191 : ℝ) / 50000) ^ 2) =
      ((-624796814940475951823187418556947660541 : ℝ) / 689062500000000000000000000000000000 +
      (385727892648917055654507739 : ℝ) / 600814819335937500000000 * Real.sqrt 2) +
      ((-12488377593329921989436185426436363 : ℝ) / 9843750000000000000000000000000 +
      (19185687849448774509155241 : ℝ) / 21362304687500000000000 * Real.sqrt 2) * s +
      ((-660651287940093298119328797169 : ℝ) / 787500000000000000000000000 + (6336266590175859263933
      : ℝ) / 10681152343750000000 * Real.sqrt 2) * s ^ 2 + ((-1374823320337451549332639 : ℝ) /
      4375000000000000000000 + (3420127957931139201517 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
      s ^ 3 + ((-1834633104238910320537 : ℝ) / 26250000000000000000 + (1218323753491637 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 4 + ((-24457133742669097 : ℝ) / 2625000000000000 +
      (16230552102137 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-7314785621 : ℝ) / 10500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-1147 : ℝ) / 50000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_5
    ring
  linarith

private def uBeta_scTail1_6 (s : ℝ) : ℝ :=
  ((-2612123939115530055969046627 : ℝ) / 3504753112792968750000000 + (161072748665527826627049698489
    : ℝ) / 250339508056640625000000000 * Real.sqrt 2) + ((-167738169981797841218277547 : ℝ) /
    150203704833984375000000 + (216399227323763597814659390497 : ℝ) / 240325927734375000000000000 *
    Real.sqrt 2) * s + ((-81027335789202199895008877 : ℝ) / 96130371093750000000000 +
    (76232909152628650505963 : ℝ) / 128173828125000000000 * Real.sqrt 2) * s ^ 2 +
    ((-3554470922726497451 : ℝ) / 10253906250000000 + (1713672310586694320713 : ℝ) /
    7690429687500000000 * Real.sqrt 2) * s ^ 3 + ((-92379144188891419 : ℝ) / 1230468750000000 +
    (1219911439684643 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 4
    + ((-54283862203 : ℝ) / 6835937500 + (32477105012161 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-353627529 : ℝ) / 1093750000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_6 s := by
  have hc0 : 0 ≤ ((-208806979594193760018962993122406791 : ℝ) / 229687500000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 250339508056640625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-250338476394878122201970869882097 : ℝ) / 196875000000000000000000000000 +
      (216399227323763597814659390497 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-16559385281520220462185460099 : ℝ) / 19687500000000000000000000 +
      (76232909152628650505963 : ℝ) / 128173828125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-8267754731361990236780483 : ℝ) / 26250000000000000000000 +
      (1713672310586694320713 : ℝ) / 7690429687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-550994370034337177191 : ℝ) / 7875000000000000000 + (1219911439684643 : ℝ) /
      24609375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-3263597323967639 : ℝ) / 350000000000000 + (32477105012161 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-12205283439 : ℝ) / 17500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (453 : ℝ) / 20000 * (s + (18439 : ℝ) / 5000) * (s + (11651 : ℝ) / 5000) * (s + (781
      : ℝ) / 500) * ((s + (75207 : ℝ) / 10000) ^ 2 + ((706 : ℝ) / 625) ^ 2) * ((s - (15259 : ℝ) /
      5000) ^ 2 + ((739 : ℝ) / 25000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-208806979594193760018962993122406791 : ℝ) / 229687500000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 250339508056640625000000000 * Real.sqrt 2) +
      ((-250338476394878122201970869882097 : ℝ) / 196875000000000000000000000000 +
      (216399227323763597814659390497 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) * s +
      ((-16559385281520220462185460099 : ℝ) / 19687500000000000000000000 + (76232909152628650505963
      : ℝ) / 128173828125000000000 * Real.sqrt 2) * s ^ 2 + ((-8267754731361990236780483 : ℝ) /
      26250000000000000000000 + (1713672310586694320713 : ℝ) / 7690429687500000000 * Real.sqrt 2) *
      s ^ 3 + ((-550994370034337177191 : ℝ) / 7875000000000000000 + (1219911439684643 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 4 + ((-3263597323967639 : ℝ) / 350000000000000 +
      (32477105012161 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-12205283439 : ℝ) / 17500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_6 s - (453 : ℝ) / 20000 * (s + (18439 : ℝ) / 5000) * (s + (11651 : ℝ) /
      5000) * (s + (781 : ℝ) / 500) * ((s + (75207 : ℝ) / 10000) ^ 2 + ((706 : ℝ) / 625) ^ 2) * ((s
      - (15259 : ℝ) / 5000) ^ 2 + ((739 : ℝ) / 25000) ^ 2) = ((-208806979594193760018962993122406791
      : ℝ) / 229687500000000000000000000000000 + (161072748665527826627049698489 : ℝ) /
      250339508056640625000000000 * Real.sqrt 2) + ((-250338476394878122201970869882097 : ℝ) /
      196875000000000000000000000000 + (216399227323763597814659390497 : ℝ) /
      240325927734375000000000000 * Real.sqrt 2) * s + ((-16559385281520220462185460099 : ℝ) /
      19687500000000000000000000 + (76232909152628650505963 : ℝ) / 128173828125000000000 *
      Real.sqrt 2) * s ^ 2 + ((-8267754731361990236780483 : ℝ) / 26250000000000000000000 +
      (1713672310586694320713 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-550994370034337177191 : ℝ) / 7875000000000000000 + (1219911439684643 : ℝ) / 24609375000000
      * Real.sqrt 2) * s ^ 4 + ((-3263597323967639 : ℝ) / 350000000000000 + (32477105012161 : ℝ) /
      4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-12205283439 : ℝ) / 17500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-453 : ℝ) / 20000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_6
    ring
  linarith

private def uBeta_scTail1_7 (s : ℝ) : ℝ :=
  ((-668592484662153275178472521619 : ℝ) / 894069671630859375000000000 +
    (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) +
    ((-48067024163780738551208797 : ℝ) / 42915344238281250000000 + (6780031608123298796311081847
    : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s + ((-1450247432926631071661297 : ℝ) /
    1716613769531250000000 + (5459362871133649271723 : ℝ) / 9155273437500000000 * Real.sqrt 2) *
    s ^ 2 + ((-84784028250553649 : ℝ) / 244140625000000 + (490653836711403657767 : ℝ) /
    2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-13217460372298511 : ℝ) / 175781250000000 +
    (872501769515143 : ℝ) / 17578125000000 * Real.sqrt 2) * s ^ 4 + ((-93192195031 : ℝ) /
    11718750000 + (11604692960143 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
    + ((-151775327 : ℝ) / 468750000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
    + (7167 : ℝ) / 437500 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail1_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail1_7 s := by
  have hc0 : 0 ≤ ((-545993809265608768725125068909151893522549 : ℝ) /
      600000000000000000000000000000000000000 + (720655445656078361022717277 : ℝ) /
      1117587089538574218750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-11479125407571884058511581457941052486637 : ℝ) /
      9000000000000000000000000000000000000 + (6780031608123298796311081847 : ℝ) /
      7510185241699218750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-59267285753276433432456493942452749 : ℝ) / 70312500000000000000000000000000 +
      (5459362871133649271723 : ℝ) / 9155273437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-31554829770261475076209461965597 : ℝ) / 100000000000000000000000000000 +
      (490653836711403657767 : ℝ) / 2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1578508781344674560917417393 : ℝ) / 22500000000000000000000000 +
      (872501769515143 : ℝ) / 17578125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-27975476717583781467451 : ℝ) / 3000000000000000000000 + (11604692960143 : ℝ) /
      1757812500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-5213781887 : ℝ) / 7500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2297 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2297 : ℝ) / 100000 * (s + (7687 : ℝ) / 2000) * (s + (11841 : ℝ) / 5000) * (s + (597
      : ℝ) / 400) * ((s + (72841 : ℝ) / 10000) ^ 2 + ((16539 : ℝ) / 10000) ^ 2) * ((s - (30521 : ℝ)
      / 10000) ^ 2 + ((1881 : ℝ) / 100000000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-545993809265608768725125068909151893522549 : ℝ) /
      600000000000000000000000000000000000000 + (720655445656078361022717277 : ℝ) /
      1117587089538574218750000 * Real.sqrt 2) + ((-11479125407571884058511581457941052486637 : ℝ) /
      9000000000000000000000000000000000000 + (6780031608123298796311081847 : ℝ) /
      7510185241699218750000000 * Real.sqrt 2) * s + ((-59267285753276433432456493942452749 : ℝ) /
      70312500000000000000000000000000 + (5459362871133649271723 : ℝ) / 9155273437500000000 *
      Real.sqrt 2) * s ^ 2 + ((-31554829770261475076209461965597 : ℝ) /
      100000000000000000000000000000 + (490653836711403657767 : ℝ) / 2197265625000000000 *
      Real.sqrt 2) * s ^ 3 + ((-1578508781344674560917417393 : ℝ) / 22500000000000000000000000 +
      (872501769515143 : ℝ) / 17578125000000 * Real.sqrt 2) * s ^ 4 + ((-27975476717583781467451
      : ℝ) / 3000000000000000000000 + (11604692960143 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-5213781887 : ℝ) / 7500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-2297 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail1_7 s - (2297 : ℝ) / 100000 * (s + (7687 : ℝ) / 2000) * (s + (11841 : ℝ)
      / 5000) * (s + (597 : ℝ) / 400) * ((s + (72841 : ℝ) / 10000) ^ 2 + ((16539 : ℝ) / 10000) ^ 2)
      * ((s - (30521 : ℝ) / 10000) ^ 2 + ((1881 : ℝ) / 100000000) ^ 2) =
      ((-545993809265608768725125068909151893522549 : ℝ) / 600000000000000000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) +
      ((-11479125407571884058511581457941052486637 : ℝ) / 9000000000000000000000000000000000000 +
      (6780031608123298796311081847 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-59267285753276433432456493942452749 : ℝ) / 70312500000000000000000000000000 +
      (5459362871133649271723 : ℝ) / 9155273437500000000 * Real.sqrt 2) * s ^ 2 +
      ((-31554829770261475076209461965597 : ℝ) / 100000000000000000000000000000 +
      (490653836711403657767 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3 +
      ((-1578508781344674560917417393 : ℝ) / 22500000000000000000000000 + (872501769515143 : ℝ) /
      17578125000000 * Real.sqrt 2) * s ^ 4 + ((-27975476717583781467451 : ℝ) /
      3000000000000000000000 + (11604692960143 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-5213781887 : ℝ) / 7500000000 + (1545417 : ℝ) / 3125000 * Real.sqrt 2) * s ^ 6
      + ((-2297 : ℝ) / 100000 + (7167 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail1_7
    ring
  linarith

private theorem u_scTail1_bern (v s : ℝ) :
    uScTailB 1 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_scTail1_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_scTail1_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_scTail1_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_scTail1_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_scTail1_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_scTail1_5 s + 7 * v ^ 6 * (1 - v) * uBeta_scTail1_6 s
      + v ^ 7 * uBeta_scTail1_7 s
      := by
  unfold uScTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_scTail1_0 uBeta_scTail1_1
    uBeta_scTail1_2 uBeta_scTail1_3 uBeta_scTail1_4 uBeta_scTail1_5 uBeta_scTail1_6 uBeta_scTail1_7
  ring

private theorem u_scTail1_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uScTailB 1 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_scTail1_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_scTail1_0_nonneg hs) (uBeta_scTail1_1_nonneg hs) (uBeta_scTail1_2_nonneg hs)
    (uBeta_scTail1_3_nonneg hs) (uBeta_scTail1_4_nonneg hs) (uBeta_scTail1_5_nonneg hs)
    (uBeta_scTail1_6_nonneg hs) (uBeta_scTail1_7_nonneg hs)

/-! ### Test polynomial `scTail2` -/

private def uBeta_scTail2_0 (s : ℝ) : ℝ :=
  ((-133752654800828011 : ℝ) / 183105468750000 + (93023079709581149579 : ℝ) / 146484375000000000 *
    Real.sqrt 2) + ((-96386089836932549 : ℝ) / 87890625000000 + (872305670607798730517 : ℝ) /
    984375000000000000 * Real.sqrt 2) * s + ((-3071283769081657 : ℝ) / 3750000000000 +
    (202199303305865681 : ℝ) / 351562500000000 * Real.sqrt 2) * s ^ 2 + ((-1820173885441 : ℝ) /
    5625000000 + (1169711596268887 : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 3
    + ((-8031666601 : ℝ) / 125000000 + (30396499409 : ℝ) / 703125000 * Real.sqrt 2) * s ^ 4
    + ((-56280011 : ℝ) / 9375000 + (9631762021 : ℝ) / 1875000000 * Real.sqrt 2) * s ^ 5
    + ((-39931 : ℝ) / 187500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_0 s := by
  have hc0 : 0 ≤ ((-2683200953495729824301112533087944785843757 : ℝ) /
      3000000000000000000000000000000000000000 + (93023079709581149579 : ℝ) / 146484375000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-45000765128342054765904490200947693453 : ℝ) /
      36000000000000000000000000000000000 + (872305670607798730517 : ℝ) / 984375000000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-12198986563531363175834253190811827 : ℝ) / 15000000000000000000000000000000 +
      (202199303305865681 : ℝ) / 351562500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1320715731501569961863560460963 : ℝ) / 4500000000000000000000000000 +
      (1169711596268887 : ℝ) / 5625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-6107466287381735279931343 : ℝ) / 100000000000000000000000 + (30396499409 : ℝ) /
      703125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-217145780418850338343 : ℝ) / 30000000000000000000 + (9631762021 : ℝ) /
      1875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1378292029 : ℝ) / 3000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1301 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1301 : ℝ) / 100000 * (s + (50189 : ℝ) / 10000) * (s + (20457 : ℝ) / 10000) * (s +
      (14891 : ℝ) / 10000) * ((s + (83733 : ℝ) / 10000) ^ 2 + ((16949 : ℝ) / 5000) ^ 2) * ((s -
      (1589 : ℝ) / 500) ^ 2 + ((5691 : ℝ) / 10000000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-2683200953495729824301112533087944785843757 : ℝ) /
      3000000000000000000000000000000000000000 + (93023079709581149579 : ℝ) / 146484375000000000 *
      Real.sqrt 2) + ((-45000765128342054765904490200947693453 : ℝ) /
      36000000000000000000000000000000000 + (872305670607798730517 : ℝ) / 984375000000000000 *
      Real.sqrt 2) * s + ((-12198986563531363175834253190811827 : ℝ) /
      15000000000000000000000000000000 + (202199303305865681 : ℝ) / 351562500000000 * Real.sqrt 2) *
      s ^ 2 + ((-1320715731501569961863560460963 : ℝ) / 4500000000000000000000000000 +
      (1169711596268887 : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 3 + ((-6107466287381735279931343
      : ℝ) / 100000000000000000000000 + (30396499409 : ℝ) / 703125000 * Real.sqrt 2) * s ^ 4 +
      ((-217145780418850338343 : ℝ) / 30000000000000000000 + (9631762021 : ℝ) / 1875000000 *
      Real.sqrt 2) * s ^ 5
      + ((-1378292029 : ℝ) / 3000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1301 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_0 s - (1301 : ℝ) / 100000 * (s + (50189 : ℝ) / 10000) * (s + (20457
      : ℝ) / 10000) * (s + (14891 : ℝ) / 10000) * ((s + (83733 : ℝ) / 10000) ^ 2 + ((16949 : ℝ) /
      5000) ^ 2) * ((s - (1589 : ℝ) / 500) ^ 2 + ((5691 : ℝ) / 10000000) ^ 2) =
      ((-2683200953495729824301112533087944785843757 : ℝ) / 3000000000000000000000000000000000000000
      + (93023079709581149579 : ℝ) / 146484375000000000 * Real.sqrt 2) +
      ((-45000765128342054765904490200947693453 : ℝ) / 36000000000000000000000000000000000 +
      (872305670607798730517 : ℝ) / 984375000000000000 * Real.sqrt 2) * s +
      ((-12198986563531363175834253190811827 : ℝ) / 15000000000000000000000000000000 +
      (202199303305865681 : ℝ) / 351562500000000 * Real.sqrt 2) * s ^ 2 +
      ((-1320715731501569961863560460963 : ℝ) / 4500000000000000000000000000 + (1169711596268887
      : ℝ) / 5625000000000 * Real.sqrt 2) * s ^ 3 + ((-6107466287381735279931343 : ℝ) /
      100000000000000000000000 + (30396499409 : ℝ) / 703125000 * Real.sqrt 2) * s ^ 4 +
      ((-217145780418850338343 : ℝ) / 30000000000000000000 + (9631762021 : ℝ) / 1875000000 *
      Real.sqrt 2) * s ^ 5
      + ((-1378292029 : ℝ) / 3000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1301 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_0
    ring
  linarith

private def uBeta_scTail2_1 (s : ℝ) : ℝ :=
  ((-8219888096086400253307 : ℝ) / 11215209960937500000 + (65258072016838999331 : ℝ) /
    102539062500000000 * Real.sqrt 2) + ((-105733967967258544663 : ℝ) / 96130371093750000 +
    (437283956654800432711 : ℝ) / 492187500000000000 * Real.sqrt 2) * s + ((-6733792993221788741
    : ℝ) / 8203125000000000 + (354768647823527003 : ℝ) / 615234375000000 * Real.sqrt 2) * s ^ 2 +
    ((-1424588196009283 : ℝ) / 4394531250000 + (1640983794093473 : ℝ) / 7875000000000 * Real.sqrt 2)
    * s ^ 3 + ((-211161302203921 : ℝ) / 3281250000000 + (608683849333 : ℝ) / 14062500000 *
    Real.sqrt 2) * s ^ 4
    + ((-246589806383 : ℝ) / 41015625000 + (385449329 : ℝ) / 75000000 * Real.sqrt 2) * s ^ 5
    + ((-58321131 : ℝ) / 273437500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_1 s := by
  have hc0 : 0 ≤ ((-657556735116409864009836653670648064591 : ℝ) /
      735000000000000000000000000000000000 + (65258072016838999331 : ℝ) / 102539062500000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-197431715948954265559218491440404499 : ℝ) / 157500000000000000000000000000000 +
      (437283956654800432711 : ℝ) / 492187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-34245812905698953587238914258087 : ℝ) / 42000000000000000000000000000 +
      (354768647823527003 : ℝ) / 615234375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1058891891573073646834987739 : ℝ) / 3600000000000000000000000 +
      (1640983794093473 : ℝ) / 7875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-25684569555240822450047 : ℝ) / 420000000000000000000 + (608683849333 : ℝ) /
      14062500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-608546830464360373 : ℝ) / 84000000000000000 + (385449329 : ℝ) / 75000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-8041155319 : ℝ) / 17500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1313 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1313 : ℝ) / 100000 * (s + (49069 : ℝ) / 10000) * (s + (10619 : ℝ) / 5000) * (s +
      (14247 : ℝ) / 10000) * ((s + (41631 : ℝ) / 5000) ^ 2 + ((17887 : ℝ) / 5000) ^ 2) * ((s -
      (15891 : ℝ) / 5000) ^ 2 + ((1751 : ℝ) / 200000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-657556735116409864009836653670648064591 : ℝ) /
      735000000000000000000000000000000000 + (65258072016838999331 : ℝ) / 102539062500000000 *
      Real.sqrt 2) + ((-197431715948954265559218491440404499 : ℝ) /
      157500000000000000000000000000000 + (437283956654800432711 : ℝ) / 492187500000000000 *
      Real.sqrt 2) * s + ((-34245812905698953587238914258087 : ℝ) / 42000000000000000000000000000 +
      (354768647823527003 : ℝ) / 615234375000000 * Real.sqrt 2) * s ^ 2 +
      ((-1058891891573073646834987739 : ℝ) / 3600000000000000000000000 + (1640983794093473 : ℝ) /
      7875000000000 * Real.sqrt 2) * s ^ 3 + ((-25684569555240822450047 : ℝ) / 420000000000000000000
      + (608683849333 : ℝ) / 14062500000 * Real.sqrt 2) * s ^ 4 + ((-608546830464360373 : ℝ) /
      84000000000000000 + (385449329 : ℝ) / 75000000 * Real.sqrt 2) * s ^ 5
      + ((-8041155319 : ℝ) / 17500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1313 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_1 s - (1313 : ℝ) / 100000 * (s + (49069 : ℝ) / 10000) * (s + (10619
      : ℝ) / 5000) * (s + (14247 : ℝ) / 10000) * ((s + (41631 : ℝ) / 5000) ^ 2 + ((17887 : ℝ) /
      5000) ^ 2) * ((s - (15891 : ℝ) / 5000) ^ 2 + ((1751 : ℝ) / 200000) ^ 2) =
      ((-657556735116409864009836653670648064591 : ℝ) / 735000000000000000000000000000000000 +
      (65258072016838999331 : ℝ) / 102539062500000000 * Real.sqrt 2) +
      ((-197431715948954265559218491440404499 : ℝ) / 157500000000000000000000000000000 +
      (437283956654800432711 : ℝ) / 492187500000000000 * Real.sqrt 2) * s +
      ((-34245812905698953587238914258087 : ℝ) / 42000000000000000000000000000 + (354768647823527003
      : ℝ) / 615234375000000 * Real.sqrt 2) * s ^ 2 + ((-1058891891573073646834987739 : ℝ) /
      3600000000000000000000000 + (1640983794093473 : ℝ) / 7875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-25684569555240822450047 : ℝ) / 420000000000000000000 + (608683849333 : ℝ) / 14062500000 *
      Real.sqrt 2) * s ^ 4 + ((-608546830464360373 : ℝ) / 84000000000000000 + (385449329 : ℝ) /
      75000000 * Real.sqrt 2) * s ^ 5
      + ((-8041155319 : ℝ) / 17500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1313 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_1
    ring
  linarith

private def uBeta_scTail2_2 (s : ℝ) : ℝ :=
  ((-12371260383212445654931 : ℝ) / 16822814941406250000 + (1226259412779464601252803 : ℝ) /
    1922607421875000000000 * Real.sqrt 2) + ((-424186484905790452879 : ℝ) / 384521484375000000 +
    (109604549712095139111509 : ℝ) / 123046875000000000000 * Real.sqrt 2) * s +
    ((-40495146205950881153 : ℝ) / 49218750000000000 + (177845334908815778209 : ℝ) /
    307617187500000000 * Real.sqrt 2) * s ^ 2 + ((-2664049050257059 : ℝ) / 8203125000000 +
    (1712894577305245693 : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3 + ((-17624292592183 : ℝ) /
    273437500000 + (166643576764873 : ℝ) / 3845214843750 * Real.sqrt 2) * s ^ 4 + ((-246954564641
    : ℝ) / 41015625000 + (42178126799099 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
    + ((-175228661 : ℝ) / 820312500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_2 s := by
  have hc0 : 0 ≤ ((-15493837470657855788028716060142254569 : ℝ) /
      17226562500000000000000000000000000 + (1226259412779464601252803 : ℝ) / 1922607421875000000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1547331602696954402879870788436333 : ℝ) / 1230468750000000000000000000000 +
      (109604549712095139111509 : ℝ) / 123046875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-401687820311018521058329301423 : ℝ) / 492187500000000000000000000 +
      (177845334908815778209 : ℝ) / 307617187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-38701301330827207928294881 : ℝ) / 131250000000000000000000 +
      (1712894577305245693 : ℝ) / 8203125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2143475527287371916577 : ℝ) / 35000000000000000000 + (166643576764873 : ℝ) /
      3845214843750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-152330725507130617 : ℝ) / 21000000000000000 + (42178126799099 : ℝ) /
      8203125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3055251373 : ℝ) / 6562500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1297 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1297 : ℝ) / 100000 * (s + (25903 : ℝ) / 5000) * (s + (5677 : ℝ) / 2500) * (s +
      (3487 : ℝ) / 2500) * ((s + (21153 : ℝ) / 2500) ^ 2 + ((2793 : ℝ) / 1250) ^ 2) * ((s - (6343
      : ℝ) / 2000) ^ 2 + ((7479 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-15493837470657855788028716060142254569 : ℝ) /
      17226562500000000000000000000000000 + (1226259412779464601252803 : ℝ) / 1922607421875000000000
      * Real.sqrt 2) + ((-1547331602696954402879870788436333 : ℝ) / 1230468750000000000000000000000
      + (109604549712095139111509 : ℝ) / 123046875000000000000 * Real.sqrt 2) * s +
      ((-401687820311018521058329301423 : ℝ) / 492187500000000000000000000 + (177845334908815778209
      : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 2 + ((-38701301330827207928294881 : ℝ) /
      131250000000000000000000 + (1712894577305245693 : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3
      + ((-2143475527287371916577 : ℝ) / 35000000000000000000 + (166643576764873 : ℝ) /
      3845214843750 * Real.sqrt 2) * s ^ 4 + ((-152330725507130617 : ℝ) / 21000000000000000 +
      (42178126799099 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
      + ((-3055251373 : ℝ) / 6562500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1297 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_2 s - (1297 : ℝ) / 100000 * (s + (25903 : ℝ) / 5000) * (s + (5677 : ℝ)
      / 2500) * (s + (3487 : ℝ) / 2500) * ((s + (21153 : ℝ) / 2500) ^ 2 + ((2793 : ℝ) / 1250) ^ 2) *
      ((s - (6343 : ℝ) / 2000) ^ 2 + ((7479 : ℝ) / 100000) ^ 2) =
      ((-15493837470657855788028716060142254569 : ℝ) / 17226562500000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 1922607421875000000000 * Real.sqrt 2) +
      ((-1547331602696954402879870788436333 : ℝ) / 1230468750000000000000000000000 +
      (109604549712095139111509 : ℝ) / 123046875000000000000 * Real.sqrt 2) * s +
      ((-401687820311018521058329301423 : ℝ) / 492187500000000000000000000 + (177845334908815778209
      : ℝ) / 307617187500000000 * Real.sqrt 2) * s ^ 2 + ((-38701301330827207928294881 : ℝ) /
      131250000000000000000000 + (1712894577305245693 : ℝ) / 8203125000000000 * Real.sqrt 2) * s ^ 3
      + ((-2143475527287371916577 : ℝ) / 35000000000000000000 + (166643576764873 : ℝ) /
      3845214843750 * Real.sqrt 2) * s ^ 4 + ((-152330725507130617 : ℝ) / 21000000000000000 +
      (42178126799099 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
      + ((-3055251373 : ℝ) / 6562500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1297 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_2
    ring
  linarith

private def uBeta_scTail2_3 (s : ℝ) : ℝ :=
  ((-10344008606375529337755313 : ℝ) / 14019012451171875000000 + (102411637007530797489631 : ℝ) /
    160217285156250000000 * Real.sqrt 2) + ((-10636024889171802231149 : ℝ) / 9613037109375000000 +
    (137361115688351484423863 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
    ((-3523243492013013736383 : ℝ) / 4272460937500000000 + (445768561980379253491 : ℝ) /
    769042968750000000 * Real.sqrt 2) * s ^ 2 + ((-1954741353376144924 : ℝ) / 6008148193359375 +
    (25746581843303467631 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3 + ((-661943361247403087
    : ℝ) / 10253906250000000 + (2669609860505779 : ℝ) / 61523437500000 * Real.sqrt 2) * s ^ 4 +
    ((-247319322899 : ℝ) / 41015625000 + (42197778161047 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
    + ((-175493929 : ℝ) / 820312500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_3 s := by
  have hc0 : 0 ≤ ((-105518271226628364158739247705832603 : ℝ) / 117600000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 160217285156250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-793786277769566794919667158434883 : ℝ) / 630000000000000000000000000000 +
      (137361115688351484423863 : ℝ) / 153808593750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-22949983782374518683447022653 : ℝ) / 28000000000000000000000000 +
      (445768561980379253491 : ℝ) / 769042968750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-93037860808424890547377151 : ℝ) / 315000000000000000000000 +
      (25746581843303467631 : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2574816369643347221783 : ℝ) / 42000000000000000000 + (2669609860505779 : ℝ) /
      61523437500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-30454209236797163 : ℝ) / 4200000000000000 + (42197778161047 : ℝ) / 8203125000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-48719542337 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (267 : ℝ) / 20000 * (s + (207 : ℝ) / 40) * (s + (21371 : ℝ) / 10000) * (s + (1391
      : ℝ) / 1000) * ((s + (81903 : ℝ) / 10000) ^ 2 + ((31391 : ℝ) / 10000) ^ 2) * ((s - (31763 : ℝ)
      / 10000) ^ 2 + ((497 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-105518271226628364158739247705832603 : ℝ) / 117600000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 160217285156250000000 * Real.sqrt 2) +
      ((-793786277769566794919667158434883 : ℝ) / 630000000000000000000000000000 +
      (137361115688351484423863 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
      ((-22949983782374518683447022653 : ℝ) / 28000000000000000000000000 + (445768561980379253491
      : ℝ) / 769042968750000000 * Real.sqrt 2) * s ^ 2 + ((-93037860808424890547377151 : ℝ) /
      315000000000000000000000 + (25746581843303467631 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 3 + ((-2574816369643347221783 : ℝ) / 42000000000000000000 + (2669609860505779 : ℝ) /
      61523437500000 * Real.sqrt 2) * s ^ 4 + ((-30454209236797163 : ℝ) / 4200000000000000 +
      (42197778161047 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
      + ((-48719542337 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_3 s - (267 : ℝ) / 20000 * (s + (207 : ℝ) / 40) * (s + (21371 : ℝ) /
      10000) * (s + (1391 : ℝ) / 1000) * ((s + (81903 : ℝ) / 10000) ^ 2 + ((31391 : ℝ) / 10000) ^ 2)
      * ((s - (31763 : ℝ) / 10000) ^ 2 + ((497 : ℝ) / 100000) ^ 2) =
      ((-105518271226628364158739247705832603 : ℝ) / 117600000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 160217285156250000000 * Real.sqrt 2) +
      ((-793786277769566794919667158434883 : ℝ) / 630000000000000000000000000000 +
      (137361115688351484423863 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
      ((-22949983782374518683447022653 : ℝ) / 28000000000000000000000000 + (445768561980379253491
      : ℝ) / 769042968750000000 * Real.sqrt 2) * s ^ 2 + ((-93037860808424890547377151 : ℝ) /
      315000000000000000000000 + (25746581843303467631 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 3 + ((-2574816369643347221783 : ℝ) / 42000000000000000000 + (2669609860505779 : ℝ) /
      61523437500000 * Real.sqrt 2) * s ^ 4 + ((-30454209236797163 : ℝ) / 4200000000000000 +
      (42197778161047 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
      + ((-48719542337 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_3
    ring
  linarith

private def uBeta_scTail2_4 (s : ℝ) : ℝ :=
  ((-5189367678584929964423569 : ℝ) / 7009506225585937500000 + (256589495832354519641981317 : ℝ) /
    400543212890625000000000 * Real.sqrt 2) + ((-53337427159820175569447 : ℝ) / 48065185546875000000
    + (344293811796262432557785741 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
    ((-42375640879644679634579 : ℝ) / 51269531250000000000 + (3192332053247698911101 : ℝ) /
    5493164062500000000 * Real.sqrt 2) * s ^ 2 + ((-17904272926096563917 : ℝ) / 54931640625000000 +
    (644996534465119599809 : ℝ) / 3076171875000000000 * Real.sqrt 2) * s ^ 3 + ((-331488119217084299
    : ℝ) / 5126953125000000 + (668232434408827 : ℝ) / 15380859375000 * Real.sqrt 2) * s ^ 4 +
    ((-247684081157 : ℝ) / 41015625000 + (42217474445219 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
    + ((-58586399 : ℝ) / 273437500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_4 s := by
  have hc0 : 0 ≤ ((-658865006654092980009503957384471296219 : ℝ) /
      735000000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      400543212890625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-24879501814152441673833000518723201 : ℝ) / 19687500000000000000000000000000 +
      (344293811796262432557785741 : ℝ) / 384521484375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-17257582809058682071750193454521 : ℝ) / 21000000000000000000000000000 +
      (3192332053247698911101 : ℝ) / 5493164062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-266453584367649128905909853 : ℝ) / 900000000000000000000000 +
      (644996534465119599809 : ℝ) / 3076171875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-12892044936394905584999 : ℝ) / 210000000000000000000 + (668232434408827 : ℝ) /
      15380859375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-152421166063346059 : ℝ) / 21000000000000000 + (42217474445219 : ℝ) /
      8203125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-16224619097 : ℝ) / 35000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1339 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1339 : ℝ) / 100000 * (s + (25003 : ℝ) / 5000) * (s + (11219 : ℝ) / 5000) * (s +
      (2627 : ℝ) / 2000) * ((s + (82061 : ℝ) / 10000) ^ 2 + ((8309 : ℝ) / 2500) ^ 2) * ((s - (15879
      : ℝ) / 5000) ^ 2 + ((6631 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-658865006654092980009503957384471296219 : ℝ) /
      735000000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      400543212890625000000000 * Real.sqrt 2) + ((-24879501814152441673833000518723201 : ℝ) /
      19687500000000000000000000000000 + (344293811796262432557785741 : ℝ) /
      384521484375000000000000 * Real.sqrt 2) * s + ((-17257582809058682071750193454521 : ℝ) /
      21000000000000000000000000000 + (3192332053247698911101 : ℝ) / 5493164062500000000 *
      Real.sqrt 2) * s ^ 2 + ((-266453584367649128905909853 : ℝ) / 900000000000000000000000 +
      (644996534465119599809 : ℝ) / 3076171875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-12892044936394905584999 : ℝ) / 210000000000000000000 + (668232434408827 : ℝ) /
      15380859375000 * Real.sqrt 2) * s ^ 4 + ((-152421166063346059 : ℝ) / 21000000000000000 +
      (42217474445219 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 5
      + ((-16224619097 : ℝ) / 35000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1339 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_4 s - (1339 : ℝ) / 100000 * (s + (25003 : ℝ) / 5000) * (s + (11219 : ℝ)
      / 5000) * (s + (2627 : ℝ) / 2000) * ((s + (82061 : ℝ) / 10000) ^ 2 + ((8309 : ℝ) / 2500) ^ 2)
      * ((s - (15879 : ℝ) / 5000) ^ 2 + ((6631 : ℝ) / 100000) ^ 2) =
      ((-658865006654092980009503957384471296219 : ℝ) / 735000000000000000000000000000000000 +
      (256589495832354519641981317 : ℝ) / 400543212890625000000000 * Real.sqrt 2) +
      ((-24879501814152441673833000518723201 : ℝ) / 19687500000000000000000000000000 +
      (344293811796262432557785741 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
      ((-17257582809058682071750193454521 : ℝ) / 21000000000000000000000000000 +
      (3192332053247698911101 : ℝ) / 5493164062500000000 * Real.sqrt 2) * s ^ 2 +
      ((-266453584367649128905909853 : ℝ) / 900000000000000000000000 + (644996534465119599809 : ℝ) /
      3076171875000000000 * Real.sqrt 2) * s ^ 3 + ((-12892044936394905584999 : ℝ) /
      210000000000000000000 + (668232434408827 : ℝ) / 15380859375000 * Real.sqrt 2) * s ^ 4 +
      ((-152421166063346059 : ℝ) / 21000000000000000 + (42217474445219 : ℝ) / 8203125000000 *
      Real.sqrt 2) * s ^ 5
      + ((-16224619097 : ℝ) / 35000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1339 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_4
    ring
  linarith

private def uBeta_scTail2_5 (s : ℝ) : ℝ :=
  ((-2440679128484196890203289611 : ℝ) / 3285706043243408203125000 + (385727892648917055654507739
    : ℝ) / 600814819335937500000000 * Real.sqrt 2) + ((-83586281928463441450209137 : ℝ) /
    75101852416992187500000 + (172593646086912879128123249 : ℝ) / 192260742187500000000000 *
    Real.sqrt 2) * s + ((-39818064135207930384594317 : ℝ) / 48065185546875000000000 +
    (280054448296580354077 : ℝ) / 480651855468750000 * Real.sqrt 2) * s ^ 2 + ((-2092611533444173981
    : ℝ) / 6408691406250000 + (43088762184342371003 : ℝ) / 205078125000000000 * Real.sqrt 2) * s ^ 3
    + ((-132801921138490549 : ℝ) / 2050781250000000 + (535251371925311 : ℝ) / 12304687500000 *
    Real.sqrt 2) * s ^ 4
    + ((-49609767883 : ℝ) / 8203125000 + (8447443130323 : ℝ) / 1640625000000 * Real.sqrt 2) * s ^ 5
    + ((-35204893 : ℝ) / 164062500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_5 s := by
  have hc0 : 0 ≤ ((-15591370016844926736253826835688330379 : ℝ) /
      17226562500000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      600814819335937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-49881824019617363599474879567877521 : ℝ) / 39375000000000000000000000000000 +
      (172593646086912879128123249 : ℝ) / 192260742187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-6488410411470833004577619811413 : ℝ) / 7875000000000000000000000000 +
      (280054448296580354077 : ℝ) / 480651855468750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-311469617530393433728280071 : ℝ) / 1050000000000000000000000 +
      (43088762184342371003 : ℝ) / 205078125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1613394941443463261171 : ℝ) / 26250000000000000000 + (535251371925311 : ℝ) /
      12304687500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-76233299381328821 : ℝ) / 10500000000000000 + (8447443130323 : ℝ) / 1640625000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-605718851 : ℝ) / 1312500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-661 : ℝ) / 50000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (661 : ℝ) / 50000 * (s + (3106 : ℝ) / 625) * (s + (20601 : ℝ) / 10000) * (s + (14671
      : ℝ) / 10000) * ((s + (41409 : ℝ) / 5000) ^ 2 + ((17043 : ℝ) / 5000) ^ 2) * ((s - (15957 : ℝ)
      / 5000) ^ 2 + ((5671 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-15591370016844926736253826835688330379 : ℝ) /
      17226562500000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      600814819335937500000000 * Real.sqrt 2) + ((-49881824019617363599474879567877521 : ℝ) /
      39375000000000000000000000000000 + (172593646086912879128123249 : ℝ) /
      192260742187500000000000 * Real.sqrt 2) * s + ((-6488410411470833004577619811413 : ℝ) /
      7875000000000000000000000000 + (280054448296580354077 : ℝ) / 480651855468750000 * Real.sqrt 2)
      * s ^ 2 + ((-311469617530393433728280071 : ℝ) / 1050000000000000000000000 +
      (43088762184342371003 : ℝ) / 205078125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-1613394941443463261171 : ℝ) / 26250000000000000000 + (535251371925311 : ℝ) / 12304687500000
      * Real.sqrt 2) * s ^ 4 + ((-76233299381328821 : ℝ) / 10500000000000000 + (8447443130323 : ℝ) /
      1640625000000 * Real.sqrt 2) * s ^ 5
      + ((-605718851 : ℝ) / 1312500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-661 : ℝ) / 50000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_5 s - (661 : ℝ) / 50000 * (s + (3106 : ℝ) / 625) * (s + (20601 : ℝ) /
      10000) * (s + (14671 : ℝ) / 10000) * ((s + (41409 : ℝ) / 5000) ^ 2 + ((17043 : ℝ) / 5000) ^ 2)
      * ((s - (15957 : ℝ) / 5000) ^ 2 + ((5671 : ℝ) / 100000) ^ 2) =
      ((-15591370016844926736253826835688330379 : ℝ) / 17226562500000000000000000000000000 +
      (385727892648917055654507739 : ℝ) / 600814819335937500000000 * Real.sqrt 2) +
      ((-49881824019617363599474879567877521 : ℝ) / 39375000000000000000000000000000 +
      (172593646086912879128123249 : ℝ) / 192260742187500000000000 * Real.sqrt 2) * s +
      ((-6488410411470833004577619811413 : ℝ) / 7875000000000000000000000000 +
      (280054448296580354077 : ℝ) / 480651855468750000 * Real.sqrt 2) * s ^ 2 +
      ((-311469617530393433728280071 : ℝ) / 1050000000000000000000000 + (43088762184342371003 : ℝ) /
      205078125000000000 * Real.sqrt 2) * s ^ 3 + ((-1613394941443463261171 : ℝ) /
      26250000000000000000 + (535251371925311 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 4 +
      ((-76233299381328821 : ℝ) / 10500000000000000 + (8447443130323 : ℝ) / 1640625000000 *
      Real.sqrt 2) * s ^ 5
      + ((-605718851 : ℝ) / 1312500000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-661 : ℝ) / 50000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_5
    ring
  linarith

private def uBeta_scTail2_6 (s : ℝ) : ℝ :=
  ((-2612123939115530055969046627 : ℝ) / 3504753112792968750000000 + (161072748665527826627049698489
    : ℝ) / 250339508056640625000000000 * Real.sqrt 2) + ((-167667206090697662026556519 : ℝ) /
    150203704833984375000000 + (216302023125211941331007190497 : ℝ) / 240325927734375000000000000 *
    Real.sqrt 2) * s + ((-26606128344503210718524143 : ℝ) / 32043457031250000000000 +
    (641786364355526311603 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 2 +
    ((-25156758472807906169 : ℝ) / 76904296875000000 + (129533848424155190227 : ℝ) /
    615234375000000000 * Real.sqrt 2) * s ^ 3 + ((-2375155231955533 : ℝ) / 36621093750000 +
    (16747445165497 : ℝ) / 384521484375 * Real.sqrt 2) * s ^ 4 + ((-248413597673 : ℝ) / 41015625000
    + (8451400356047 : ℝ) / 1640625000000 * Real.sqrt 2) * s ^ 5
    + ((-176289733 : ℝ) / 820312500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_6 s := by
  have hc0 : 0 ≤ ((-666675604120327717950758344850122559 : ℝ) / 735000000000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 250339508056640625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-40007744414981284284503034739843861 : ℝ) / 31500000000000000000000000000000 +
      (216302023125211941331007190497 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-8673680815466902494820833797489 : ℝ) / 10500000000000000000000000000 +
      (641786364355526311603 : ℝ) / 1098632812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-936331717476478049154961271 : ℝ) / 3150000000000000000000000 +
      (129533848424155190227 : ℝ) / 615234375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1846157914569196476839 : ℝ) / 30000000000000000000 + (16747445165497 : ℝ) /
      384521484375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-152534704545128749 : ℝ) / 21000000000000000 + (8451400356047 : ℝ) /
      1640625000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-48711916289 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1281 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1281 : ℝ) / 100000 * (s + (27159 : ℝ) / 5000) * (s + (2559 : ℝ) / 1250) * (s +
      (14657 : ℝ) / 10000) * ((s + (16883 : ℝ) / 2000) ^ 2 + ((4319 : ℝ) / 2000) ^ 2) * ((s - (15971
      : ℝ) / 5000) ^ 2 + ((1143 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-666675604120327717950758344850122559 : ℝ) / 735000000000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 250339508056640625000000000 * Real.sqrt 2) +
      ((-40007744414981284284503034739843861 : ℝ) / 31500000000000000000000000000000 +
      (216302023125211941331007190497 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) * s +
      ((-8673680815466902494820833797489 : ℝ) / 10500000000000000000000000000 +
      (641786364355526311603 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 2 +
      ((-936331717476478049154961271 : ℝ) / 3150000000000000000000000 + (129533848424155190227 : ℝ)
      / 615234375000000000 * Real.sqrt 2) * s ^ 3 + ((-1846157914569196476839 : ℝ) /
      30000000000000000000 + (16747445165497 : ℝ) / 384521484375 * Real.sqrt 2) * s ^ 4 +
      ((-152534704545128749 : ℝ) / 21000000000000000 + (8451400356047 : ℝ) / 1640625000000 *
      Real.sqrt 2) * s ^ 5
      + ((-48711916289 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1281 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_6 s - (1281 : ℝ) / 100000 * (s + (27159 : ℝ) / 5000) * (s + (2559 : ℝ)
      / 1250) * (s + (14657 : ℝ) / 10000) * ((s + (16883 : ℝ) / 2000) ^ 2 + ((4319 : ℝ) / 2000) ^ 2)
      * ((s - (15971 : ℝ) / 5000) ^ 2 + ((1143 : ℝ) / 100000) ^ 2) =
      ((-666675604120327717950758344850122559 : ℝ) / 735000000000000000000000000000000 +
      (161072748665527826627049698489 : ℝ) / 250339508056640625000000000 * Real.sqrt 2) +
      ((-40007744414981284284503034739843861 : ℝ) / 31500000000000000000000000000000 +
      (216302023125211941331007190497 : ℝ) / 240325927734375000000000000 * Real.sqrt 2) * s +
      ((-8673680815466902494820833797489 : ℝ) / 10500000000000000000000000000 +
      (641786364355526311603 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 2 +
      ((-936331717476478049154961271 : ℝ) / 3150000000000000000000000 + (129533848424155190227 : ℝ)
      / 615234375000000000 * Real.sqrt 2) * s ^ 3 + ((-1846157914569196476839 : ℝ) /
      30000000000000000000 + (16747445165497 : ℝ) / 384521484375 * Real.sqrt 2) * s ^ 4 +
      ((-152534704545128749 : ℝ) / 21000000000000000 + (8451400356047 : ℝ) / 1640625000000 *
      Real.sqrt 2) * s ^ 5
      + ((-48711916289 : ℝ) / 105000000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-1281 : ℝ) / 100000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_6
    ring
  linarith

private def uBeta_scTail2_7 (s : ℝ) : ℝ :=
  ((-668592484662153275178472521619 : ℝ) / 894069671630859375000000000 +
    (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) +
    ((-24023341689786778816739197 : ℝ) / 21457672119140625000000 + (6776985409608165798306494347
    : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s + ((-119049253777934945485387 : ℝ) /
    143051147460937500000 + (321726074582841484991 : ℝ) / 549316406250000000 * Real.sqrt 2) * s ^ 2
    + ((-450040045467450017 : ℝ) / 1373291015625000 + (18543141819435822409 : ℝ) / 87890625000000000
    * Real.sqrt 2) * s ^ 3 + ((-6343598267854779 : ℝ) / 97656250000000 + (383276119742029 : ℝ) /
    8789062500000 * Real.sqrt 2) * s ^ 4
    + ((-35539765133 : ℝ) / 5859375000 + (6039547547297 : ℝ) / 1171875000000 * Real.sqrt 2) * s ^ 5
    + ((-8407381 : ℝ) / 39062500 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
    + (3158 : ℝ) / 328125 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail2_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail2_7 s := by
  have hc0 : 0 ≤ ((-852334559837765139108044437017407047 : ℝ) / 937500000000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2865383838285467116703599676092819 : ℝ) / 2250000000000000000000000000000 +
      (6776985409608165798306494347 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-62098381914087187138697616191 : ℝ) / 75000000000000000000000000 +
      (321726074582841484991 : ℝ) / 549316406250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-2680909209750033881048651 : ℝ) / 9000000000000000000000 + (18543141819435822409
      : ℝ) / 87890625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-7702045610113185141 : ℝ) / 125000000000000000 + (383276119742029 : ℝ) /
      8789062500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-136272418067203 : ℝ) / 18750000000000 + (6039547547297 : ℝ) / 1171875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1162178209 : ℝ) / 2500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (267 : ℝ) / 20000 * (s + (51433 : ℝ) / 10000) * (s + (20837 : ℝ) / 10000) * (s +
      (1807 : ℝ) / 1250) * ((s + (82061 : ℝ) / 10000) ^ 2 + ((15167 : ℝ) / 5000) ^ 2) * ((s - (1277
      : ℝ) / 400) ^ 2 + ((57 : ℝ) / 50000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-852334559837765139108044437017407047 : ℝ) / 937500000000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) +
      ((-2865383838285467116703599676092819 : ℝ) / 2250000000000000000000000000000 +
      (6776985409608165798306494347 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-62098381914087187138697616191 : ℝ) / 75000000000000000000000000 + (321726074582841484991
      : ℝ) / 549316406250000000 * Real.sqrt 2) * s ^ 2 + ((-2680909209750033881048651 : ℝ) /
      9000000000000000000000 + (18543141819435822409 : ℝ) / 87890625000000000 * Real.sqrt 2) * s ^ 3
      + ((-7702045610113185141 : ℝ) / 125000000000000000 + (383276119742029 : ℝ) / 8789062500000 *
      Real.sqrt 2) * s ^ 4 + ((-136272418067203 : ℝ) / 18750000000000 + (6039547547297 : ℝ) /
      1171875000000 * Real.sqrt 2) * s ^ 5
      + ((-1162178209 : ℝ) / 2500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail2_7 s - (267 : ℝ) / 20000 * (s + (51433 : ℝ) / 10000) * (s + (20837 : ℝ)
      / 10000) * (s + (1807 : ℝ) / 1250) * ((s + (82061 : ℝ) / 10000) ^ 2 + ((15167 : ℝ) / 5000) ^
      2) * ((s - (1277 : ℝ) / 400) ^ 2 + ((57 : ℝ) / 50000) ^ 2) =
      ((-852334559837765139108044437017407047 : ℝ) / 937500000000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 1117587089538574218750000 * Real.sqrt 2) +
      ((-2865383838285467116703599676092819 : ℝ) / 2250000000000000000000000000000 +
      (6776985409608165798306494347 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-62098381914087187138697616191 : ℝ) / 75000000000000000000000000 + (321726074582841484991
      : ℝ) / 549316406250000000 * Real.sqrt 2) * s ^ 2 + ((-2680909209750033881048651 : ℝ) /
      9000000000000000000000 + (18543141819435822409 : ℝ) / 87890625000000000 * Real.sqrt 2) * s ^ 3
      + ((-7702045610113185141 : ℝ) / 125000000000000000 + (383276119742029 : ℝ) / 8789062500000 *
      Real.sqrt 2) * s ^ 4 + ((-136272418067203 : ℝ) / 18750000000000 + (6039547547297 : ℝ) /
      1171875000000 * Real.sqrt 2) * s ^ 5
      + ((-1162178209 : ℝ) / 2500000000 + (777533 : ℝ) / 2343750 * Real.sqrt 2) * s ^ 6
      + ((-267 : ℝ) / 20000 + (3158 : ℝ) / 328125 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail2_7
    ring
  linarith

private theorem u_scTail2_bern (v s : ℝ) :
    uScTailB 2 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_scTail2_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_scTail2_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_scTail2_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_scTail2_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_scTail2_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_scTail2_5 s + 7 * v ^ 6 * (1 - v) * uBeta_scTail2_6 s
      + v ^ 7 * uBeta_scTail2_7 s
      := by
  unfold uScTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_scTail2_0 uBeta_scTail2_1
    uBeta_scTail2_2 uBeta_scTail2_3 uBeta_scTail2_4 uBeta_scTail2_5 uBeta_scTail2_6 uBeta_scTail2_7
  ring

private theorem u_scTail2_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uScTailB 2 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_scTail2_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_scTail2_0_nonneg hs) (uBeta_scTail2_1_nonneg hs) (uBeta_scTail2_2_nonneg hs)
    (uBeta_scTail2_3_nonneg hs) (uBeta_scTail2_4_nonneg hs) (uBeta_scTail2_5_nonneg hs)
    (uBeta_scTail2_6_nonneg hs) (uBeta_scTail2_7_nonneg hs)

/-! ### Test polynomial `scTail3` -/

private def uBeta_scTail3_0 (s : ℝ) : ℝ :=
  ((-133752654800828011 : ℝ) / 549316406250000 + (93023079709581149579 : ℝ) / 439453125000000000 *
    Real.sqrt 2) + ((-32115120115612003 : ℝ) / 87890625000000 + (290638067972687418311 : ℝ) /
    984375000000000000 * Real.sqrt 2) * s + ((-3025007004577273 : ℝ) / 11250000000000 +
    (44119462457776087 : ℝ) / 234375000000000 * Real.sqrt 2) * s ^ 2
    + ((-5706046068541 : ℝ) / 56250000000 + (5101108763117 : ℝ) / 78125000000 * Real.sqrt 2) * s ^ 3
    + ((-40941338549 : ℝ) / 2250000000 + (39061885359 : ℝ) / 3125000000 * Real.sqrt 2) * s ^ 4
    + ((-2338267 : ℝ) / 1562500 + (3667370443 : ℝ) / 2812500000 * Real.sqrt 2) * s ^ 5
    + ((-6719 : ℝ) / 140625 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_0 s := by
  have hc0 : 0 ≤ ((-1045102832896795347898717444408112551 : ℝ) / 3515625000000000000000000000000000
      + (93023079709581149579 : ℝ) / 439453125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1461816101397068338715175378131407 : ℝ) / 3515625000000000000000000000000 +
      (290638067972687418311 : ℝ) / 984375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-374239742807881130112232480451 : ℝ) / 1406250000000000000000000000 +
      (44119462457776087 : ℝ) / 234375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-12942210430717977037452979 : ℝ) / 140625000000000000000000 + (5101108763117 : ℝ)
      / 78125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-248342482963894036241 : ℝ) / 14062500000000000000 + (39061885359 : ℝ) /
      3125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1145277879285121 : ℝ) / 625000000000000 + (3667370443 : ℝ) / 2812500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-9080000771 : ℝ) / 90000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2729 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2729 : ℝ) / 1000000 * (s + (6523 : ℝ) / 1000) * (s + (9699 : ℝ) / 5000) * (s +
      (14087 : ℝ) / 10000) * ((s + (40559 : ℝ) / 5000) ^ 2 + ((29449 : ℝ) / 5000) ^ 2) * ((s - (3317
      : ℝ) / 1000) ^ 2 + ((54 : ℝ) / 3125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1045102832896795347898717444408112551 : ℝ) / 3515625000000000000000000000000000
      + (93023079709581149579 : ℝ) / 439453125000000000 * Real.sqrt 2) +
      ((-1461816101397068338715175378131407 : ℝ) / 3515625000000000000000000000000 +
      (290638067972687418311 : ℝ) / 984375000000000000 * Real.sqrt 2) * s +
      ((-374239742807881130112232480451 : ℝ) / 1406250000000000000000000000 + (44119462457776087
      : ℝ) / 234375000000000 * Real.sqrt 2) * s ^ 2 + ((-12942210430717977037452979 : ℝ) /
      140625000000000000000000 + (5101108763117 : ℝ) / 78125000000 * Real.sqrt 2) * s ^ 3 +
      ((-248342482963894036241 : ℝ) / 14062500000000000000 + (39061885359 : ℝ) / 3125000000 *
      Real.sqrt 2) * s ^ 4 + ((-1145277879285121 : ℝ) / 625000000000000 + (3667370443 : ℝ) /
      2812500000 * Real.sqrt 2) * s ^ 5
      + ((-9080000771 : ℝ) / 90000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2729 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_0 s - (2729 : ℝ) / 1000000 * (s + (6523 : ℝ) / 1000) * (s + (9699 : ℝ)
      / 5000) * (s + (14087 : ℝ) / 10000) * ((s + (40559 : ℝ) / 5000) ^ 2 + ((29449 : ℝ) / 5000) ^
      2) * ((s - (3317 : ℝ) / 1000) ^ 2 + ((54 : ℝ) / 3125) ^ 2) =
      ((-1045102832896795347898717444408112551 : ℝ) / 3515625000000000000000000000000000 +
      (93023079709581149579 : ℝ) / 439453125000000000 * Real.sqrt 2) +
      ((-1461816101397068338715175378131407 : ℝ) / 3515625000000000000000000000000 +
      (290638067972687418311 : ℝ) / 984375000000000000 * Real.sqrt 2) * s +
      ((-374239742807881130112232480451 : ℝ) / 1406250000000000000000000000 + (44119462457776087
      : ℝ) / 234375000000000 * Real.sqrt 2) * s ^ 2 + ((-12942210430717977037452979 : ℝ) /
      140625000000000000000000 + (5101108763117 : ℝ) / 78125000000 * Real.sqrt 2) * s ^ 3 +
      ((-248342482963894036241 : ℝ) / 14062500000000000000 + (39061885359 : ℝ) / 3125000000 *
      Real.sqrt 2) * s ^ 4 + ((-1145277879285121 : ℝ) / 625000000000000 + (3667370443 : ℝ) /
      2812500000 * Real.sqrt 2) * s ^ 5
      + ((-9080000771 : ℝ) / 90000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2729 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_0
    ring
  linarith

private def uBeta_scTail3_1 (s : ℝ) : ℝ :=
  ((-8219888096086400253307 : ℝ) / 33645629882812500000 + (65258072016838999331 : ℝ) /
    307617187500000000 * Real.sqrt 2) + ((-140919035214836294299 : ℝ) / 384521484375000000 +
    (48565296645440643791 : ℝ) / 164062500000000000 * Real.sqrt 2) * s + ((-2210747947032040639 : ℝ)
    / 8203125000000000 + (3225393625999039 : ℝ) / 17089843750000 * Real.sqrt 2) * s ^ 2 +
    ((-49620951032157 : ℝ) / 488281250000 + (515231914457731 : ℝ) / 7875000000000 * Real.sqrt 2) *
    s ^ 3 + ((-179400475108217 : ℝ) / 9843750000000 + (117323496361 : ℝ) / 9375000000 * Real.sqrt 2)
    * s ^ 4 + ((-30736362583 : ℝ) / 20507812500 + (733803239 : ℝ) / 562500000 * Real.sqrt 2) * s ^ 5
    + ((-29442202 : ℝ) / 615234375 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_1 s := by
  have hc0 : 0 ≤ ((-63751337405026334899868108376443753863 : ℝ) /
      215332031250000000000000000000000000 + (65258072016838999331 : ℝ) / 307617187500000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-820924715490534707660993204510867 : ℝ) / 1968750000000000000000000000000 +
      (48565296645440643791 : ℝ) / 164062500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-3500926204266735265306614585253 : ℝ) / 13125000000000000000000000000 +
      (3225393625999039 : ℝ) / 17089843750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1441171717508248197224111 : ℝ) / 15625000000000000000000 + (515231914457731 : ℝ)
      / 7875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-13924055828878680484843 : ℝ) / 787500000000000000000 + (117323496361 : ℝ) /
      9375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-48068166851580347 : ℝ) / 26250000000000000 + (733803239 : ℝ) / 562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-32700577349 : ℝ) / 315000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1343 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1343 : ℝ) / 500000 * (s + (87987 : ℝ) / 10000) * (s + (2587 : ℝ) / 1250) * (s +
      (797 : ℝ) / 625) * ((s + (19111 : ℝ) / 2500) ^ 2 + ((337 : ℝ) / 80) ^ 2) * ((s - (32999 : ℝ) /
      10000) ^ 2 + ((2393 : ℝ) / 50000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-63751337405026334899868108376443753863 : ℝ) /
      215332031250000000000000000000000000 + (65258072016838999331 : ℝ) / 307617187500000000 *
      Real.sqrt 2) + ((-820924715490534707660993204510867 : ℝ) / 1968750000000000000000000000000 +
      (48565296645440643791 : ℝ) / 164062500000000000 * Real.sqrt 2) * s +
      ((-3500926204266735265306614585253 : ℝ) / 13125000000000000000000000000 + (3225393625999039
      : ℝ) / 17089843750000 * Real.sqrt 2) * s ^ 2 + ((-1441171717508248197224111 : ℝ) /
      15625000000000000000000 + (515231914457731 : ℝ) / 7875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-13924055828878680484843 : ℝ) / 787500000000000000000 + (117323496361 : ℝ) / 9375000000 *
      Real.sqrt 2) * s ^ 4 + ((-48068166851580347 : ℝ) / 26250000000000000 + (733803239 : ℝ) /
      562500000 * Real.sqrt 2) * s ^ 5
      + ((-32700577349 : ℝ) / 315000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1343 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_1 s - (1343 : ℝ) / 500000 * (s + (87987 : ℝ) / 10000) * (s + (2587 : ℝ)
      / 1250) * (s + (797 : ℝ) / 625) * ((s + (19111 : ℝ) / 2500) ^ 2 + ((337 : ℝ) / 80) ^ 2) * ((s
      - (32999 : ℝ) / 10000) ^ 2 + ((2393 : ℝ) / 50000) ^ 2) =
      ((-63751337405026334899868108376443753863 : ℝ) / 215332031250000000000000000000000000 +
      (65258072016838999331 : ℝ) / 307617187500000000 * Real.sqrt 2) +
      ((-820924715490534707660993204510867 : ℝ) / 1968750000000000000000000000000 +
      (48565296645440643791 : ℝ) / 164062500000000000 * Real.sqrt 2) * s +
      ((-3500926204266735265306614585253 : ℝ) / 13125000000000000000000000000 + (3225393625999039
      : ℝ) / 17089843750000 * Real.sqrt 2) * s ^ 2 + ((-1441171717508248197224111 : ℝ) /
      15625000000000000000000 + (515231914457731 : ℝ) / 7875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-13924055828878680484843 : ℝ) / 787500000000000000000 + (117323496361 : ℝ) / 9375000000 *
      Real.sqrt 2) * s ^ 4 + ((-48068166851580347 : ℝ) / 26250000000000000 + (733803239 : ℝ) /
      562500000 * Real.sqrt 2) * s ^ 5
      + ((-32700577349 : ℝ) / 315000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1343 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_1
    ring
  linarith

private def uBeta_scTail3_2 (s : ℝ) : ℝ :=
  ((-12371260383212445654931 : ℝ) / 50468444824218750000 + (1226259412779464601252803 : ℝ) /
    5767822265625000000000 * Real.sqrt 2) + ((-141335714042918854393 : ℝ) / 384521484375000000 +
    (15650762756554078452739 : ℝ) / 52734375000000000000 * Real.sqrt 2) * s + ((-106357154229387079
    : ℝ) / 393750000000000 + (5543593151344433873 : ℝ) / 29296875000000000 * Real.sqrt 2) * s ^ 2 +
    ((-25054027088109553 : ℝ) / 246093750000000 + (1210018064520079487 : ℝ) / 18457031250000000 *
    Real.sqrt 2) * s ^ 3 + ((-35936543511299 : ℝ) / 1968750000000 + (1541684164858777 : ℝ) /
    123046875000000 * Real.sqrt 2) * s ^ 4
    + ((-30782970791 : ℝ) / 20507812500 + (1784351503453 : ℝ) / 1367187500000 * Real.sqrt 2) * s ^ 5
    + ((-3276531 : ℝ) / 68359375 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_2 s := by
  have hc0 : 0 ≤ ((-983654594461630015747831682761625773 : ℝ) / 3307500000000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 5767822265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-131694728481038675040370929286523 : ℝ) / 315000000000000000000000000000 +
      (15650762756554078452739 : ℝ) / 52734375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-84252300083114367099362323709 : ℝ) / 315000000000000000000000000 +
      (5543593151344433873 : ℝ) / 29296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-14556911507425368206224651 : ℝ) / 157500000000000000000000 +
      (1210018064520079487 : ℝ) / 18457031250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-17419783095951121027 : ℝ) / 984375000000000000 + (1541684164858777 : ℝ) /
      123046875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1926627470555863 : ℝ) / 1050000000000000 + (1784351503453 : ℝ) / 1367187500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-7267857721 : ℝ) / 70000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2663 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2663 : ℝ) / 1000000 * (s + (42763 : ℝ) / 5000) * (s + (5093 : ℝ) / 2500) * (s +
      (13091 : ℝ) / 10000) * ((s + (78499 : ℝ) / 10000) ^ 2 + ((41373 : ℝ) / 10000) ^ 2) * ((s -
      (6609 : ℝ) / 2000) ^ 2 + ((201 : ℝ) / 2000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-983654594461630015747831682761625773 : ℝ) / 3307500000000000000000000000000000
      + (1226259412779464601252803 : ℝ) / 5767822265625000000000 * Real.sqrt 2) +
      ((-131694728481038675040370929286523 : ℝ) / 315000000000000000000000000000 +
      (15650762756554078452739 : ℝ) / 52734375000000000000 * Real.sqrt 2) * s +
      ((-84252300083114367099362323709 : ℝ) / 315000000000000000000000000 + (5543593151344433873
      : ℝ) / 29296875000000000 * Real.sqrt 2) * s ^ 2 + ((-14556911507425368206224651 : ℝ) /
      157500000000000000000000 + (1210018064520079487 : ℝ) / 18457031250000000 * Real.sqrt 2) *
      s ^ 3 + ((-17419783095951121027 : ℝ) / 984375000000000000 + (1541684164858777 : ℝ) /
      123046875000000 * Real.sqrt 2) * s ^ 4 + ((-1926627470555863 : ℝ) / 1050000000000000 +
      (1784351503453 : ℝ) / 1367187500000 * Real.sqrt 2) * s ^ 5
      + ((-7267857721 : ℝ) / 70000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2663 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_2 s - (2663 : ℝ) / 1000000 * (s + (42763 : ℝ) / 5000) * (s + (5093 : ℝ)
      / 2500) * (s + (13091 : ℝ) / 10000) * ((s + (78499 : ℝ) / 10000) ^ 2 + ((41373 : ℝ) / 10000) ^
      2) * ((s - (6609 : ℝ) / 2000) ^ 2 + ((201 : ℝ) / 2000) ^ 2) =
      ((-983654594461630015747831682761625773 : ℝ) / 3307500000000000000000000000000000 +
      (1226259412779464601252803 : ℝ) / 5767822265625000000000 * Real.sqrt 2) +
      ((-131694728481038675040370929286523 : ℝ) / 315000000000000000000000000000 +
      (15650762756554078452739 : ℝ) / 52734375000000000000 * Real.sqrt 2) * s +
      ((-84252300083114367099362323709 : ℝ) / 315000000000000000000000000 + (5543593151344433873
      : ℝ) / 29296875000000000 * Real.sqrt 2) * s ^ 2 + ((-14556911507425368206224651 : ℝ) /
      157500000000000000000000 + (1210018064520079487 : ℝ) / 18457031250000000 * Real.sqrt 2) *
      s ^ 3 + ((-17419783095951121027 : ℝ) / 984375000000000000 + (1541684164858777 : ℝ) /
      123046875000000 * Real.sqrt 2) * s ^ 4 + ((-1926627470555863 : ℝ) / 1050000000000000 +
      (1784351503453 : ℝ) / 1367187500000 * Real.sqrt 2) * s ^ 5
      + ((-7267857721 : ℝ) / 70000000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2663 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_2
    ring
  linarith

private def uBeta_scTail3_3 (s : ℝ) : ℝ :=
  ((-10344008606375529337755313 : ℝ) / 42057037353515625000000 + (102411637007530797489631 : ℝ) /
    480651855468750000000 * Real.sqrt 2) + ((-59064038109034522402723 : ℝ) / 160217285156250000000 +
    (45766476291346383196637 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
    ((-10410059142055945844539 : ℝ) / 38452148437500000000 + (97264538980800394187 : ℝ) /
    512695312500000000 * Real.sqrt 2) * s ^ 2 + ((-39217429821701396063 : ℝ) / 384521484375000000 +
    (8083111614606674483 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3 + ((-187463629191144371
    : ℝ) / 10253906250000000 + (514500520457527 : ℝ) / 41015625000000 * Real.sqrt 2) * s ^ 4 +
    ((-10276526333 : ℝ) / 6835937500 + (16066398721981 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
    + ((-29535356 : ℝ) / 615234375 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_3 s := by
  have hc0 : 0 ≤ ((-20621697394172784985726825760732529823 : ℝ) /
      68906250000000000000000000000000000 + (102411637007530797489631 : ℝ) / 480651855468750000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-550086420979639552291495091334041 : ℝ) / 1312500000000000000000000000000 +
      (45766476291346383196637 : ℝ) / 153808593750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-105592265058531255879352750339 : ℝ) / 393750000000000000000000000 +
      (97264538980800394187 : ℝ) / 512695312500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-29171380883324166824651941 : ℝ) / 315000000000000000000000 +
      (8083111614606674483 : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-186084804479561954243 : ℝ) / 10500000000000000000 + (514500520457527 : ℝ) /
      41015625000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1284405179375183 : ℝ) / 700000000000000 + (16066398721981 : ℝ) / 12304687500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3266970937 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2631 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2631 : ℝ) / 1000000 * (s + (90051 : ℝ) / 10000) * (s + (4857 : ℝ) / 2500) * (s +
      (13899 : ℝ) / 10000) * ((s + (38659 : ℝ) / 5000) ^ 2 + ((20011 : ℝ) / 5000) ^ 2) * ((s -
      (33141 : ℝ) / 10000) ^ 2 + ((1099 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-20621697394172784985726825760732529823 : ℝ) /
      68906250000000000000000000000000000 + (102411637007530797489631 : ℝ) / 480651855468750000000 *
      Real.sqrt 2) + ((-550086420979639552291495091334041 : ℝ) / 1312500000000000000000000000000 +
      (45766476291346383196637 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
      ((-105592265058531255879352750339 : ℝ) / 393750000000000000000000000 + (97264538980800394187
      : ℝ) / 512695312500000000 * Real.sqrt 2) * s ^ 2 + ((-29171380883324166824651941 : ℝ) /
      315000000000000000000000 + (8083111614606674483 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 3 + ((-186084804479561954243 : ℝ) / 10500000000000000000 + (514500520457527 : ℝ) /
      41015625000000 * Real.sqrt 2) * s ^ 4 + ((-1284405179375183 : ℝ) / 700000000000000 +
      (16066398721981 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-3266970937 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2631 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_3 s - (2631 : ℝ) / 1000000 * (s + (90051 : ℝ) / 10000) * (s + (4857
      : ℝ) / 2500) * (s + (13899 : ℝ) / 10000) * ((s + (38659 : ℝ) / 5000) ^ 2 + ((20011 : ℝ) /
      5000) ^ 2) * ((s - (33141 : ℝ) / 10000) ^ 2 + ((1099 : ℝ) / 10000) ^ 2) =
      ((-20621697394172784985726825760732529823 : ℝ) / 68906250000000000000000000000000000 +
      (102411637007530797489631 : ℝ) / 480651855468750000000 * Real.sqrt 2) +
      ((-550086420979639552291495091334041 : ℝ) / 1312500000000000000000000000000 +
      (45766476291346383196637 : ℝ) / 153808593750000000000 * Real.sqrt 2) * s +
      ((-105592265058531255879352750339 : ℝ) / 393750000000000000000000000 + (97264538980800394187
      : ℝ) / 512695312500000000 * Real.sqrt 2) * s ^ 2 + ((-29171380883324166824651941 : ℝ) /
      315000000000000000000000 + (8083111614606674483 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 3 + ((-186084804479561954243 : ℝ) / 10500000000000000000 + (514500520457527 : ℝ) /
      41015625000000 * Real.sqrt 2) * s ^ 4 + ((-1284405179375183 : ℝ) / 700000000000000 +
      (16066398721981 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-3266970937 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2631 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_3
    ring
  linarith

private def uBeta_scTail3_4 (s : ℝ) : ℝ :=
  ((-5189367678584929964423569 : ℝ) / 21028518676757812500000 + (256589495832354519641981317 : ℝ) /
    1201629638671875000000000 * Real.sqrt 2) + ((-5923873831035225498647 : ℝ) / 16021728515625000000
    + (114713053079877119900305391 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
    ((-41734944434530317175571 : ℝ) / 153808593750000000000 + (121895982539875843714693 : ℝ) /
    640869140625000000000 * Real.sqrt 2) * s ^ 2 + ((-11225153368687452197 : ℝ) / 109863281250000000
    + (632771267925486445867 : ℝ) / 9613037109375000000 * Real.sqrt 2) * s ^ 3 +
    ((-62585963554172703 : ℝ) / 3417968750000000 + (171702564364393 : ℝ) / 13671875000000 *
    Real.sqrt 2) * s ^ 4 + ((-30876187207 : ℝ) / 20507812500 + (16073651425837 : ℝ) / 12304687500000
    * Real.sqrt 2) * s ^ 5
    + ((-29581933 : ℝ) / 615234375 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_4 s := by
  have hc0 : 0 ≤ ((-4107450220572720550617421307099680061077 : ℝ) /
      13781250000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      1201629638671875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-13789508203544956677964309745315149 : ℝ) / 32812500000000000000000000000000 +
      (114713053079877119900305391 : ℝ) / 384521484375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-42354011123094912009176972046893 : ℝ) / 157500000000000000000000000000 +
      (121895982539875843714693 : ℝ) / 640869140625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-417601100468821973577340469 : ℝ) / 4500000000000000000000000 +
      (632771267925486445867 : ℝ) / 9613037109375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-3105097595870248617921 : ℝ) / 175000000000000000000 + (171702564364393 : ℝ) /
      13671875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-192844302418225751 : ℝ) / 105000000000000000 + (16073651425837 : ℝ) /
      12304687500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3270505631 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1311 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1311 : ℝ) / 500000 * (s + (45641 : ℝ) / 5000) * (s + (20501 : ℝ) / 10000) * (s +
      (12727 : ℝ) / 10000) * ((s + (38579 : ℝ) / 5000) ^ 2 + ((19579 : ℝ) / 5000) ^ 2) * ((s -
      (16557 : ℝ) / 5000) ^ 2 + ((2189 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-4107450220572720550617421307099680061077 : ℝ) /
      13781250000000000000000000000000000000 + (256589495832354519641981317 : ℝ) /
      1201629638671875000000000 * Real.sqrt 2) + ((-13789508203544956677964309745315149 : ℝ) /
      32812500000000000000000000000000 + (114713053079877119900305391 : ℝ) /
      384521484375000000000000 * Real.sqrt 2) * s + ((-42354011123094912009176972046893 : ℝ) /
      157500000000000000000000000000 + (121895982539875843714693 : ℝ) / 640869140625000000000 *
      Real.sqrt 2) * s ^ 2 + ((-417601100468821973577340469 : ℝ) / 4500000000000000000000000 +
      (632771267925486445867 : ℝ) / 9613037109375000000 * Real.sqrt 2) * s ^ 3 +
      ((-3105097595870248617921 : ℝ) / 175000000000000000000 + (171702564364393 : ℝ) /
      13671875000000 * Real.sqrt 2) * s ^ 4 + ((-192844302418225751 : ℝ) / 105000000000000000 +
      (16073651425837 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-3270505631 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1311 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_4 s - (1311 : ℝ) / 500000 * (s + (45641 : ℝ) / 5000) * (s + (20501 : ℝ)
      / 10000) * (s + (12727 : ℝ) / 10000) * ((s + (38579 : ℝ) / 5000) ^ 2 + ((19579 : ℝ) / 5000) ^
      2) * ((s - (16557 : ℝ) / 5000) ^ 2 + ((2189 : ℝ) / 100000) ^ 2) =
      ((-4107450220572720550617421307099680061077 : ℝ) / 13781250000000000000000000000000000000 +
      (256589495832354519641981317 : ℝ) / 1201629638671875000000000 * Real.sqrt 2) +
      ((-13789508203544956677964309745315149 : ℝ) / 32812500000000000000000000000000 +
      (114713053079877119900305391 : ℝ) / 384521484375000000000000 * Real.sqrt 2) * s +
      ((-42354011123094912009176972046893 : ℝ) / 157500000000000000000000000000 +
      (121895982539875843714693 : ℝ) / 640869140625000000000 * Real.sqrt 2) * s ^ 2 +
      ((-417601100468821973577340469 : ℝ) / 4500000000000000000000000 + (632771267925486445867 : ℝ)
      / 9613037109375000000 * Real.sqrt 2) * s ^ 3 + ((-3105097595870248617921 : ℝ) /
      175000000000000000000 + (171702564364393 : ℝ) / 13671875000000 * Real.sqrt 2) * s ^ 4 +
      ((-192844302418225751 : ℝ) / 105000000000000000 + (16073651425837 : ℝ) / 12304687500000 *
      Real.sqrt 2) * s ^ 5
      + ((-3270505631 : ℝ) / 31500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1311 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_4
    ring
  linarith

private def uBeta_scTail3_5 (s : ℝ) : ℝ :=
  ((-2440679128484196890203289611 : ℝ) / 9857118129730224609375000 + (385727892648917055654507739
    : ℝ) / 1802444458007812500000000 * Real.sqrt 2) + ((-13925152340656166223317203 : ℝ) /
    37550926208496093750000 + (172516101528786787673849329 : ℝ) / 576782226562500000000000 *
    Real.sqrt 2) * s + ((-1867405705598836706328553 : ℝ) / 6866455078125000000000 +
    (2036867126318847939089 : ℝ) / 10681152343750000000 * Real.sqrt 2) * s ^ 2 +
    ((-3935873859427702313 : ℝ) / 38452148437500000 + (3043450857775772798933 : ℝ) /
    46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-112831369450525601 : ℝ) / 6152343750000000 +
    (309429743715929 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 4
    + ((-6184559083 : ℝ) / 4101562500 + (357353814281 : ℝ) / 273437500000 * Real.sqrt 2) * s ^ 5
    + ((-1975234 : ℝ) / 41015625 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_5 s := by
  have hc0 : 0 ≤ ((-4948848532538943512125416040003591391029 : ℝ) /
      16537500000000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      1802444458007812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-5184516567084906564973264587190301 : ℝ) / 12304687500000000000000000000000 +
      (172516101528786787673849329 : ℝ) / 576782226562500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-6066356292321340455981114564767 : ℝ) / 22500000000000000000000000000 +
      (2036867126318847939089 : ℝ) / 10681152343750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1464648687453936719141953073 : ℝ) / 15750000000000000000000000 +
      (3043450857775772798933 : ℝ) / 46142578125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-27978583341939011500631 : ℝ) / 1575000000000000000000 + (309429743715929 : ℝ) /
      24609375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-96469123351842593 : ℝ) / 52500000000000000 + (357353814281 : ℝ) / 273437500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1090224997 : ℝ) / 10500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-657 : ℝ) / 250000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (657 : ℝ) / 250000 * (s + (90271 : ℝ) / 10000) * (s + (2021 : ℝ) / 1000) * (s +
      (6493 : ℝ) / 5000) * ((s + (77361 : ℝ) / 10000) ^ 2 + ((9851 : ℝ) / 2500) ^ 2) * ((s - (8293
      : ℝ) / 2500) ^ 2 + ((3287 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-4948848532538943512125416040003591391029 : ℝ) /
      16537500000000000000000000000000000000 + (385727892648917055654507739 : ℝ) /
      1802444458007812500000000 * Real.sqrt 2) + ((-5184516567084906564973264587190301 : ℝ) /
      12304687500000000000000000000000 + (172516101528786787673849329 : ℝ) /
      576782226562500000000000 * Real.sqrt 2) * s + ((-6066356292321340455981114564767 : ℝ) /
      22500000000000000000000000000 + (2036867126318847939089 : ℝ) / 10681152343750000000 *
      Real.sqrt 2) * s ^ 2 + ((-1464648687453936719141953073 : ℝ) / 15750000000000000000000000 +
      (3043450857775772798933 : ℝ) / 46142578125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-27978583341939011500631 : ℝ) / 1575000000000000000000 + (309429743715929 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 4 + ((-96469123351842593 : ℝ) / 52500000000000000 +
      (357353814281 : ℝ) / 273437500000 * Real.sqrt 2) * s ^ 5
      + ((-1090224997 : ℝ) / 10500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-657 : ℝ) / 250000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_5 s - (657 : ℝ) / 250000 * (s + (90271 : ℝ) / 10000) * (s + (2021 : ℝ)
      / 1000) * (s + (6493 : ℝ) / 5000) * ((s + (77361 : ℝ) / 10000) ^ 2 + ((9851 : ℝ) / 2500) ^ 2)
      * ((s - (8293 : ℝ) / 2500) ^ 2 + ((3287 : ℝ) / 100000) ^ 2) =
      ((-4948848532538943512125416040003591391029 : ℝ) / 16537500000000000000000000000000000000 +
      (385727892648917055654507739 : ℝ) / 1802444458007812500000000 * Real.sqrt 2) +
      ((-5184516567084906564973264587190301 : ℝ) / 12304687500000000000000000000000 +
      (172516101528786787673849329 : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s +
      ((-6066356292321340455981114564767 : ℝ) / 22500000000000000000000000000 +
      (2036867126318847939089 : ℝ) / 10681152343750000000 * Real.sqrt 2) * s ^ 2 +
      ((-1464648687453936719141953073 : ℝ) / 15750000000000000000000000 + (3043450857775772798933
      : ℝ) / 46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-27978583341939011500631 : ℝ) /
      1575000000000000000000 + (309429743715929 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 4 +
      ((-96469123351842593 : ℝ) / 52500000000000000 + (357353814281 : ℝ) / 273437500000 *
      Real.sqrt 2) * s ^ 5
      + ((-1090224997 : ℝ) / 10500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-657 : ℝ) / 250000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_5
    ring
  linarith

private def uBeta_scTail3_6 (s : ℝ) : ℝ :=
  ((-2612123939115530055969046627 : ℝ) / 10514259338378906250000000 +
    (161072748665527826627049698489 : ℝ) / 751018524169921875000000000 * Real.sqrt 2) +
    ((-55865414066532494278278497 : ℝ) / 150203704833984375000000 + (24022757658517809427483887833
    : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s + ((-2911463021985369085771703 : ℝ) /
    10681152343750000000000 + (24505761960713475911579 : ℝ) / 128173828125000000000 * Real.sqrt 2) *
    s ^ 2 + ((-5257271412840800543 : ℝ) / 51269531250000000 + (254134431292109824577 : ℝ) /
    3845214843750000000 * Real.sqrt 2) * s ^ 3 + ((-16144011857567761 : ℝ) / 878906250000000 +
    (103265231951527 : ℝ) / 8203125000000 * Real.sqrt 2) * s ^ 4
    + ((-10323134541 : ℝ) / 6835937500 + (3217641874481 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
    + ((-29675087 : ℝ) / 615234375 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_6 s := by
  have hc0 : 0 ≤ ((-1662060614977308587296893594093986791328441 : ℝ) /
      5512500000000000000000000000000000000000 + (161072748665527826627049698489 : ℝ) /
      751018524169921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-133060055305592061201530063106858866701 : ℝ) /
      315000000000000000000000000000000000 + (24022757658517809427483887833 : ℝ) /
      80108642578125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-11826299687492338431465633240372541 : ℝ) / 43750000000000000000000000000000 +
      (24505761960713475911579 : ℝ) / 128173828125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1222907892827561035829801003177 : ℝ) / 13125000000000000000000000000 +
      (254134431292109824577 : ℝ) / 3845214843750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-10003833714473037700084933 : ℝ) / 562500000000000000000000 + (103265231951527
      : ℝ) / 8203125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-160839505165408237857 : ℝ) / 87500000000000000000 + (3217641874481 : ℝ) /
      2460937500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-16347760223 : ℝ) / 157500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1271 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1271 : ℝ) / 500000 * (s + (103151 : ℝ) / 10000) * (s + (4771 : ℝ) / 2500) * (s +
      (14039 : ℝ) / 10000) * ((s + (1489 : ℝ) / 200) ^ 2 + ((7127 : ℝ) / 2000) ^ 2) * ((s - (333
      : ℝ) / 100) ^ 2 + ((1791 : ℝ) / 5000000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1662060614977308587296893594093986791328441 : ℝ) /
      5512500000000000000000000000000000000000 + (161072748665527826627049698489 : ℝ) /
      751018524169921875000000000 * Real.sqrt 2) + ((-133060055305592061201530063106858866701 : ℝ) /
      315000000000000000000000000000000000 + (24022757658517809427483887833 : ℝ) /
      80108642578125000000000000 * Real.sqrt 2) * s + ((-11826299687492338431465633240372541 : ℝ) /
      43750000000000000000000000000000 + (24505761960713475911579 : ℝ) / 128173828125000000000 *
      Real.sqrt 2) * s ^ 2 + ((-1222907892827561035829801003177 : ℝ) / 13125000000000000000000000000
      + (254134431292109824577 : ℝ) / 3845214843750000000 * Real.sqrt 2) * s ^ 3 +
      ((-10003833714473037700084933 : ℝ) / 562500000000000000000000 + (103265231951527 : ℝ) /
      8203125000000 * Real.sqrt 2) * s ^ 4 + ((-160839505165408237857 : ℝ) / 87500000000000000000 +
      (3217641874481 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-16347760223 : ℝ) / 157500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1271 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_6 s - (1271 : ℝ) / 500000 * (s + (103151 : ℝ) / 10000) * (s + (4771
      : ℝ) / 2500) * (s + (14039 : ℝ) / 10000) * ((s + (1489 : ℝ) / 200) ^ 2 + ((7127 : ℝ) / 2000) ^
      2) * ((s - (333 : ℝ) / 100) ^ 2 + ((1791 : ℝ) / 5000000) ^ 2) =
      ((-1662060614977308587296893594093986791328441 : ℝ) / 5512500000000000000000000000000000000000
      + (161072748665527826627049698489 : ℝ) / 751018524169921875000000000 * Real.sqrt 2) +
      ((-133060055305592061201530063106858866701 : ℝ) / 315000000000000000000000000000000000 +
      (24022757658517809427483887833 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s +
      ((-11826299687492338431465633240372541 : ℝ) / 43750000000000000000000000000000 +
      (24505761960713475911579 : ℝ) / 128173828125000000000 * Real.sqrt 2) * s ^ 2 +
      ((-1222907892827561035829801003177 : ℝ) / 13125000000000000000000000000 +
      (254134431292109824577 : ℝ) / 3845214843750000000 * Real.sqrt 2) * s ^ 3 +
      ((-10003833714473037700084933 : ℝ) / 562500000000000000000000 + (103265231951527 : ℝ) /
      8203125000000 * Real.sqrt 2) * s ^ 4 + ((-160839505165408237857 : ℝ) / 87500000000000000000 +
      (3217641874481 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-16347760223 : ℝ) / 157500000000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-1271 : ℝ) / 500000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_6
    ring
  linarith

private def uBeta_scTail3_7 (s : ℝ) : ℝ :=
  ((-668592484662153275178472521619 : ℝ) / 2682209014892578125000000000 +
    (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) +
    ((-16008780865122125571915997 : ℝ) / 42915344238281250000000 + (2257979737031010933433968949
    : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s + ((-468978620578700367727247 : ℝ) /
    1716613769531250000000 + (1754947574013479982659 : ℝ) / 9155273437500000000 * Real.sqrt 2) *
    s ^ 2 + ((-1128583661699566063 : ℝ) / 10986328125000000 + (16168196000554999729 : ℝ) /
    244140625000000000 * Real.sqrt 2) * s ^ 3 + ((-16169267912014363 : ℝ) / 878906250000000 +
    (73848207683777 : ℝ) / 5859375000000 * Real.sqrt 2) * s ^ 4
    + ((-4430858833 : ℝ) / 2929687500 + (2299359230731 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
    + ((-4245952 : ℝ) / 87890625 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
    + (1982 : ℝ) / 984375 * Real.sqrt 2 * s ^ 7

private theorem uBeta_scTail3_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_scTail3_7 s := by
  have hc0 : 0 ≤ ((-105609120667683509748796192128916943 : ℝ) / 351562500000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-953450312264555653271004035686979 : ℝ) / 2250000000000000000000000000000 +
      (2257979737031010933433968949 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1524530478474658340522421778417 : ℝ) / 5625000000000000000000000000 +
      (1754947574013479982659 : ℝ) / 9155273437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-840648654293944022276104127 : ℝ) / 9000000000000000000000000 +
      (16168196000554999729 : ℝ) / 244140625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-80052339234524489879 : ℝ) / 4500000000000000000 + (73848207683777 : ℝ) /
      5859375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-55218200463473767 : ℝ) / 30000000000000000 + (2299359230731 : ℝ) / 1757812500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-73168349 : ℝ) / 703125000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-2769 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (2769 : ℝ) / 1000000 * (s + (74839 : ℝ) / 10000) * (s + (52 : ℝ) / 25) * (s + (101
      : ℝ) / 80) * ((s + (9971 : ℝ) / 1250) ^ 2 + ((11583 : ℝ) / 2500) ^ 2) * ((s - (8307 : ℝ) /
      2500) ^ 2 + ((1791 : ℝ) / 100000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-105609120667683509748796192128916943 : ℝ) / 351562500000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) +
      ((-953450312264555653271004035686979 : ℝ) / 2250000000000000000000000000000 +
      (2257979737031010933433968949 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-1524530478474658340522421778417 : ℝ) / 5625000000000000000000000000 +
      (1754947574013479982659 : ℝ) / 9155273437500000000 * Real.sqrt 2) * s ^ 2 +
      ((-840648654293944022276104127 : ℝ) / 9000000000000000000000000 + (16168196000554999729 : ℝ) /
      244140625000000000 * Real.sqrt 2) * s ^ 3 + ((-80052339234524489879 : ℝ) / 4500000000000000000
      + (73848207683777 : ℝ) / 5859375000000 * Real.sqrt 2) * s ^ 4 + ((-55218200463473767 : ℝ) /
      30000000000000000 + (2299359230731 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-73168349 : ℝ) / 703125000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2769 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_scTail3_7 s - (2769 : ℝ) / 1000000 * (s + (74839 : ℝ) / 10000) * (s + (52 : ℝ)
      / 25) * (s + (101 : ℝ) / 80) * ((s + (9971 : ℝ) / 1250) ^ 2 + ((11583 : ℝ) / 2500) ^ 2) * ((s
      - (8307 : ℝ) / 2500) ^ 2 + ((1791 : ℝ) / 100000) ^ 2) =
      ((-105609120667683509748796192128916943 : ℝ) / 351562500000000000000000000000000 +
      (720655445656078361022717277 : ℝ) / 3352761268615722656250000 * Real.sqrt 2) +
      ((-953450312264555653271004035686979 : ℝ) / 2250000000000000000000000000000 +
      (2257979737031010933433968949 : ℝ) / 7510185241699218750000000 * Real.sqrt 2) * s +
      ((-1524530478474658340522421778417 : ℝ) / 5625000000000000000000000000 +
      (1754947574013479982659 : ℝ) / 9155273437500000000 * Real.sqrt 2) * s ^ 2 +
      ((-840648654293944022276104127 : ℝ) / 9000000000000000000000000 + (16168196000554999729 : ℝ) /
      244140625000000000 * Real.sqrt 2) * s ^ 3 + ((-80052339234524489879 : ℝ) / 4500000000000000000
      + (73848207683777 : ℝ) / 5859375000000 * Real.sqrt 2) * s ^ 4 + ((-55218200463473767 : ℝ) /
      30000000000000000 + (2299359230731 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-73168349 : ℝ) / 703125000 + (262616 : ℝ) / 3515625 * Real.sqrt 2) * s ^ 6
      + ((-2769 : ℝ) / 1000000 + (1982 : ℝ) / 984375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_scTail3_7
    ring
  linarith

private theorem u_scTail3_bern (v s : ℝ) :
    uScTailB 3 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_scTail3_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_scTail3_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_scTail3_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_scTail3_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_scTail3_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_scTail3_5 s + 7 * v ^ 6 * (1 - v) * uBeta_scTail3_6 s
      + v ^ 7 * uBeta_scTail3_7 s
      := by
  unfold uScTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_scTail3_0 uBeta_scTail3_1
    uBeta_scTail3_2 uBeta_scTail3_3 uBeta_scTail3_4 uBeta_scTail3_5 uBeta_scTail3_6 uBeta_scTail3_7
  ring

private theorem u_scTail3_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uScTailB 3 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_scTail3_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_scTail3_0_nonneg hs) (uBeta_scTail3_1_nonneg hs) (uBeta_scTail3_2_nonneg hs)
    (uBeta_scTail3_3_nonneg hs) (uBeta_scTail3_4_nonneg hs) (uBeta_scTail3_5_nonneg hs)
    (uBeta_scTail3_6_nonneg hs) (uBeta_scTail3_7_nonneg hs)

/-! ### Test polynomial `spPair0` -/

private def uBeta_spPair0_0 (s : ℝ) : ℝ :=
  ((-4078378543 : ℝ) / 80000 + (34606648243 : ℝ) / 960000 * Real.sqrt 2)
    + ((-30490891815157 : ℝ) / 504000000 + (17255562113707 : ℝ) / 403200000 * Real.sqrt 2) * s
    + ((-2182750215557 : ℝ) / 72000000 + (386094306419 : ℝ) / 18000000 * Real.sqrt 2) * s ^ 2
    + ((-70926087899 : ℝ) / 9000000 + (25075043539 : ℝ) / 4500000 * Real.sqrt 2) * s ^ 3
    + ((-44117081 : ℝ) / 40000 + (175289503 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
    + ((-5165227 : ℝ) / 62500 + (2920687 : ℝ) / 50000 * Real.sqrt 2) * s ^ 5
    + ((-147818 : ℝ) / 46875 + (316532 : ℝ) / 140625 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_0 s := by
  have hc0 : 0 ≤ ((-159313695254038435209639217 : ℝ) / 3125000000000000000000 + (34606648243 : ℝ) /
      960000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-3723357679205153997697037 : ℝ) / 61523437500000000000 + (17255562113707 : ℝ) /
      403200000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-8531316362506622233697 : ℝ) / 281250000000000000 + (386094306419 : ℝ) / 18000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1108103650907134403 : ℝ) / 140625000000000 + (25075043539 : ℝ) / 4500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-55080621227811 : ℝ) / 50000000000 + (175289503 : ℝ) / 225000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-10324392533 : ℝ) / 125000000 + (2920687 : ℝ) / 50000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4767607 : ℝ) / 1500000 + (316532 : ℝ) / 140625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (2499 : ℝ) / 500) * (s + (629 : ℝ) / 500) * (s + (31 : ℝ) /
      1000) * ((s + (2021 : ℝ) / 250) ^ 2 + ((113 : ℝ) / 100) ^ 2) * ((s - (4989 : ℝ) / 1000) ^ 2 +
      ((403 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-159313695254038435209639217 : ℝ) / 3125000000000000000000 + (34606648243 : ℝ) /
      960000 * Real.sqrt 2) + ((-3723357679205153997697037 : ℝ) / 61523437500000000000 +
      (17255562113707 : ℝ) / 403200000 * Real.sqrt 2) * s + ((-8531316362506622233697 : ℝ) /
      281250000000000000 + (386094306419 : ℝ) / 18000000 * Real.sqrt 2) * s ^ 2 +
      ((-1108103650907134403 : ℝ) / 140625000000000 + (25075043539 : ℝ) / 4500000 * Real.sqrt 2) *
      s ^ 3 + ((-55080621227811 : ℝ) / 50000000000 + (175289503 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-10324392533 : ℝ) / 125000000 + (2920687 : ℝ) / 50000 * Real.sqrt 2) * s ^ 5
      + ((-4767607 : ℝ) / 1500000 + (316532 : ℝ) / 140625 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_0 s - (1 : ℝ) / 500 * (s + (2499 : ℝ) / 500) * (s + (629 : ℝ) / 500) *
      (s + (31 : ℝ) / 1000) * ((s + (2021 : ℝ) / 250) ^ 2 + ((113 : ℝ) / 100) ^ 2) * ((s - (4989
      : ℝ) / 1000) ^ 2 + ((403 : ℝ) / 1000) ^ 2) = ((-159313695254038435209639217 : ℝ) /
      3125000000000000000000 + (34606648243 : ℝ) / 960000 * Real.sqrt 2) +
      ((-3723357679205153997697037 : ℝ) / 61523437500000000000 + (17255562113707 : ℝ) / 403200000 *
      Real.sqrt 2) * s + ((-8531316362506622233697 : ℝ) / 281250000000000000 + (386094306419 : ℝ) /
      18000000 * Real.sqrt 2) * s ^ 2 + ((-1108103650907134403 : ℝ) / 140625000000000 + (25075043539
      : ℝ) / 4500000 * Real.sqrt 2) * s ^ 3
      + ((-55080621227811 : ℝ) / 50000000000 + (175289503 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-10324392533 : ℝ) / 125000000 + (2920687 : ℝ) / 50000 * Real.sqrt 2) * s ^ 5
      + ((-4767607 : ℝ) / 1500000 + (316532 : ℝ) / 140625 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_0
    ring
  linarith

private def uBeta_spPair0_1 (s : ℝ) : ℝ :=
  ((-187816200296387 : ℝ) / 3675000000 + (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) +
    ((-3183349361066081 : ℝ) / 52500000000 + (3860425981822447 : ℝ) / 90000000000 * Real.sqrt 2) * s
    + ((-4784022425625677 : ℝ) / 157500000000 + (1692435898900289 : ℝ) / 78750000000 * Real.sqrt 2)
    * s ^ 2 + ((-62156463837877 : ℝ) / 7875000000 + (175797556676383 : ℝ) / 31500000000 *
    Real.sqrt 2) * s ^ 3
    + ((-2898538205779 : ℝ) / 2625000000 + (1535560694117 : ℝ) / 1968750000 * Real.sqrt 2) * s ^ 4
    + ((-67847547967 : ℝ) / 820312500 + (63940201189 : ℝ) / 1093750000 * Real.sqrt 2) * s ^ 5
    + ((-646983212 : ℝ) / 205078125 + (1385386424 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_1 s := by
  have hc0 : 0 ≤ ((-3756363530071614336767365741 : ℝ) / 73500000000000000000000 + (13280761324836469
      : ℝ) / 367500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-127380021491945262784873319 : ℝ) / 2100000000000000000000 + (3860425981822447
      : ℝ) / 90000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-478664952226859538762047 : ℝ) / 15750000000000000000 + (1692435898900289 : ℝ) /
      78750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-248603302365379556593 : ℝ) / 31500000000000000 + (175797556676383 : ℝ) /
      31500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1447690224120767 : ℝ) / 1312500000000 + (1535560694117 : ℝ) / 1968750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-4339507968673 : ℝ) / 52500000000 + (63940201189 : ℝ) / 1093750000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-10420493267 : ℝ) / 3281250000 + (1385386424 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (581 : ℝ) / 125) * (s + (1383 : ℝ) / 1000) * (s + (1 : ℝ) / 40)
      * ((s - (1277 : ℝ) / 250) ^ 2 + ((47 : ℝ) / 200) ^ 2) * ((s + (7319 : ℝ) / 1000) ^ 2 + ((807
      : ℝ) / 250) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3756363530071614336767365741 : ℝ) / 73500000000000000000000 +
      (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) + ((-127380021491945262784873319 : ℝ) /
      2100000000000000000000 + (3860425981822447 : ℝ) / 90000000000 * Real.sqrt 2) * s +
      ((-478664952226859538762047 : ℝ) / 15750000000000000000 + (1692435898900289 : ℝ) / 78750000000
      * Real.sqrt 2) * s ^ 2 + ((-248603302365379556593 : ℝ) / 31500000000000000 + (175797556676383
      : ℝ) / 31500000000 * Real.sqrt 2) * s ^ 3 + ((-1447690224120767 : ℝ) / 1312500000000 +
      (1535560694117 : ℝ) / 1968750000 * Real.sqrt 2) * s ^ 4
      + ((-4339507968673 : ℝ) / 52500000000 + (63940201189 : ℝ) / 1093750000 * Real.sqrt 2) * s ^ 5
      + ((-10420493267 : ℝ) / 3281250000 + (1385386424 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_1 s - (1 : ℝ) / 500 * (s + (581 : ℝ) / 125) * (s + (1383 : ℝ) / 1000) *
      (s + (1 : ℝ) / 40) * ((s - (1277 : ℝ) / 250) ^ 2 + ((47 : ℝ) / 200) ^ 2) * ((s + (7319 : ℝ) /
      1000) ^ 2 + ((807 : ℝ) / 250) ^ 2) = ((-3756363530071614336767365741 : ℝ) /
      73500000000000000000000 + (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) +
      ((-127380021491945262784873319 : ℝ) / 2100000000000000000000 + (3860425981822447 : ℝ) /
      90000000000 * Real.sqrt 2) * s + ((-478664952226859538762047 : ℝ) / 15750000000000000000 +
      (1692435898900289 : ℝ) / 78750000000 * Real.sqrt 2) * s ^ 2 + ((-248603302365379556593 : ℝ) /
      31500000000000000 + (175797556676383 : ℝ) / 31500000000 * Real.sqrt 2) * s ^ 3 +
      ((-1447690224120767 : ℝ) / 1312500000000 + (1535560694117 : ℝ) / 1968750000 * Real.sqrt 2) *
      s ^ 4
      + ((-4339507968673 : ℝ) / 52500000000 + (63940201189 : ℝ) / 1093750000 * Real.sqrt 2) * s ^ 5
      + ((-10420493267 : ℝ) / 3281250000 + (1385386424 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_1
    ring
  linarith

private def uBeta_spPair0_2 (s : ℝ) : ℝ :=
  ((-17651545543979410907 : ℝ) / 344531250000000 + (149779740943124548463 : ℝ) / 4134375000000000 *
    Real.sqrt 2) + ((-3988226522962167491 : ℝ) / 65625000000000 + (11285121935293059793 : ℝ) /
    262500000000000 * Real.sqrt 2) * s + ((-399441391166466161 : ℝ) / 13125000000000 +
    (26495555370117083 : ℝ) / 1230468750000 * Real.sqrt 2) * s ^ 2 + ((-38907963852774127 : ℝ) /
    4921875000000 + (27510970293829901 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 3 +
    ((-120912347390763 : ℝ) / 109375000000 + (40034897292727 : ℝ) / 51269531250 * Real.sqrt 2) *
    s ^ 4 + ((-6062635676761 : ℝ) / 73242187500 + (39994001421077 : ℝ) / 683593750000 * Real.sqrt 2)
    * s ^ 5 + ((-647262674 : ℝ) / 205078125 + (1385945348 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_2 s := by
  have hc0 : 0 ≤ ((-28242721629402242682008059997 : ℝ) / 551250000000000000000000 +
      (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-15958639120220184294079991 : ℝ) / 262500000000000000000 + (11285121935293059793
      : ℝ) / 262500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-319728649084337587082761 : ℝ) / 10500000000000000000 + (26495555370117083 : ℝ) /
      1230468750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-248989100540292214387 : ℝ) / 31500000000000000 + (27510970293829901 : ℝ) /
      4921875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1932492285387723 : ℝ) / 1750000000000 + (40034897292727 : ℝ) / 51269531250 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-193880662578227 : ℝ) / 2343750000000 + (39994001421077 : ℝ) / 683593750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20849548693 : ℝ) / 6562500000 + (1385945348 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (1161 : ℝ) / 250) * (s + (69 : ℝ) / 50) * (s + (21 : ℝ) / 1000)
      * ((s - (1023 : ℝ) / 200) ^ 2 + ((117 : ℝ) / 500) ^ 2) * ((s + (7317 : ℝ) / 1000) ^ 2 + ((1613
      : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-28242721629402242682008059997 : ℝ) / 551250000000000000000000 +
      (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) + ((-15958639120220184294079991
      : ℝ) / 262500000000000000000 + (11285121935293059793 : ℝ) / 262500000000000 * Real.sqrt 2) * s
      + ((-319728649084337587082761 : ℝ) / 10500000000000000000 + (26495555370117083 : ℝ) /
      1230468750000 * Real.sqrt 2) * s ^ 2 + ((-248989100540292214387 : ℝ) / 31500000000000000 +
      (27510970293829901 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 3 + ((-1932492285387723 : ℝ) /
      1750000000000 + (40034897292727 : ℝ) / 51269531250 * Real.sqrt 2) * s ^ 4 + ((-193880662578227
      : ℝ) / 2343750000000 + (39994001421077 : ℝ) / 683593750000 * Real.sqrt 2) * s ^ 5
      + ((-20849548693 : ℝ) / 6562500000 + (1385945348 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_2 s - (1 : ℝ) / 500 * (s + (1161 : ℝ) / 250) * (s + (69 : ℝ) / 50) * (s
      + (21 : ℝ) / 1000) * ((s - (1023 : ℝ) / 200) ^ 2 + ((117 : ℝ) / 500) ^ 2) * ((s + (7317 : ℝ) /
      1000) ^ 2 + ((1613 : ℝ) / 500) ^ 2) = ((-28242721629402242682008059997 : ℝ) /
      551250000000000000000000 + (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) +
      ((-15958639120220184294079991 : ℝ) / 262500000000000000000 + (11285121935293059793 : ℝ) /
      262500000000000 * Real.sqrt 2) * s + ((-319728649084337587082761 : ℝ) / 10500000000000000000 +
      (26495555370117083 : ℝ) / 1230468750000 * Real.sqrt 2) * s ^ 2 + ((-248989100540292214387 : ℝ)
      / 31500000000000000 + (27510970293829901 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 3 +
      ((-1932492285387723 : ℝ) / 1750000000000 + (40034897292727 : ℝ) / 51269531250 * Real.sqrt 2) *
      s ^ 4 + ((-193880662578227 : ℝ) / 2343750000000 + (39994001421077 : ℝ) / 683593750000 *
      Real.sqrt 2) * s ^ 5
      + ((-20849548693 : ℝ) / 6562500000 + (1385945348 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_2
    ring
  linarith

private def uBeta_spPair0_3 (s : ℝ) : ℝ :=
  ((-4608187856598952814767 : ℝ) / 89721679687500000 + (39102064670171093944561 : ℝ) /
    1076660156250000000 * Real.sqrt 2) + ((-1873728620175200393639 : ℝ) / 30761718750000000 +
    (1060380799937061990991 : ℝ) / 24609375000000000 * Real.sqrt 2) * s + ((-134000807381978403083
    : ℝ) / 4394531250000000 + (663672475466187053483 : ℝ) / 30761718750000000 * Real.sqrt 2) * s ^ 2
    + ((-1932947733290088093 : ℝ) / 244140625000000 + (344420439296061636323 : ℝ) /
    61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-1891443904916358113 : ℝ) / 1708984375000000 +
    (429442309789465801 : ℝ) / 549316406250000 * Real.sqrt 2) * s ^ 4 + ((-14157399836077 : ℝ) /
    170898437500 + (40025394611981 : ℝ) / 683593750000 * Real.sqrt 2) * s ^ 5
    + ((-647542136 : ℝ) / 205078125 + (1386504272 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_3 s := by
  have hc0 : 0 ≤ ((-755010860705924136260508201853 : ℝ) / 14700000000000000000000000 +
      (39102064670171093944561 : ℝ) / 1076660156250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1919382998805037480826549867 : ℝ) / 31500000000000000000000 +
      (1060380799937061990991 : ℝ) / 24609375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-137292188631611054846849 : ℝ) / 4500000000000000000 + (663672475466187053483
      : ℝ) / 30761718750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-494792554746293277683 : ℝ) / 62500000000000000 + (344420439296061636323 : ℝ) /
      61523437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-60460421283203506491 : ℝ) / 54687500000000000 + (429442309789465801 : ℝ) /
      549316406250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-905489638199553 : ℝ) / 10937500000000 + (40025394611981 : ℝ) / 683593750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20858150227 : ℝ) / 6562500000 + (1386504272 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (4639 : ℝ) / 1000) * (s + (1377 : ℝ) / 1000) * (s + (17 : ℝ) /
      1000) * ((s - (5121 : ℝ) / 1000) ^ 2 + ((117 : ℝ) / 500) ^ 2) * ((s + (1829 : ℝ) / 250) ^ 2 +
      ((3223 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-755010860705924136260508201853 : ℝ) / 14700000000000000000000000 +
      (39102064670171093944561 : ℝ) / 1076660156250000000 * Real.sqrt 2) +
      ((-1919382998805037480826549867 : ℝ) / 31500000000000000000000 + (1060380799937061990991 : ℝ)
      / 24609375000000000 * Real.sqrt 2) * s + ((-137292188631611054846849 : ℝ) /
      4500000000000000000 + (663672475466187053483 : ℝ) / 30761718750000000 * Real.sqrt 2) * s ^ 2 +
      ((-494792554746293277683 : ℝ) / 62500000000000000 + (344420439296061636323 : ℝ) /
      61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-60460421283203506491 : ℝ) / 54687500000000000 +
      (429442309789465801 : ℝ) / 549316406250000 * Real.sqrt 2) * s ^ 4 + ((-905489638199553 : ℝ) /
      10937500000000 + (40025394611981 : ℝ) / 683593750000 * Real.sqrt 2) * s ^ 5
      + ((-20858150227 : ℝ) / 6562500000 + (1386504272 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_3 s - (1 : ℝ) / 500 * (s + (4639 : ℝ) / 1000) * (s + (1377 : ℝ) / 1000)
      * (s + (17 : ℝ) / 1000) * ((s - (5121 : ℝ) / 1000) ^ 2 + ((117 : ℝ) / 500) ^ 2) * ((s + (1829
      : ℝ) / 250) ^ 2 + ((3223 : ℝ) / 1000) ^ 2) = ((-755010860705924136260508201853 : ℝ) /
      14700000000000000000000000 + (39102064670171093944561 : ℝ) / 1076660156250000000 *
      Real.sqrt 2) + ((-1919382998805037480826549867 : ℝ) / 31500000000000000000000 +
      (1060380799937061990991 : ℝ) / 24609375000000000 * Real.sqrt 2) * s +
      ((-137292188631611054846849 : ℝ) / 4500000000000000000 + (663672475466187053483 : ℝ) /
      30761718750000000 * Real.sqrt 2) * s ^ 2 + ((-494792554746293277683 : ℝ) / 62500000000000000 +
      (344420439296061636323 : ℝ) / 61523437500000000 * Real.sqrt 2) * s ^ 3 +
      ((-60460421283203506491 : ℝ) / 54687500000000000 + (429442309789465801 : ℝ) / 549316406250000
      * Real.sqrt 2) * s ^ 4 + ((-905489638199553 : ℝ) / 10937500000000 + (40025394611981 : ℝ) /
      683593750000 * Real.sqrt 2) * s ^ 5
      + ((-20858150227 : ℝ) / 6562500000 + (1386504272 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_3
    ring
  linarith

private def uBeta_spPair0_4 (s : ℝ) : ℝ :=
  ((-769941693071911191830007 : ℝ) / 14953613281250000000 + (783985052522086314144929 : ℝ) /
    21533203125000000000 * Real.sqrt 2) + ((-670709322783741375290347 : ℝ) / 10986328125000000000 +
    (13284838737631668236221631 : ℝ) / 307617187500000000000 * Real.sqrt 2) * s +
    ((-2349560150552542244270539 : ℝ) / 76904296875000000000 + (83119818930204497405383 : ℝ) /
    3845214843750000000 * Real.sqrt 2) * s ^ 2 + ((-8469743353062860362937 : ℝ) /
    1068115234375000000 + (26949573109187085374053 : ℝ) / 4806518554687500000 * Real.sqrt 2) * s ^ 3
    + ((-811557675788848283 : ℝ) / 732421875000000 + (1504789298940899339 : ℝ) / 1922607421875000 *
    Real.sqrt 2) * s ^ 4 + ((-42505966792087 : ℝ) / 512695312500 + (40056805315837 : ℝ) /
    683593750000 * Real.sqrt 2) * s ^ 5
    + ((-647821598 : ℝ) / 205078125 + (1387063196 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_4 s := by
  have hc0 : 0 ≤ ((-63073964737806426556190846169 : ℝ) / 1225000000000000000000000 +
      (783985052522086314144929 : ℝ) / 21533203125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-687049866577027598602488673 : ℝ) / 11250000000000000000000 +
      (13284838737631668236221631 : ℝ) / 307617187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-75227209903965216934262873 : ℝ) / 2460937500000000000000 +
      (83119818930204497405383 : ℝ) / 3845214843750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-2168075856523799960177497 : ℝ) / 273437500000000000000 +
      (26949573109187085374053 : ℝ) / 4806518554687500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-3242707117904065007 : ℝ) / 2929687500000000 + (1504789298940899339 : ℝ) /
      1922607421875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1359305038499909 : ℝ) / 16406250000000 + (40056805315837 : ℝ) / 683593750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-5216684659 : ℝ) / 1640625000 + (1387063196 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (927 : ℝ) / 200) * (s + (687 : ℝ) / 500) * (s + (13 : ℝ) /
      1000) * ((s - (5127 : ℝ) / 1000) ^ 2 + ((233 : ℝ) / 1000) ^ 2) * ((s + (3657 : ℝ) / 500) ^ 2 +
      ((3221 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-63073964737806426556190846169 : ℝ) / 1225000000000000000000000 +
      (783985052522086314144929 : ℝ) / 21533203125000000000 * Real.sqrt 2) +
      ((-687049866577027598602488673 : ℝ) / 11250000000000000000000 + (13284838737631668236221631
      : ℝ) / 307617187500000000000 * Real.sqrt 2) * s + ((-75227209903965216934262873 : ℝ) /
      2460937500000000000000 + (83119818930204497405383 : ℝ) / 3845214843750000000 * Real.sqrt 2) *
      s ^ 2 + ((-2168075856523799960177497 : ℝ) / 273437500000000000000 + (26949573109187085374053
      : ℝ) / 4806518554687500000 * Real.sqrt 2) * s ^ 3 + ((-3242707117904065007 : ℝ) /
      2929687500000000 + (1504789298940899339 : ℝ) / 1922607421875000 * Real.sqrt 2) * s ^ 4 +
      ((-1359305038499909 : ℝ) / 16406250000000 + (40056805315837 : ℝ) / 683593750000 * Real.sqrt 2)
      * s ^ 5
      + ((-5216684659 : ℝ) / 1640625000 + (1387063196 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_4 s - (1 : ℝ) / 500 * (s + (927 : ℝ) / 200) * (s + (687 : ℝ) / 500) *
      (s + (13 : ℝ) / 1000) * ((s - (5127 : ℝ) / 1000) ^ 2 + ((233 : ℝ) / 1000) ^ 2) * ((s + (3657
      : ℝ) / 500) ^ 2 + ((3221 : ℝ) / 1000) ^ 2) = ((-63073964737806426556190846169 : ℝ) /
      1225000000000000000000000 + (783985052522086314144929 : ℝ) / 21533203125000000000 *
      Real.sqrt 2) + ((-687049866577027598602488673 : ℝ) / 11250000000000000000000 +
      (13284838737631668236221631 : ℝ) / 307617187500000000000 * Real.sqrt 2) * s +
      ((-75227209903965216934262873 : ℝ) / 2460937500000000000000 + (83119818930204497405383 : ℝ) /
      3845214843750000000 * Real.sqrt 2) * s ^ 2 + ((-2168075856523799960177497 : ℝ) /
      273437500000000000000 + (26949573109187085374053 : ℝ) / 4806518554687500000 * Real.sqrt 2) *
      s ^ 3 + ((-3242707117904065007 : ℝ) / 2929687500000000 + (1504789298940899339 : ℝ) /
      1922607421875000 * Real.sqrt 2) * s ^ 4 + ((-1359305038499909 : ℝ) / 16406250000000 +
      (40056805315837 : ℝ) / 683593750000 * Real.sqrt 2) * s ^ 5
      + ((-5216684659 : ℝ) / 1640625000 + (1387063196 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_4
    ring
  linarith

private def uBeta_spPair0_5 (s : ℝ) : ℝ :=
  ((-434169717206149185243929647 : ℝ) / 8411407470703125000000 + (18420330714630616292293570243 : ℝ)
    / 504684448242187500000000 * Real.sqrt 2) + ((-490170223567031972701535767 : ℝ) /
    8010864257812500000000 + (1386977985401312730725234813 : ℝ) / 32043457031250000000000 *
    Real.sqrt 2) * s + ((-81740103562004462025412371 : ℝ) / 2670288085937500000000 +
    (260252780071289189657787113 : ℝ) / 12016296386718750000000 * Real.sqrt 2) * s ^ 2 +
    ((-5089715778310913178811 : ℝ) / 640869140625000000 + (43186177402882202041799 : ℝ) /
    7690429687500000000 * Real.sqrt 2) * s ^ 3 + ((-54166498439992943 : ℝ) / 48828125000000 +
    (28695853214194909 : ℝ) / 36621093750000 * Real.sqrt 2) * s ^ 4 + ((-8507950317779 : ℝ) /
    102539062500 + (8017646706529 : ℝ) / 136718750000 * Real.sqrt 2) * s ^ 5
    + ((-129620212 : ℝ) / 41015625 + (277524424 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_5 s := by
  have hc0 : 0 ≤ ((-1778365061361900956904246065437 : ℝ) / 34453125000000000000000000 +
      (18420330714630616292293570243 : ℝ) / 504684448242187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-502110998491832758585386241033 : ℝ) / 8203125000000000000000000 +
      (1386977985401312730725234813 : ℝ) / 32043457031250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1308559987456567154818707311 : ℝ) / 42724609375000000000000 +
      (260252780071289189657787113 : ℝ) / 12016296386718750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1302864033648414380728741 : ℝ) / 164062500000000000000 +
      (43186177402882202041799 : ℝ) / 7690429687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-865724444817271463 : ℝ) / 781250000000000 + (28695853214194909 : ℝ) /
      36621093750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-272074929455803 : ℝ) / 3281250000000 + (8017646706529 : ℝ) / 136718750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-2087528767 : ℝ) / 656250000 + (277524424 : ℝ) / 123046875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (4631 : ℝ) / 1000) * (s + (1371 : ℝ) / 1000) * (s + (1 : ℝ) /
      125) * ((s - (2567 : ℝ) / 500) ^ 2 + ((233 : ℝ) / 1000) ^ 2) * ((s + (914 : ℝ) / 125) ^ 2 +
      ((1609 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1778365061361900956904246065437 : ℝ) / 34453125000000000000000000 +
      (18420330714630616292293570243 : ℝ) / 504684448242187500000000 * Real.sqrt 2) +
      ((-502110998491832758585386241033 : ℝ) / 8203125000000000000000000 +
      (1386977985401312730725234813 : ℝ) / 32043457031250000000000 * Real.sqrt 2) * s +
      ((-1308559987456567154818707311 : ℝ) / 42724609375000000000000 + (260252780071289189657787113
      : ℝ) / 12016296386718750000000 * Real.sqrt 2) * s ^ 2 + ((-1302864033648414380728741 : ℝ) /
      164062500000000000000 + (43186177402882202041799 : ℝ) / 7690429687500000000 * Real.sqrt 2) *
      s ^ 3 + ((-865724444817271463 : ℝ) / 781250000000000 + (28695853214194909 : ℝ) /
      36621093750000 * Real.sqrt 2) * s ^ 4 + ((-272074929455803 : ℝ) / 3281250000000 +
      (8017646706529 : ℝ) / 136718750000 * Real.sqrt 2) * s ^ 5
      + ((-2087528767 : ℝ) / 656250000 + (277524424 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_5 s - (1 : ℝ) / 500 * (s + (4631 : ℝ) / 1000) * (s + (1371 : ℝ) / 1000)
      * (s + (1 : ℝ) / 125) * ((s - (2567 : ℝ) / 500) ^ 2 + ((233 : ℝ) / 1000) ^ 2) * ((s + (914
      : ℝ) / 125) ^ 2 + ((1609 : ℝ) / 500) ^ 2) = ((-1778365061361900956904246065437 : ℝ) /
      34453125000000000000000000 + (18420330714630616292293570243 : ℝ) / 504684448242187500000000 *
      Real.sqrt 2) + ((-502110998491832758585386241033 : ℝ) / 8203125000000000000000000 +
      (1386977985401312730725234813 : ℝ) / 32043457031250000000000 * Real.sqrt 2) * s +
      ((-1308559987456567154818707311 : ℝ) / 42724609375000000000000 + (260252780071289189657787113
      : ℝ) / 12016296386718750000000 * Real.sqrt 2) * s ^ 2 + ((-1302864033648414380728741 : ℝ) /
      164062500000000000000 + (43186177402882202041799 : ℝ) / 7690429687500000000 * Real.sqrt 2) *
      s ^ 3 + ((-865724444817271463 : ℝ) / 781250000000000 + (28695853214194909 : ℝ) /
      36621093750000 * Real.sqrt 2) * s ^ 4 + ((-272074929455803 : ℝ) / 3281250000000 +
      (8017646706529 : ℝ) / 136718750000 * Real.sqrt 2) * s ^ 5
      + ((-2087528767 : ℝ) / 656250000 + (277524424 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_5
    ring
  linarith

private def uBeta_spPair0_6 (s : ℝ) : ℝ :=
  ((-906771176724483713189312529583 : ℝ) / 17523765563964843750000000 +
    (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
    ((-614105243929535975888809243499 : ℝ) / 10013580322265625000000000 +
    (5212972633996030655844199086491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) * s +
    ((-1474174151519979550692607943 : ℝ) / 48065185546875000000000 + (130378550176038349566923839
    : ℝ) / 6008148193359375000000 * Real.sqrt 2) * s ^ 2 + ((-15292791345346371129299 : ℝ) /
    1922607421875000000 + (10813284081848414106193 : ℝ) / 1922607421875000000 * Real.sqrt 2) * s ^ 3
    + ((-379604502447979327 : ℝ) / 341796875000000 + (150827706991079357 : ℝ) / 192260742187500 *
    Real.sqrt 2) * s ^ 4 + ((-2838236926577 : ℝ) / 34179687500 + (8023935852481 : ℝ) / 136718750000
    * Real.sqrt 2) * s ^ 5
    + ((-648380522 : ℝ) / 205078125 + (1388181044 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_6 s := by
  have hc0 : 0 ≤ ((-29016725599723477669290486556031 : ℝ) / 560760498046875000000000000 +
      (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-4914559653846859638572757151117 : ℝ) / 80108642578125000000000000 +
      (5212972633996030655844199086491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-5899934588120825027386447397 : ℝ) / 192260742187500000000000 +
      (130378550176038349566923839 : ℝ) / 6008148193359375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-244665940527394785521909 : ℝ) / 30761718750000000000 + (10813284081848414106193
      : ℝ) / 1922607421875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-3033548249822137741 : ℝ) / 2734375000000000 + (150827706991079357 : ℝ) /
      192260742187500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-45381546402107 : ℝ) / 546875000000 + (8023935852481 : ℝ) / 136718750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20883876079 : ℝ) / 6562500000 + (1388181044 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (4627 : ℝ) / 1000) * (s + (171 : ℝ) / 125) * (s + (1 : ℝ) /
      250) * ((s - (257 : ℝ) / 50) ^ 2 + ((29 : ℝ) / 125) ^ 2) * ((s + (731 : ℝ) / 100) ^ 2 + ((402
      : ℝ) / 125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-29016725599723477669290486556031 : ℝ) / 560760498046875000000000000 +
      (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
      ((-4914559653846859638572757151117 : ℝ) / 80108642578125000000000000 +
      (5212972633996030655844199086491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) * s +
      ((-5899934588120825027386447397 : ℝ) / 192260742187500000000000 + (130378550176038349566923839
      : ℝ) / 6008148193359375000000 * Real.sqrt 2) * s ^ 2 + ((-244665940527394785521909 : ℝ) /
      30761718750000000000 + (10813284081848414106193 : ℝ) / 1922607421875000000 * Real.sqrt 2) *
      s ^ 3 + ((-3033548249822137741 : ℝ) / 2734375000000000 + (150827706991079357 : ℝ) /
      192260742187500 * Real.sqrt 2) * s ^ 4 + ((-45381546402107 : ℝ) / 546875000000 +
      (8023935852481 : ℝ) / 136718750000 * Real.sqrt 2) * s ^ 5
      + ((-20883876079 : ℝ) / 6562500000 + (1388181044 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_6 s - (1 : ℝ) / 500 * (s + (4627 : ℝ) / 1000) * (s + (171 : ℝ) / 125) *
      (s + (1 : ℝ) / 250) * ((s - (257 : ℝ) / 50) ^ 2 + ((29 : ℝ) / 125) ^ 2) * ((s + (731 : ℝ) /
      100) ^ 2 + ((402 : ℝ) / 125) ^ 2) = ((-29016725599723477669290486556031 : ℝ) /
      560760498046875000000000000 + (854913718624880455901918189573 : ℝ) /
      23365020751953125000000000 * Real.sqrt 2) + ((-4914559653846859638572757151117 : ℝ) /
      80108642578125000000000000 + (5212972633996030655844199086491 : ℝ) /
      120162963867187500000000000 * Real.sqrt 2) * s + ((-5899934588120825027386447397 : ℝ) /
      192260742187500000000000 + (130378550176038349566923839 : ℝ) / 6008148193359375000000 *
      Real.sqrt 2) * s ^ 2 + ((-244665940527394785521909 : ℝ) / 30761718750000000000 +
      (10813284081848414106193 : ℝ) / 1922607421875000000 * Real.sqrt 2) * s ^ 3 +
      ((-3033548249822137741 : ℝ) / 2734375000000000 + (150827706991079357 : ℝ) / 192260742187500 *
      Real.sqrt 2) * s ^ 4 + ((-45381546402107 : ℝ) / 546875000000 + (8023935852481 : ℝ) /
      136718750000 * Real.sqrt 2) * s ^ 5
      + ((-20883876079 : ℝ) / 6562500000 + (1388181044 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_6
    ring
  linarith

private def uBeta_spPair0_7 (s : ℝ) : ℝ :=
  ((-7729831950794280159599352301619 : ℝ) / 149011611938476562500000000 +
    (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) +
    ((-115406438079291769360358625569 : ℝ) / 1877546310424804687500000 +
    (653100720937323133585951871539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) * s +
    ((-13187785420038663743271049 : ℝ) / 429153442382812500000 + (37323199554684378227017589 : ℝ) /
    1716613769531250000000 * Real.sqrt 2) * s ^ 2 + ((-2188067159175517358933 : ℝ) /
    274658203125000000 + (6188599125601475043049 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 3 +
    ((-162875981057768089 : ℝ) / 146484375000000 + (86287064495556857 : ℝ) / 109863281250000 *
    Real.sqrt 2) * s ^ 4
    + ((-6086767674481 : ℝ) / 73242187500 + (5735877500731 : ℝ) / 97656250000 * Real.sqrt 2) * s ^ 5
    + ((-92665712 : ℝ) / 29296875 + (198391424 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
    + ((-15856 : ℝ) / 328125 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair0_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair0_7 s := by
  have hc0 : 0 ≤ ((-31661394275663469268703739474809549 : ℝ) / 610351562500000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1891475698233917352491576748803621 : ℝ) / 30761718750000000000000000000 +
      (653100720937323133585951871539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-432374603957226007048155225257 : ℝ) / 14062500000000000000000000 +
      (37323199554684378227017589 : ℝ) / 1716613769531250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-4480831269591179579707759 : ℝ) / 562500000000000000000 + (6188599125601475043049
      : ℝ) / 1098632812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-5206396169821059773 : ℝ) / 4687500000000000 + (86287064495556857 : ℝ) /
      109863281250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1557163740521761 : ℝ) / 18750000000000 + (5735877500731 : ℝ) / 97656250000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-2984636659 : ℝ) / 937500000 + (198391424 : ℝ) / 87890625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 500 * (s + (2889 : ℝ) / 625) * (s + (853 : ℝ) / 625) * (s + (1 : ℝ) /
      5000) * ((s - (51463 : ℝ) / 10000) ^ 2 + ((579 : ℝ) / 2500) ^ 2) * ((s + (73083 : ℝ) / 10000)
      ^ 2 + ((6427 : ℝ) / 2000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-31661394275663469268703739474809549 : ℝ) / 610351562500000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) +
      ((-1891475698233917352491576748803621 : ℝ) / 30761718750000000000000000000 +
      (653100720937323133585951871539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) * s +
      ((-432374603957226007048155225257 : ℝ) / 14062500000000000000000000 +
      (37323199554684378227017589 : ℝ) / 1716613769531250000000 * Real.sqrt 2) * s ^ 2 +
      ((-4480831269591179579707759 : ℝ) / 562500000000000000000 + (6188599125601475043049 : ℝ) /
      1098632812500000000 * Real.sqrt 2) * s ^ 3 + ((-5206396169821059773 : ℝ) / 4687500000000000 +
      (86287064495556857 : ℝ) / 109863281250000 * Real.sqrt 2) * s ^ 4 + ((-1557163740521761 : ℝ) /
      18750000000000 + (5735877500731 : ℝ) / 97656250000 * Real.sqrt 2) * s ^ 5
      + ((-2984636659 : ℝ) / 937500000 + (198391424 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair0_7 s - (1 : ℝ) / 500 * (s + (2889 : ℝ) / 625) * (s + (853 : ℝ) / 625) *
      (s + (1 : ℝ) / 5000) * ((s - (51463 : ℝ) / 10000) ^ 2 + ((579 : ℝ) / 2500) ^ 2) * ((s + (73083
      : ℝ) / 10000) ^ 2 + ((6427 : ℝ) / 2000) ^ 2) = ((-31661394275663469268703739474809549 : ℝ) /
      610351562500000000000000000000 + (8198725757525686727343811240369 : ℝ) /
      223517417907714843750000000 * Real.sqrt 2) + ((-1891475698233917352491576748803621 : ℝ) /
      30761718750000000000000000000 + (653100720937323133585951871539 : ℝ) /
      15020370483398437500000000 * Real.sqrt 2) * s + ((-432374603957226007048155225257 : ℝ) /
      14062500000000000000000000 + (37323199554684378227017589 : ℝ) / 1716613769531250000000 *
      Real.sqrt 2) * s ^ 2 + ((-4480831269591179579707759 : ℝ) / 562500000000000000000 +
      (6188599125601475043049 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 3 +
      ((-5206396169821059773 : ℝ) / 4687500000000000 + (86287064495556857 : ℝ) / 109863281250000 *
      Real.sqrt 2) * s ^ 4 + ((-1557163740521761 : ℝ) / 18750000000000 + (5735877500731 : ℝ) /
      97656250000 * Real.sqrt 2) * s ^ 5
      + ((-2984636659 : ℝ) / 937500000 + (198391424 : ℝ) / 87890625 * Real.sqrt 2) * s ^ 6
      + ((-66049 : ℝ) / 1312500 + (3964 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair0_7
    ring
  linarith

private theorem u_spPair0_bern (v s : ℝ) :
    uSpPairB 0 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spPair0_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spPair0_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spPair0_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spPair0_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spPair0_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spPair0_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spPair0_6 s
      + v ^ 7 * uBeta_spPair0_7 s
      := by
  unfold uSpPairB bernB0 bernB1 bernB2 bernB3 uPair_c0 uPair_c1 uPair_c2 uPair_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spPair0_0 uBeta_spPair0_1
    uBeta_spPair0_2 uBeta_spPair0_3 uBeta_spPair0_4 uBeta_spPair0_5 uBeta_spPair0_6 uBeta_spPair0_7
  ring

private theorem u_spPair0_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpPairB 0 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spPair0_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spPair0_0_nonneg hs) (uBeta_spPair0_1_nonneg hs) (uBeta_spPair0_2_nonneg hs)
    (uBeta_spPair0_3_nonneg hs) (uBeta_spPair0_4_nonneg hs) (uBeta_spPair0_5_nonneg hs)
    (uBeta_spPair0_6_nonneg hs) (uBeta_spPair0_7_nonneg hs)

/-! ### Test polynomial `spPair1` -/

private def uBeta_spPair1_0 (s : ℝ) : ℝ :=
  ((-12235135629 : ℝ) / 80000 + (34606648243 : ℝ) / 320000 * Real.sqrt 2)
    + ((-86921128215871 : ℝ) / 504000000 + (5465010017689 : ℝ) / 44800000 * Real.sqrt 2) * s
    + ((-1935181309357 : ℝ) / 24000000 + (684531931093 : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2
    + ((-171681764821 : ℝ) / 9000000 + (485676112853 : ℝ) / 36000000 * Real.sqrt 2) * s ^ 3
    + ((-350909531 : ℝ) / 150000 + (371994211 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
    + ((-54855731 : ℝ) / 375000 + (31009363 : ℝ) / 300000 * Real.sqrt 2) * s ^ 5
    + ((-142511 : ℝ) / 31250 + (152032 : ℝ) / 46875 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_0 s := by
  have hc0 : 0 ≤ ((-30588128775128462245578028953 : ℝ) / 200000000000000000000000 + (34606648243
      : ℝ) / 320000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-10867680301230334429544849357 : ℝ) / 63000000000000000000000 + (5465010017689
      : ℝ) / 44800000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-241991677473285877822961 : ℝ) / 3000000000000000000 + (684531931093 : ℝ) /
      12000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-171698196996012462469 : ℝ) / 9000000000000000 + (485676112853 : ℝ) / 36000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-7014180731239897 : ℝ) / 3000000000000 + (371994211 : ℝ) / 225000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-87700534043 : ℝ) / 600000000 + (31009363 : ℝ) / 300000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4583029 : ℝ) / 1000000 + (152032 : ℝ) / 46875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (4963 : ℝ) / 1000) * (s + (1513 : ℝ) / 1000) * (s + (37 : ℝ) /
      1000) * ((s - (5599 : ℝ) / 1000) ^ 2 + ((1031 : ℝ) / 500) ^ 2) * ((s + (3061 : ℝ) / 500) ^ 2 +
      ((3367 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-30588128775128462245578028953 : ℝ) / 200000000000000000000000 + (34606648243
      : ℝ) / 320000 * Real.sqrt 2) + ((-10867680301230334429544849357 : ℝ) / 63000000000000000000000
      + (5465010017689 : ℝ) / 44800000 * Real.sqrt 2) * s + ((-241991677473285877822961 : ℝ) /
      3000000000000000000 + (684531931093 : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2 +
      ((-171698196996012462469 : ℝ) / 9000000000000000 + (485676112853 : ℝ) / 36000000 *
      Real.sqrt 2) * s ^ 3
      + ((-7014180731239897 : ℝ) / 3000000000000 + (371994211 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-87700534043 : ℝ) / 600000000 + (31009363 : ℝ) / 300000 * Real.sqrt 2) * s ^ 5
      + ((-4583029 : ℝ) / 1000000 + (152032 : ℝ) / 46875 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_0 s - (3 : ℝ) / 1000 * (s + (4963 : ℝ) / 1000) * (s + (1513 : ℝ) /
      1000) * (s + (37 : ℝ) / 1000) * ((s - (5599 : ℝ) / 1000) ^ 2 + ((1031 : ℝ) / 500) ^ 2) * ((s +
      (3061 : ℝ) / 500) ^ 2 + ((3367 : ℝ) / 1000) ^ 2) = ((-30588128775128462245578028953 : ℝ) /
      200000000000000000000000 + (34606648243 : ℝ) / 320000 * Real.sqrt 2) +
      ((-10867680301230334429544849357 : ℝ) / 63000000000000000000000 + (5465010017689 : ℝ) /
      44800000 * Real.sqrt 2) * s + ((-241991677473285877822961 : ℝ) / 3000000000000000000 +
      (684531931093 : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2 + ((-171698196996012462469 : ℝ) /
      9000000000000000 + (485676112853 : ℝ) / 36000000 * Real.sqrt 2) * s ^ 3
      + ((-7014180731239897 : ℝ) / 3000000000000 + (371994211 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-87700534043 : ℝ) / 600000000 + (31009363 : ℝ) / 300000 * Real.sqrt 2) * s ^ 5
      + ((-4583029 : ℝ) / 1000000 + (152032 : ℝ) / 46875 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_0
    ring
  linarith

private def uBeta_spPair1_1 (s : ℝ) : ℝ :=
  ((-187816200296387 : ℝ) / 1225000000 + (13280761324836469 : ℝ) / 122500000000 * Real.sqrt 2) +
    ((-27224576782168369 : ℝ) / 157500000000 + (25675382616395209 : ℝ) / 210000000000 * Real.sqrt 2)
    * s + ((-4241458162714853 : ℝ) / 52500000000 + (1500330183280841 : ℝ) / 26250000000 *
    Real.sqrt 2) * s ^ 2
    + ((-21493992957217 : ℝ) / 1125000000 + (60805121947579 : ℝ) / 4500000000 * Real.sqrt 2) * s ^ 3
    + ((-878327739943 : ℝ) / 375000000 + (6517717182967 : ℝ) / 3937500000 * Real.sqrt 2) * s ^ 4
    + ((-240202439957 : ℝ) / 1640625000 + (678912728237 : ℝ) / 6562500000 * Real.sqrt 2) * s ^ 5
    + ((-623807669 : ℝ) / 136718750 + (665462044 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_1 s := by
  have hc0 : 0 ≤ ((-23477210648689765307482306957 : ℝ) / 153125000000000000000000 +
      (13280761324836469 : ℝ) / 122500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-680772205078620678439178293 : ℝ) / 3937500000000000000000 + (25675382616395209
      : ℝ) / 210000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-42431051052488132329241 : ℝ) / 525000000000000000 + (1500330183280841 : ℝ) /
      26250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-85984336988917580431 : ℝ) / 4500000000000000 + (60805121947579 : ℝ) / 4500000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-7022610412932881 : ℝ) / 3000000000000 + (6517717182967 : ℝ) / 3937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-15360811184513 : ℝ) / 105000000000 + (678912728237 : ℝ) / 6562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20060558533 : ℝ) / 4375000000 + (665462044 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (1239 : ℝ) / 250) * (s + (151 : ℝ) / 100) * (s + (31 : ℝ) /
      1000) * ((s - (561 : ℝ) / 100) ^ 2 + ((2057 : ℝ) / 1000) ^ 2) * ((s + (3061 : ℝ) / 500) ^ 2 +
      ((1681 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-23477210648689765307482306957 : ℝ) / 153125000000000000000000 +
      (13280761324836469 : ℝ) / 122500000000 * Real.sqrt 2) + ((-680772205078620678439178293 : ℝ) /
      3937500000000000000000 + (25675382616395209 : ℝ) / 210000000000 * Real.sqrt 2) * s +
      ((-42431051052488132329241 : ℝ) / 525000000000000000 + (1500330183280841 : ℝ) / 26250000000 *
      Real.sqrt 2) * s ^ 2 + ((-85984336988917580431 : ℝ) / 4500000000000000 + (60805121947579 : ℝ)
      / 4500000000 * Real.sqrt 2) * s ^ 3 + ((-7022610412932881 : ℝ) / 3000000000000 +
      (6517717182967 : ℝ) / 3937500000 * Real.sqrt 2) * s ^ 4 + ((-15360811184513 : ℝ) /
      105000000000 + (678912728237 : ℝ) / 6562500000 * Real.sqrt 2) * s ^ 5
      + ((-20060558533 : ℝ) / 4375000000 + (665462044 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_1 s - (3 : ℝ) / 1000 * (s + (1239 : ℝ) / 250) * (s + (151 : ℝ) / 100) *
      (s + (31 : ℝ) / 1000) * ((s - (561 : ℝ) / 100) ^ 2 + ((2057 : ℝ) / 1000) ^ 2) * ((s + (3061
      : ℝ) / 500) ^ 2 + ((1681 : ℝ) / 500) ^ 2) = ((-23477210648689765307482306957 : ℝ) /
      153125000000000000000000 + (13280761324836469 : ℝ) / 122500000000 * Real.sqrt 2) +
      ((-680772205078620678439178293 : ℝ) / 3937500000000000000000 + (25675382616395209 : ℝ) /
      210000000000 * Real.sqrt 2) * s + ((-42431051052488132329241 : ℝ) / 525000000000000000 +
      (1500330183280841 : ℝ) / 26250000000 * Real.sqrt 2) * s ^ 2 + ((-85984336988917580431 : ℝ) /
      4500000000000000 + (60805121947579 : ℝ) / 4500000000 * Real.sqrt 2) * s ^ 3 +
      ((-7022610412932881 : ℝ) / 3000000000000 + (6517717182967 : ℝ) / 3937500000 * Real.sqrt 2) *
      s ^ 4 + ((-15360811184513 : ℝ) / 105000000000 + (678912728237 : ℝ) / 6562500000 * Real.sqrt 2)
      * s ^ 5
      + ((-20060558533 : ℝ) / 4375000000 + (665462044 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_1
    ring
  linarith

private def uBeta_spPair1_2 (s : ℝ) : ℝ :=
  ((-17651545543979410907 : ℝ) / 114843750000000 + (149779740943124548463 : ℝ) / 1378125000000000 *
    Real.sqrt 2) + ((-3789784391745043491 : ℝ) / 21875000000000 + (32167086216021380179 : ℝ) /
    262500000000000 * Real.sqrt 2) * s + ((-1062430852695812603 : ℝ) / 13125000000000 +
    (125271040873202389 : ℝ) / 2187500000000 * Real.sqrt 2) * s ^ 2 + ((-31394732268765907 : ℝ) /
    1640625000000 + (266441327278132393 : ℝ) / 19687500000000 * Real.sqrt 2) * s ^ 3 +
    ((-641216605205611 : ℝ) / 273437500000 + (58263787008631 : ℝ) / 35156250000 * Real.sqrt 2) *
    s ^ 4 + ((-21465283697411 : ℝ) / 146484375000 + (424685001696881 : ℝ) / 4101562500000 *
    Real.sqrt 2) * s ^ 5
    + ((-624129713 : ℝ) / 136718750 + (665784088 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_2 s := by
  have hc0 : 0 ≤ ((-28242659596927564946488757477 : ℝ) / 183750000000000000000000 +
      (149779740943124548463 : ℝ) / 1378125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-75813144266896250417759463 : ℝ) / 437500000000000000000 + (32167086216021380179
      : ℝ) / 262500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-425137341252064347205709 : ℝ) / 5250000000000000000 + (125271040873202389 : ℝ) /
      2187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-25118270996101027127 : ℝ) / 1312500000000000 + (266441327278132393 : ℝ) /
      19687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-82028896198829183 : ℝ) / 35000000000000 + (58263787008631 : ℝ) / 35156250000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1372681724237429 : ℝ) / 9375000000000 + (424685001696881 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20070365191 : ℝ) / 4375000000 + (665784088 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (99 : ℝ) / 20) * (s + (1507 : ℝ) / 1000) * (s + (13 : ℝ) /
      500) * ((s - (2811 : ℝ) / 500) ^ 2 + ((2053 : ℝ) / 1000) ^ 2) * ((s + (3061 : ℝ) / 500) ^ 2 +
      ((1679 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-28242659596927564946488757477 : ℝ) / 183750000000000000000000 +
      (149779740943124548463 : ℝ) / 1378125000000000 * Real.sqrt 2) + ((-75813144266896250417759463
      : ℝ) / 437500000000000000000 + (32167086216021380179 : ℝ) / 262500000000000 * Real.sqrt 2) * s
      + ((-425137341252064347205709 : ℝ) / 5250000000000000000 + (125271040873202389 : ℝ) /
      2187500000000 * Real.sqrt 2) * s ^ 2 + ((-25118270996101027127 : ℝ) / 1312500000000000 +
      (266441327278132393 : ℝ) / 19687500000000 * Real.sqrt 2) * s ^ 3 + ((-82028896198829183 : ℝ) /
      35000000000000 + (58263787008631 : ℝ) / 35156250000 * Real.sqrt 2) * s ^ 4 +
      ((-1372681724237429 : ℝ) / 9375000000000 + (424685001696881 : ℝ) / 4101562500000 *
      Real.sqrt 2) * s ^ 5
      + ((-20070365191 : ℝ) / 4375000000 + (665784088 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_2 s - (3 : ℝ) / 1000 * (s + (99 : ℝ) / 20) * (s + (1507 : ℝ) / 1000) *
      (s + (13 : ℝ) / 500) * ((s - (2811 : ℝ) / 500) ^ 2 + ((2053 : ℝ) / 1000) ^ 2) * ((s + (3061
      : ℝ) / 500) ^ 2 + ((1679 : ℝ) / 500) ^ 2) = ((-28242659596927564946488757477 : ℝ) /
      183750000000000000000000 + (149779740943124548463 : ℝ) / 1378125000000000 * Real.sqrt 2) +
      ((-75813144266896250417759463 : ℝ) / 437500000000000000000 + (32167086216021380179 : ℝ) /
      262500000000000 * Real.sqrt 2) * s + ((-425137341252064347205709 : ℝ) / 5250000000000000000 +
      (125271040873202389 : ℝ) / 2187500000000 * Real.sqrt 2) * s ^ 2 + ((-25118270996101027127 : ℝ)
      / 1312500000000000 + (266441327278132393 : ℝ) / 19687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-82028896198829183 : ℝ) / 35000000000000 + (58263787008631 : ℝ) / 35156250000 * Real.sqrt 2)
      * s ^ 4 + ((-1372681724237429 : ℝ) / 9375000000000 + (424685001696881 : ℝ) / 4101562500000 *
      Real.sqrt 2) * s ^ 5
      + ((-20070365191 : ℝ) / 4375000000 + (665784088 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_2
    ring
  linarith

private def uBeta_spPair1_3 (s : ℝ) : ℝ :=
  ((-4608187856598952814767 : ℝ) / 29907226562500000 + (39102064670171093944561 : ℝ) /
    358886718750000000 * Real.sqrt 2) + ((-763071022598124750841 : ℝ) / 4394531250000000 +
    (201500733384088976387 : ℝ) / 1640625000000000 * Real.sqrt 2) * s + ((-831641580196418149759
    : ℝ) / 10253906250000000 + (98058628395004434599 : ℝ) / 1708984375000000 * Real.sqrt 2) * s ^ 2
    + ((-294788744718805685041 : ℝ) / 15380859375000000 + (833940254270293315979 : ℝ) /
    61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-12037250956871843251 : ℝ) / 5126953125000000 +
    (12760507001560162001 : ℝ) / 7690429687500000 * Real.sqrt 2) * s ^ 4 + ((-150387522179381 : ℝ) /
    1025390625000 + (425049774411893 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
    + ((-624451757 : ℝ) / 136718750 + (666106132 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_3 s := by
  have hc0 : 0 ≤ ((-23594047354348711307262344351 : ℝ) / 153125000000000000000000 +
      (39102064670171093944561 : ℝ) / 358886718750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-781563363326448996981812461 : ℝ) / 4500000000000000000000 +
      (201500733384088976387 : ℝ) / 1640625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-851931341781193109188429 : ℝ) / 10500000000000000000 + (98058628395004434599
      : ℝ) / 1708984375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-150947010778713543665867 : ℝ) / 7875000000000000000 + (833940254270293315979
      : ℝ) / 61523437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-384972506228554312157 : ℝ) / 164062500000000000 + (12760507001560162001 : ℝ) /
      7690429687500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-4808523168218317 : ℝ) / 32812500000000 + (425049774411893 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-5020039681 : ℝ) / 1093750000 + (666106132 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (4943 : ℝ) / 1000) * (s + (188 : ℝ) / 125) * (s + (21 : ℝ) /
      1000) * ((s - (5633 : ℝ) / 1000) ^ 2 + ((2049 : ℝ) / 1000) ^ 2) * ((s + (6121 : ℝ) / 1000) ^ 2
      + ((1677 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-23594047354348711307262344351 : ℝ) / 153125000000000000000000 +
      (39102064670171093944561 : ℝ) / 358886718750000000 * Real.sqrt 2) +
      ((-781563363326448996981812461 : ℝ) / 4500000000000000000000 + (201500733384088976387 : ℝ) /
      1640625000000000 * Real.sqrt 2) * s + ((-851931341781193109188429 : ℝ) / 10500000000000000000
      + (98058628395004434599 : ℝ) / 1708984375000000 * Real.sqrt 2) * s ^ 2 +
      ((-150947010778713543665867 : ℝ) / 7875000000000000000 + (833940254270293315979 : ℝ) /
      61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-384972506228554312157 : ℝ) / 164062500000000000
      + (12760507001560162001 : ℝ) / 7690429687500000 * Real.sqrt 2) * s ^ 4 + ((-4808523168218317
      : ℝ) / 32812500000000 + (425049774411893 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-5020039681 : ℝ) / 1093750000 + (666106132 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_3 s - (3 : ℝ) / 1000 * (s + (4943 : ℝ) / 1000) * (s + (188 : ℝ) / 125)
      * (s + (21 : ℝ) / 1000) * ((s - (5633 : ℝ) / 1000) ^ 2 + ((2049 : ℝ) / 1000) ^ 2) * ((s +
      (6121 : ℝ) / 1000) ^ 2 + ((1677 : ℝ) / 500) ^ 2) = ((-23594047354348711307262344351 : ℝ) /
      153125000000000000000000 + (39102064670171093944561 : ℝ) / 358886718750000000 * Real.sqrt 2) +
      ((-781563363326448996981812461 : ℝ) / 4500000000000000000000 + (201500733384088976387 : ℝ) /
      1640625000000000 * Real.sqrt 2) * s + ((-851931341781193109188429 : ℝ) / 10500000000000000000
      + (98058628395004434599 : ℝ) / 1708984375000000 * Real.sqrt 2) * s ^ 2 +
      ((-150947010778713543665867 : ℝ) / 7875000000000000000 + (833940254270293315979 : ℝ) /
      61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-384972506228554312157 : ℝ) / 164062500000000000
      + (12760507001560162001 : ℝ) / 7690429687500000 * Real.sqrt 2) * s ^ 4 + ((-4808523168218317
      : ℝ) / 32812500000000 + (425049774411893 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-5020039681 : ℝ) / 1093750000 + (666106132 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_3
    ring
  linarith

private def uBeta_spPair1_4 (s : ℝ) : ℝ :=
  ((-2309825079215733575490021 : ℝ) / 14953613281250000000 + (783985052522086314144929 : ℝ) /
    7177734375000000000 * Real.sqrt 2) + ((-13384096991445802722613607 : ℝ) / 76904296875000000000 +
    (12622391437675593184267231 : ℝ) / 102539062500000000000 * Real.sqrt 2) * s +
    ((-2083155583215588596594947 : ℝ) / 25634765625000000000 + (49124815091093064627581 : ℝ) /
    854492187500000000 * Real.sqrt 2) * s ^ 2 + ((-184532859409032004775423 : ℝ) /
    9613037109375000000 + (522033343094351842247519 : ℝ) / 38452148437500000000 * Real.sqrt 2) *
    s ^ 3 + ((-376615809676168297 : ℝ) / 160217285156250 + (399244598923533922 : ℝ) /
    240325927734375 * Real.sqrt 2) * s ^ 4 + ((-150518133865637 : ℝ) / 1025390625000 +
    (425414773293161 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
    + ((-624773801 : ℝ) / 136718750 + (666428176 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_4 s := by
  have hc0 : 0 ≤ ((-1892216352667340046615191151 : ℝ) / 12250000000000000000000 +
      (783985052522086314144929 : ℝ) / 7177734375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-27416855523443710335214368961 : ℝ) / 157500000000000000000000 +
      (12622391437675593184267231 : ℝ) / 102539062500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-533494684485252476319839557 : ℝ) / 6562500000000000000000 +
      (49124815091093064627581 : ℝ) / 854492187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-94490478748051399213844701 : ℝ) / 4921875000000000000000 +
      (522033343094351842247519 : ℝ) / 38452148437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-192717473646665621189 : ℝ) / 82031250000000000 + (399244598923533922 : ℝ) /
      240325927734375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1203165191171971 : ℝ) / 8203125000000 + (425414773293161 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-10044982691 : ℝ) / 2187500000 + (666428176 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (4937 : ℝ) / 1000) * (s + (1501 : ℝ) / 1000) * (s + (2 : ℝ) /
      125) * ((s - (1129 : ℝ) / 200) ^ 2 + ((409 : ℝ) / 200) ^ 2) * ((s + (6121 : ℝ) / 1000) ^ 2 +
      ((67 : ℝ) / 20) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1892216352667340046615191151 : ℝ) / 12250000000000000000000 +
      (783985052522086314144929 : ℝ) / 7177734375000000000 * Real.sqrt 2) +
      ((-27416855523443710335214368961 : ℝ) / 157500000000000000000000 + (12622391437675593184267231
      : ℝ) / 102539062500000000000 * Real.sqrt 2) * s + ((-533494684485252476319839557 : ℝ) /
      6562500000000000000000 + (49124815091093064627581 : ℝ) / 854492187500000000 * Real.sqrt 2) *
      s ^ 2 + ((-94490478748051399213844701 : ℝ) / 4921875000000000000000 +
      (522033343094351842247519 : ℝ) / 38452148437500000000 * Real.sqrt 2) * s ^ 3 +
      ((-192717473646665621189 : ℝ) / 82031250000000000 + (399244598923533922 : ℝ) / 240325927734375
      * Real.sqrt 2) * s ^ 4 + ((-1203165191171971 : ℝ) / 8203125000000 + (425414773293161 : ℝ) /
      4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-10044982691 : ℝ) / 2187500000 + (666428176 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_4 s - (3 : ℝ) / 1000 * (s + (4937 : ℝ) / 1000) * (s + (1501 : ℝ) /
      1000) * (s + (2 : ℝ) / 125) * ((s - (1129 : ℝ) / 200) ^ 2 + ((409 : ℝ) / 200) ^ 2) * ((s +
      (6121 : ℝ) / 1000) ^ 2 + ((67 : ℝ) / 20) ^ 2) = ((-1892216352667340046615191151 : ℝ) /
      12250000000000000000000 + (783985052522086314144929 : ℝ) / 7177734375000000000 * Real.sqrt 2)
      + ((-27416855523443710335214368961 : ℝ) / 157500000000000000000000 +
      (12622391437675593184267231 : ℝ) / 102539062500000000000 * Real.sqrt 2) * s +
      ((-533494684485252476319839557 : ℝ) / 6562500000000000000000 + (49124815091093064627581 : ℝ) /
      854492187500000000 * Real.sqrt 2) * s ^ 2 + ((-94490478748051399213844701 : ℝ) /
      4921875000000000000000 + (522033343094351842247519 : ℝ) / 38452148437500000000 * Real.sqrt 2)
      * s ^ 3 + ((-192717473646665621189 : ℝ) / 82031250000000000 + (399244598923533922 : ℝ) /
      240325927734375 * Real.sqrt 2) * s ^ 4 + ((-1203165191171971 : ℝ) / 8203125000000 +
      (425414773293161 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-10044982691 : ℝ) / 2187500000 + (666428176 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_4
    ring
  linarith

private def uBeta_spPair1_5 (s : ℝ) : ℝ :=
  ((-434169717206149185243929647 : ℝ) / 2803802490234375000000 + (18420330714630616292293570243 : ℝ)
    / 168228149414062500000000 * Real.sqrt 2) + ((-66540293752279317882580321 : ℝ) /
    381469726562500000000 + (1317818231927442765348972093 : ℝ) / 10681152343750000000000 *
    Real.sqrt 2) * s + ((-652254741599700744008877227 : ℝ) / 8010864257812500000000 +
    (230721109644358442771161159 : ℝ) / 4005432128906250000000 * Real.sqrt 2) * s ^ 2 +
    ((-4107182041982788632547 : ℝ) / 213623046875000000 + (104571054316843666023769 : ℝ) /
    7690429687500000000 * Real.sqrt 2) * s ^ 3 + ((-804411747880406959 : ℝ) / 341796875000000 +
    (2558232782484214627 : ℝ) / 1538085937500000 * Real.sqrt 2) * s ^ 4 + ((-30129764188129 : ℝ) /
    205078125000 + (85155999668137 : ℝ) / 820312500000 * Real.sqrt 2) * s ^ 5
    + ((-125019169 : ℝ) / 27343750 + (133350044 : ℝ) / 41015625 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_5 s := by
  have hc0 : 0 ≤ ((-222295510690689943505368463339 : ℝ) / 1435546875000000000000000 +
      (18420330714630616292293570243 : ℝ) / 168228149414062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-8519077695371760779877021713 : ℝ) / 48828125000000000000000 +
      (1317818231927442765348972093 : ℝ) / 10681152343750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-167041929836061317003862023237 : ℝ) / 2050781250000000000000000 +
      (230721109644358442771161159 : ℝ) / 4005432128906250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-131443451417135773288379 : ℝ) / 6835937500000000000 + (104571054316843666023769
      : ℝ) / 7690429687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-51453053938893729751 : ℝ) / 21875000000000000 + (2558232782484214627 : ℝ) /
      1538085937500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1926721123753381 : ℝ) / 13125000000000 + (85155999668137 : ℝ) / 820312500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4019957033 : ℝ) / 875000000 + (133350044 : ℝ) / 41015625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (493 : ℝ) / 100) * (s + (749 : ℝ) / 500) * (s + (11 : ℝ) /
      1000) * ((s - (707 : ℝ) / 125) ^ 2 + ((51 : ℝ) / 25) ^ 2) * ((s + (6121 : ℝ) / 1000) ^ 2 +
      ((1673 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-222295510690689943505368463339 : ℝ) / 1435546875000000000000000 +
      (18420330714630616292293570243 : ℝ) / 168228149414062500000000 * Real.sqrt 2) +
      ((-8519077695371760779877021713 : ℝ) / 48828125000000000000000 + (1317818231927442765348972093
      : ℝ) / 10681152343750000000000 * Real.sqrt 2) * s + ((-167041929836061317003862023237 : ℝ) /
      2050781250000000000000000 + (230721109644358442771161159 : ℝ) / 4005432128906250000000 *
      Real.sqrt 2) * s ^ 2 + ((-131443451417135773288379 : ℝ) / 6835937500000000000 +
      (104571054316843666023769 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-51453053938893729751 : ℝ) / 21875000000000000 + (2558232782484214627 : ℝ) /
      1538085937500000 * Real.sqrt 2) * s ^ 4 + ((-1926721123753381 : ℝ) / 13125000000000 +
      (85155999668137 : ℝ) / 820312500000 * Real.sqrt 2) * s ^ 5
      + ((-4019957033 : ℝ) / 875000000 + (133350044 : ℝ) / 41015625 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_5 s - (3 : ℝ) / 1000 * (s + (493 : ℝ) / 100) * (s + (749 : ℝ) / 500) *
      (s + (11 : ℝ) / 1000) * ((s - (707 : ℝ) / 125) ^ 2 + ((51 : ℝ) / 25) ^ 2) * ((s + (6121 : ℝ) /
      1000) ^ 2 + ((1673 : ℝ) / 500) ^ 2) = ((-222295510690689943505368463339 : ℝ) /
      1435546875000000000000000 + (18420330714630616292293570243 : ℝ) / 168228149414062500000000 *
      Real.sqrt 2) + ((-8519077695371760779877021713 : ℝ) / 48828125000000000000000 +
      (1317818231927442765348972093 : ℝ) / 10681152343750000000000 * Real.sqrt 2) * s +
      ((-167041929836061317003862023237 : ℝ) / 2050781250000000000000000 +
      (230721109644358442771161159 : ℝ) / 4005432128906250000000 * Real.sqrt 2) * s ^ 2 +
      ((-131443451417135773288379 : ℝ) / 6835937500000000000 + (104571054316843666023769 : ℝ) /
      7690429687500000000 * Real.sqrt 2) * s ^ 3 + ((-51453053938893729751 : ℝ) / 21875000000000000
      + (2558232782484214627 : ℝ) / 1538085937500000 * Real.sqrt 2) * s ^ 4 + ((-1926721123753381
      : ℝ) / 13125000000000 + (85155999668137 : ℝ) / 820312500000 * Real.sqrt 2) * s ^ 5
      + ((-4019957033 : ℝ) / 875000000 + (133350044 : ℝ) / 41015625 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_5
    ring
  linarith

private def uBeta_spPair1_6 (s : ℝ) : ℝ :=
  ((-906771176724483713189312529583 : ℝ) / 5841255187988281250000000 +
    (2564741155874641367705754568719 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
    ((-5251961626284230068623883091491 : ℝ) / 30040740966796875000000000 +
    (707577386903639375759175055213 : ℝ) / 5722045898437500000000000 * Real.sqrt 2) * s +
    ((-186721672857624770836717657 : ℝ) / 2288818359375000000000 + (462341057496326157133168283 : ℝ)
    / 8010864257812500000000 * Real.sqrt 2) * s ^ 2 + ((-5288970386087463624467 : ℝ) /
    274658203125000000 + (104735689221661040597557 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3
    + ((-1208066189488227127 : ℝ) / 512695312500000 + (182950246492405661 : ℝ) / 109863281250000 *
    Real.sqrt 2) * s ^ 4 + ((-30155916680881 : ℝ) / 205078125000 + (85229089910893 : ℝ) /
    820312500000 * Real.sqrt 2) * s ^ 5
    + ((-625417889 : ℝ) / 136718750 + (667072264 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_6 s := by
  have hc0 : 0 ≤ ((-928534850102111211330047348652367 : ℝ) / 5981445312500000000000000000 +
      (2564741155874641367705754568719 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-336200749483634935054579152621049 : ℝ) / 1922607421875000000000000000 +
      (707577386903639375759175055213 : ℝ) / 5722045898437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-23909635349486381621191656971 : ℝ) / 292968750000000000000000 +
      (462341057496326157133168283 : ℝ) / 8010864257812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-2708238265606438166430229 : ℝ) / 140625000000000000000 +
      (104735689221661040597557 : ℝ) / 7690429687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-77272272836411983003 : ℝ) / 32812500000000000 + (182950246492405661 : ℝ) /
      109863281250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-241047236745173 : ℝ) / 1640625000000 + (85229089910893 : ℝ) / 820312500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-10054789349 : ℝ) / 2187500000 + (667072264 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (1231 : ℝ) / 250) * (s + (299 : ℝ) / 200) * (s + (1 : ℝ) /
      200) * ((s - (1417 : ℝ) / 250) ^ 2 + ((509 : ℝ) / 250) ^ 2) * ((s + (6121 : ℝ) / 1000) ^ 2 +
      ((1671 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-928534850102111211330047348652367 : ℝ) / 5981445312500000000000000000 +
      (2564741155874641367705754568719 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
      ((-336200749483634935054579152621049 : ℝ) / 1922607421875000000000000000 +
      (707577386903639375759175055213 : ℝ) / 5722045898437500000000000 * Real.sqrt 2) * s +
      ((-23909635349486381621191656971 : ℝ) / 292968750000000000000000 +
      (462341057496326157133168283 : ℝ) / 8010864257812500000000 * Real.sqrt 2) * s ^ 2 +
      ((-2708238265606438166430229 : ℝ) / 140625000000000000000 + (104735689221661040597557 : ℝ) /
      7690429687500000000 * Real.sqrt 2) * s ^ 3 + ((-77272272836411983003 : ℝ) / 32812500000000000
      + (182950246492405661 : ℝ) / 109863281250000 * Real.sqrt 2) * s ^ 4 + ((-241047236745173 : ℝ)
      / 1640625000000 + (85229089910893 : ℝ) / 820312500000 * Real.sqrt 2) * s ^ 5
      + ((-10054789349 : ℝ) / 2187500000 + (667072264 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_6 s - (3 : ℝ) / 1000 * (s + (1231 : ℝ) / 250) * (s + (299 : ℝ) / 200) *
      (s + (1 : ℝ) / 200) * ((s - (1417 : ℝ) / 250) ^ 2 + ((509 : ℝ) / 250) ^ 2) * ((s + (6121 : ℝ)
      / 1000) ^ 2 + ((1671 : ℝ) / 500) ^ 2) = ((-928534850102111211330047348652367 : ℝ) /
      5981445312500000000000000000 + (2564741155874641367705754568719 : ℝ) /
      23365020751953125000000000 * Real.sqrt 2) + ((-336200749483634935054579152621049 : ℝ) /
      1922607421875000000000000000 + (707577386903639375759175055213 : ℝ) /
      5722045898437500000000000 * Real.sqrt 2) * s + ((-23909635349486381621191656971 : ℝ) /
      292968750000000000000000 + (462341057496326157133168283 : ℝ) / 8010864257812500000000 *
      Real.sqrt 2) * s ^ 2 + ((-2708238265606438166430229 : ℝ) / 140625000000000000000 +
      (104735689221661040597557 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-77272272836411983003 : ℝ) / 32812500000000000 + (182950246492405661 : ℝ) / 109863281250000
      * Real.sqrt 2) * s ^ 4 + ((-241047236745173 : ℝ) / 1640625000000 + (85229089910893 : ℝ) /
      820312500000 * Real.sqrt 2) * s ^ 5
      + ((-10054789349 : ℝ) / 2187500000 + (667072264 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_6
    ring
  linarith

private def uBeta_spPair1_7 (s : ℝ) : ℝ :=
  ((-23189495852382840478798056904857 : ℝ) / 149011611938476562500000000 +
    (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) +
    ((-657987929745863773634603662789 : ℝ) / 3755092620849609375000000 +
    (206845489077057070016173990513 : ℝ) / 1668930053710937500000000 * Real.sqrt 2) * s +
    ((-23385695175321231347519639 : ℝ) / 286102294921875000000 + (4136086246199049637831919 : ℝ) /
    71525573730468750000 * Real.sqrt 2) * s ^ 2 + ((-5297290711554393370423 : ℝ) /
    274658203125000000 + (14985796239665624396269 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 3
    + ((-345576084342004501 : ℝ) / 146484375000000 + (366339634399980751 : ℝ) / 219726562500000 *
    Real.sqrt 2) * s ^ 4 + ((-21558631608131 : ℝ) / 146484375000 + (60930160990643 : ℝ) /
    585937500000 * Real.sqrt 2) * s ^ 5
    + ((-89391419 : ℝ) / 19531250 + (95342044 : ℝ) / 29296875 * Real.sqrt 2) * s ^ 6
    + ((-6448 : ℝ) / 109375 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair1_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair1_7 s := by
  have hc0 : 0 ≤ ((-3039493828451334180204013699144394829 : ℝ) / 19531250000000000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-172525915956512065979824316657433991 : ℝ) / 984375000000000000000000000000 +
      (206845489077057070016173990513 : ℝ) / 1668930053710937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-766599260426759144681394534877 : ℝ) / 9375000000000000000000000 +
      (4136086246199049637831919 : ℝ) / 71525573730468750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-43400048751455237702558741 : ℝ) / 2250000000000000000000 +
      (14985796239665624396269 : ℝ) / 1098632812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-11052151979894792207 : ℝ) / 4687500000000000 + (366339634399980751 : ℝ) /
      219726562500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-172324669007173 : ℝ) / 1171875000000 + (60930160990643 : ℝ) / 585937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1437099329 : ℝ) / 312500000 + (95342044 : ℝ) / 29296875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (49173 : ℝ) / 10000) * (s + (373 : ℝ) / 250) * (s + (3 : ℝ) /
      10000) * ((s - (14199 : ℝ) / 2500) ^ 2 + ((20317 : ℝ) / 10000) ^ 2) * ((s + (6121 : ℝ) / 1000)
      ^ 2 + ((16689 : ℝ) / 5000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3039493828451334180204013699144394829 : ℝ) / 19531250000000000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) +
      ((-172525915956512065979824316657433991 : ℝ) / 984375000000000000000000000000 +
      (206845489077057070016173990513 : ℝ) / 1668930053710937500000000 * Real.sqrt 2) * s +
      ((-766599260426759144681394534877 : ℝ) / 9375000000000000000000000 +
      (4136086246199049637831919 : ℝ) / 71525573730468750000 * Real.sqrt 2) * s ^ 2 +
      ((-43400048751455237702558741 : ℝ) / 2250000000000000000000 + (14985796239665624396269 : ℝ) /
      1098632812500000000 * Real.sqrt 2) * s ^ 3 + ((-11052151979894792207 : ℝ) / 4687500000000000 +
      (366339634399980751 : ℝ) / 219726562500000 * Real.sqrt 2) * s ^ 4 + ((-172324669007173 : ℝ) /
      1171875000000 + (60930160990643 : ℝ) / 585937500000 * Real.sqrt 2) * s ^ 5
      + ((-1437099329 : ℝ) / 312500000 + (95342044 : ℝ) / 29296875 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair1_7 s - (3 : ℝ) / 1000 * (s + (49173 : ℝ) / 10000) * (s + (373 : ℝ) /
      250) * (s + (3 : ℝ) / 10000) * ((s - (14199 : ℝ) / 2500) ^ 2 + ((20317 : ℝ) / 10000) ^ 2) *
      ((s + (6121 : ℝ) / 1000) ^ 2 + ((16689 : ℝ) / 5000) ^ 2) =
      ((-3039493828451334180204013699144394829 : ℝ) / 19531250000000000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) +
      ((-172525915956512065979824316657433991 : ℝ) / 984375000000000000000000000000 +
      (206845489077057070016173990513 : ℝ) / 1668930053710937500000000 * Real.sqrt 2) * s +
      ((-766599260426759144681394534877 : ℝ) / 9375000000000000000000000 +
      (4136086246199049637831919 : ℝ) / 71525573730468750000 * Real.sqrt 2) * s ^ 2 +
      ((-43400048751455237702558741 : ℝ) / 2250000000000000000000 + (14985796239665624396269 : ℝ) /
      1098632812500000000 * Real.sqrt 2) * s ^ 3 + ((-11052151979894792207 : ℝ) / 4687500000000000 +
      (366339634399980751 : ℝ) / 219726562500000 * Real.sqrt 2) * s ^ 4 + ((-172324669007173 : ℝ) /
      1171875000000 + (60930160990643 : ℝ) / 585937500000 * Real.sqrt 2) * s ^ 5
      + ((-1437099329 : ℝ) / 312500000 + (95342044 : ℝ) / 29296875 * Real.sqrt 2) * s ^ 6
      + ((-54209 : ℝ) / 875000 + (4836 : ℝ) / 109375 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair1_7
    ring
  linarith

private theorem u_spPair1_bern (v s : ℝ) :
    uSpPairB 1 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spPair1_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spPair1_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spPair1_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spPair1_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spPair1_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spPair1_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spPair1_6 s
      + v ^ 7 * uBeta_spPair1_7 s
      := by
  unfold uSpPairB bernB0 bernB1 bernB2 bernB3 uPair_c0 uPair_c1 uPair_c2 uPair_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spPair1_0 uBeta_spPair1_1
    uBeta_spPair1_2 uBeta_spPair1_3 uBeta_spPair1_4 uBeta_spPair1_5 uBeta_spPair1_6 uBeta_spPair1_7
  ring

private theorem u_spPair1_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpPairB 1 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spPair1_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spPair1_0_nonneg hs) (uBeta_spPair1_1_nonneg hs) (uBeta_spPair1_2_nonneg hs)
    (uBeta_spPair1_3_nonneg hs) (uBeta_spPair1_4_nonneg hs) (uBeta_spPair1_5_nonneg hs)
    (uBeta_spPair1_6_nonneg hs) (uBeta_spPair1_7_nonneg hs)

/-! ### Test polynomial `spPair2` -/

private def uBeta_spPair2_0 (s : ℝ) : ℝ :=
  ((-12235135629 : ℝ) / 80000 + (34606648243 : ℝ) / 320000 * Real.sqrt 2)
    + ((-82369580986271 : ℝ) / 504000000 + (15534497992427 : ℝ) / 134400000 * Real.sqrt 2) * s
    + ((-1705625179157 : ℝ) / 24000000 + (452414550011 : ℝ) / 9000000 * Real.sqrt 2) * s ^ 2
    + ((-27432568669 : ℝ) / 1800000 + (12934896019 : ℝ) / 1200000 * Real.sqrt 2) * s ^ 3
    + ((-326144913 : ℝ) / 200000 + (518901647 : ℝ) / 450000 * Real.sqrt 2) * s ^ 4
    + ((-32676661 : ℝ) / 375000 + (18497533 : ℝ) / 300000 * Real.sqrt 2) * s ^ 5
    + ((-344939 : ℝ) / 125000 + (92357 : ℝ) / 46875 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_0 s := by
  have hc0 : 0 ≤ ((-12235135629 : ℝ) / 80000 + (34606648243 : ℝ) / 320000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-82369580986271 : ℝ) / 504000000 + (15534497992427 : ℝ) / 134400000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1705625179157 : ℝ) / 24000000 + (452414550011 : ℝ) / 9000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-27432568669 : ℝ) / 1800000 + (12934896019 : ℝ) / 1200000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-326144913 : ℝ) / 200000 + (518901647 : ℝ) / 450000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-32676661 : ℝ) / 375000 + (18497533 : ℝ) / 300000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-344939 : ℝ) / 125000 + (92357 : ℝ) / 46875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_0
  positivity

private def uBeta_spPair2_1 (s : ℝ) : ℝ :=
  ((-187816200296387 : ℝ) / 1225000000 + (13280761324836469 : ℝ) / 122500000000 * Real.sqrt 2) +
    ((-25799009314742009 : ℝ) / 157500000000 + (24327783360033289 : ℝ) / 210000000000 * Real.sqrt 2)
    * s + ((-534051508979147 : ℝ) / 7500000000 + (3966375209054179 : ℝ) / 78750000000 * Real.sqrt 2)
    * s ^ 2 + ((-120208833883007 : ℝ) / 7875000000 + (113360829247919 : ℝ) / 10500000000 *
    Real.sqrt 2) * s ^ 3
    + ((-40818537229 : ℝ) / 25000000 + (81178523117 : ℝ) / 70312500 * Real.sqrt 2) * s ^ 4
    + ((-143095072067 : ℝ) / 1640625000 + (28929264343 : ℝ) / 468750000 * Real.sqrt 2) * s ^ 5
    + ((-1509952151 : ℝ) / 546875000 + (808545763 : ℝ) / 410156250 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_1 s := by
  have hc0 : 0 ≤ ((-187816200296387 : ℝ) / 1225000000 + (13280761324836469 : ℝ) / 122500000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-25799009314742009 : ℝ) / 157500000000 + (24327783360033289 : ℝ) / 210000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-534051508979147 : ℝ) / 7500000000 + (3966375209054179 : ℝ) / 78750000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-120208833883007 : ℝ) / 7875000000 + (113360829247919 : ℝ) / 10500000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-40818537229 : ℝ) / 25000000 + (81178523117 : ℝ) / 70312500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-143095072067 : ℝ) / 1640625000 + (28929264343 : ℝ) / 468750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1509952151 : ℝ) / 546875000 + (808545763 : ℝ) / 410156250 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_1
  positivity

private def uBeta_spPair2_2 (s : ℝ) : ℝ :=
  ((-17651545543979410907 : ℝ) / 114843750000000 + (149779740943124548463 : ℝ) / 1378125000000000 *
    Real.sqrt 2) + ((-3591342260527919491 : ℝ) / 21875000000000 + (4354115232309082997 : ℝ) /
    37500000000000 * Real.sqrt 2) * s + ((-312140048862525441 : ℝ) / 4375000000000 +
    (70966759293332387 : ℝ) / 1406250000000 * Real.sqrt 2) * s ^ 2 + ((-25083432787095367 : ℝ) /
    1640625000000 + (11827249983196663 : ℝ) / 1093750000000 * Real.sqrt 2) * s ^ 3 +
    ((-35760389870171 : ℝ) / 21875000000 + (1422378626298947 : ℝ) / 1230468750000 * Real.sqrt 2) *
    s ^ 4 + ((-29839549582599 : ℝ) / 341796875000 + (253366327775891 : ℝ) / 4101562500000 *
    Real.sqrt 2) * s ^ 5
    + ((-1510796177 : ℝ) / 546875000 + (404483888 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_2 s := by
  have hc0 : 0 ≤ ((-17651545543979410907 : ℝ) / 114843750000000 + (149779740943124548463 : ℝ) /
      1378125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-3591342260527919491 : ℝ) / 21875000000000 + (4354115232309082997 : ℝ) /
      37500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-312140048862525441 : ℝ) / 4375000000000 + (70966759293332387 : ℝ) /
      1406250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-25083432787095367 : ℝ) / 1640625000000 + (11827249983196663 : ℝ) / 1093750000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-35760389870171 : ℝ) / 21875000000 + (1422378626298947 : ℝ) / 1230468750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-29839549582599 : ℝ) / 341796875000 + (253366327775891 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1510796177 : ℝ) / 546875000 + (404483888 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_2
  positivity

private def uBeta_spPair2_3 (s : ℝ) : ℝ :=
  ((-4608187856598952814767 : ℝ) / 29907226562500000 + (39102064670171093944561 : ℝ) /
    358886718750000000 * Real.sqrt 2) + ((-5061808455848145330857 : ℝ) / 30761718750000000 +
    (954626533903827772879 : ℝ) / 8203125000000000 * Real.sqrt 2) * s + ((-733010777225066921237
    : ℝ) / 10253906250000000 + (311087287324670974343 : ℝ) / 6152343750000000 * Real.sqrt 2) * s ^ 2
    + ((-6729487659169657471 : ℝ) / 439453125000000 + (31730650765481932489 : ℝ) / 2929687500000000
    * Real.sqrt 2) * s ^ 3 + ((-2797235100507309117 : ℝ) / 1708984375000000 + (4450422212101130863
    : ℝ) / 3845214843750000 * Real.sqrt 2) * s ^ 4 + ((-89602931039641 : ℝ) / 1025390625000 +
    (126800876654149 : ℝ) / 2050781250000 * Real.sqrt 2) * s ^ 5
    + ((-1511640203 : ℝ) / 546875000 + (809389789 : ℝ) / 410156250 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_3 s := by
  have hc0 : 0 ≤ ((-4608187856598952814767 : ℝ) / 29907226562500000 + (39102064670171093944561 : ℝ)
      / 358886718750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-5061808455848145330857 : ℝ) / 30761718750000000 + (954626533903827772879 : ℝ) /
      8203125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-733010777225066921237 : ℝ) / 10253906250000000 + (311087287324670974343 : ℝ) /
      6152343750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-6729487659169657471 : ℝ) / 439453125000000 + (31730650765481932489 : ℝ) /
      2929687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2797235100507309117 : ℝ) / 1708984375000000 + (4450422212101130863 : ℝ) /
      3845214843750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-89602931039641 : ℝ) / 1025390625000 + (126800876654149 : ℝ) / 2050781250000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1511640203 : ℝ) / 546875000 + (809389789 : ℝ) / 410156250 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_3
  positivity

private def uBeta_spPair2_4 (s : ℝ) : ℝ :=
  ((-2309825079215733575490021 : ℝ) / 14953613281250000000 + (783985052522086314144929 : ℝ) /
    7177734375000000000 * Real.sqrt 2) + ((-12683298204433036564129927 : ℝ) / 76904296875000000000 +
    (3986648045906506044104277 : ℝ) / 34179687500000000000 * Real.sqrt 2) * s +
    ((-367223083157769626383871 : ℝ) / 5126953125000000000 + (43484404560060393746 : ℝ) /
    858306884765625 * Real.sqrt 2) * s ^ 2 + ((-147442210383985866576547 : ℝ) / 9613037109375000000
    + (69521476542798424890461 : ℝ) / 6408691406250000000 * Real.sqrt 2) * s ^ 3 +
    ((-2800693622427595843 : ℝ) / 1708984375000000 + (4455917502719189077 : ℝ) / 3845214843750000 *
    Real.sqrt 2) * s ^ 4 + ((-89687266917407 : ℝ) / 1025390625000 + (253837339598471 : ℝ) /
    4101562500000 * Real.sqrt 2) * s ^ 5
    + ((-1512484229 : ℝ) / 546875000 + (404905901 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_4 s := by
  have hc0 : 0 ≤ ((-2309825079215733575490021 : ℝ) / 14953613281250000000 +
      (783985052522086314144929 : ℝ) / 7177734375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-12683298204433036564129927 : ℝ) / 76904296875000000000 +
      (3986648045906506044104277 : ℝ) / 34179687500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-367223083157769626383871 : ℝ) / 5126953125000000000 + (43484404560060393746 : ℝ)
      / 858306884765625 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-147442210383985866576547 : ℝ) / 9613037109375000000 + (69521476542798424890461
      : ℝ) / 6408691406250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2800693622427595843 : ℝ) / 1708984375000000 + (4455917502719189077 : ℝ) /
      3845214843750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-89687266917407 : ℝ) / 1025390625000 + (253837339598471 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1512484229 : ℝ) / 546875000 + (404905901 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_4
  positivity

private def uBeta_spPair2_5 (s : ℝ) : ℝ :=
  ((-434169717206149185243929647 : ℝ) / 2803802490234375000000 + (18420330714630616292293570243 : ℝ)
    / 168228149414062500000000 * Real.sqrt 2) + ((-441393888964878477654588727 : ℝ) /
    2670288085937500000000 + (1248658478453572799972709373 : ℝ) / 10681152343750000000000 *
    Real.sqrt 2) * s + ((-38327313155042776569269541 : ℝ) / 534057617187500000000 +
    (121994667198807798468221123 : ℝ) / 2403259277343750000000 * Real.sqrt 2) * s ^ 2 +
    ((-3281716512099096861283 : ℝ) / 213623046875000000 + (9284310279725495141349 : ℝ) /
    854492187500000000 * Real.sqrt 2) * s ^ 3 + ((-560831205541258859 : ℝ) / 341796875000000 +
    (446141908404587113 : ℝ) / 384521484375000 * Real.sqrt 2) * s ^ 4 + ((-5984777092073 : ℝ) /
    68359375000 + (25407308664641 : ℝ) / 410156250000 * Real.sqrt 2) * s ^ 5
    + ((-302665651 : ℝ) / 109375000 + (162046763 : ℝ) / 82031250 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_5 s := by
  have hc0 : 0 ≤ ((-434169717206149185243929647 : ℝ) / 2803802490234375000000 +
      (18420330714630616292293570243 : ℝ) / 168228149414062500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-441393888964878477654588727 : ℝ) / 2670288085937500000000 +
      (1248658478453572799972709373 : ℝ) / 10681152343750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-38327313155042776569269541 : ℝ) / 534057617187500000000 +
      (121994667198807798468221123 : ℝ) / 2403259277343750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-3281716512099096861283 : ℝ) / 213623046875000000 + (9284310279725495141349 : ℝ)
      / 854492187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-560831205541258859 : ℝ) / 341796875000000 + (446141908404587113 : ℝ) /
      384521484375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-5984777092073 : ℝ) / 68359375000 + (25407308664641 : ℝ) / 410156250000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-302665651 : ℝ) / 109375000 + (162046763 : ℝ) / 82031250 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_5
  positivity

private def uBeta_spPair2_6 (s : ℝ) : ℝ :=
  ((-906771176724483713189312529583 : ℝ) / 5841255187988281250000000 +
    (2564741155874641367705754568719 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
    ((-710996579600376622035497570213 : ℝ) / 4291534423828125000000000 +
    (1564370260884973534928083895497 : ℝ) / 13351440429687500000000000 * Real.sqrt 2) * s +
    ((-230414225563784539141787851 : ℝ) / 3204345703125000000000 + (122233475856265708549592363 : ℝ)
    / 2403259277343750000000 * Real.sqrt 2) * s ^ 2 + ((-29582528212991729804641 : ℝ) /
    1922607421875000000 + (13948670092587483457633 : ℝ) / 1281738281250000000 * Real.sqrt 2) * s ^ 3
    + ((-561524463936345843 : ℝ) / 341796875000000 + (127626484602533261 : ℝ) / 109863281250000 *
    Real.sqrt 2) * s ^ 4 + ((-17971219886141 : ℝ) / 205078125000 + (50861798890423 : ℝ) /
    820312500000 * Real.sqrt 2) * s ^ 5
    + ((-1514172281 : ℝ) / 546875000 + (405327914 : ℝ) / 205078125 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_6 s := by
  have hc0 : 0 ≤ ((-906771176724483713189312529583 : ℝ) / 5841255187988281250000000 +
      (2564741155874641367705754568719 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-710996579600376622035497570213 : ℝ) / 4291534423828125000000000 +
      (1564370260884973534928083895497 : ℝ) / 13351440429687500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-230414225563784539141787851 : ℝ) / 3204345703125000000000 +
      (122233475856265708549592363 : ℝ) / 2403259277343750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-29582528212991729804641 : ℝ) / 1922607421875000000 + (13948670092587483457633
      : ℝ) / 1281738281250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-561524463936345843 : ℝ) / 341796875000000 + (127626484602533261 : ℝ) /
      109863281250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-17971219886141 : ℝ) / 205078125000 + (50861798890423 : ℝ) / 820312500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1514172281 : ℝ) / 546875000 + (405327914 : ℝ) / 205078125 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_6
  positivity

private def uBeta_spPair2_7 (s : ℝ) : ℝ :=
  ((-23189495852382840478798056904857 : ℝ) / 149011611938476562500000000 +
    (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) +
    ((-155884307753994232776763893041 : ℝ) / 938773155212402343750000 +
    (587972213525019286511092071539 : ℝ) / 5006790161132812500000000 * Real.sqrt 2) * s +
    ((-2061298827578016772802843 : ℝ) / 28610229492187500000 + (17496108527948252165100869 : ℝ) /
    343322753906250000000 * Real.sqrt 2) * s ^ 2 + ((-4232811571007541526547 : ℝ) /
    274658203125000000 + (3991688393491057737797 : ℝ) / 366210937500000000 * Real.sqrt 2) * s ^ 3 +
    ((-80316928619777867 : ℝ) / 48828125000000 + (127784032538715863 : ℝ) / 109863281250000 *
    Real.sqrt 2) * s ^ 4 + ((-12848656580891 : ℝ) / 146484375000 + (18181790215399 : ℝ) /
    292968750000 * Real.sqrt 2) * s ^ 5
    + ((-216430901 : ℝ) / 78125000 + (115868263 : ℝ) / 58593750 * Real.sqrt 2) * s ^ 6
    + ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair2_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair2_7 s := by
  have hc0 : 0 ≤ ((-23189495852382840478798056904857 : ℝ) / 149011611938476562500000000 +
      (8198725757525686727343811240369 : ℝ) / 74505805969238281250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-155884307753994232776763893041 : ℝ) / 938773155212402343750000 +
      (587972213525019286511092071539 : ℝ) / 5006790161132812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-2061298827578016772802843 : ℝ) / 28610229492187500000 +
      (17496108527948252165100869 : ℝ) / 343322753906250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-4232811571007541526547 : ℝ) / 274658203125000000 + (3991688393491057737797 : ℝ)
      / 366210937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-80316928619777867 : ℝ) / 48828125000000 + (127784032538715863 : ℝ) /
      109863281250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-12848656580891 : ℝ) / 146484375000 + (18181790215399 : ℝ) / 292968750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-216430901 : ℝ) / 78125000 + (115868263 : ℝ) / 58593750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1074 : ℝ) / 21875 + (1611 : ℝ) / 43750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  unfold uBeta_spPair2_7
  positivity

private theorem u_spPair2_bern (v s : ℝ) :
    uSpPairB 2 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spPair2_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spPair2_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spPair2_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spPair2_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spPair2_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spPair2_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spPair2_6 s
      + v ^ 7 * uBeta_spPair2_7 s
      := by
  unfold uSpPairB bernB0 bernB1 bernB2 bernB3 uPair_c0 uPair_c1 uPair_c2 uPair_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spPair2_0 uBeta_spPair2_1
    uBeta_spPair2_2 uBeta_spPair2_3 uBeta_spPair2_4 uBeta_spPair2_5 uBeta_spPair2_6 uBeta_spPair2_7
  ring

private theorem u_spPair2_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpPairB 2 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spPair2_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spPair2_0_nonneg hs) (uBeta_spPair2_1_nonneg hs) (uBeta_spPair2_2_nonneg hs)
    (uBeta_spPair2_3_nonneg hs) (uBeta_spPair2_4_nonneg hs) (uBeta_spPair2_5_nonneg hs)
    (uBeta_spPair2_6_nonneg hs) (uBeta_spPair2_7_nonneg hs)

/-! ### Test polynomial `spPair3` -/

private def uBeta_spPair3_0 (s : ℝ) : ℝ :=
  ((-4078378543 : ℝ) / 80000 + (34606648243 : ℝ) / 960000 * Real.sqrt 2)
    + ((-25939344585557 : ℝ) / 504000000 + (14673965931787 : ℝ) / 403200000 * Real.sqrt 2) * s
    + ((-1494081824957 : ℝ) / 72000000 + (176083673201 : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2
    + ((-4020814047 : ℝ) / 1000000 + (102348236029 : ℝ) / 36000000 * Real.sqrt 2) * s ^ 3
    + ((-22592723 : ℝ) / 60000 + (119790131 : ℝ) / 450000 * Real.sqrt 2) * s ^ 4
    + ((-1756523 : ℝ) / 93750 + (994303 : ℝ) / 75000 * Real.sqrt 2) * s ^ 5
    + ((-296549 : ℝ) / 375000 + (317593 : ℝ) / 562500 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_0 s := by
  have hc0 : 0 ≤ ((-3186263467615532731963211279 : ℝ) / 62500000000000000000000 + (34606648243 : ℝ)
      / 960000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-81062782724240063368447387 : ℝ) / 1575000000000000000000 + (14673965931787 : ℝ)
      / 403200000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-23345584216379919375299 : ℝ) / 1125000000000000000 + (176083673201 : ℝ) /
      12000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1005151485607454839 : ℝ) / 250000000000000 + (102348236029 : ℝ) / 36000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1129351698042493 : ℝ) / 3000000000000 + (119790131 : ℝ) / 450000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-112444708907 : ℝ) / 6000000000 + (994303 : ℝ) / 75000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-238789 : ℝ) / 300000 + (317593 : ℝ) / 562500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (191 : ℝ) / 500) * ((s + (5123 : ℝ) / 1000) ^ 2 + ((369 : ℝ) /
      500) ^ 2) * ((s - (789 : ℝ) / 250) ^ 2 + ((69 : ℝ) / 100) ^ 2) * ((s + (376 : ℝ) / 125) ^ 2 +
      ((49 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3186263467615532731963211279 : ℝ) / 62500000000000000000000 + (34606648243 : ℝ)
      / 960000 * Real.sqrt 2) + ((-81062782724240063368447387 : ℝ) / 1575000000000000000000 +
      (14673965931787 : ℝ) / 403200000 * Real.sqrt 2) * s + ((-23345584216379919375299 : ℝ) /
      1125000000000000000 + (176083673201 : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2 +
      ((-1005151485607454839 : ℝ) / 250000000000000 + (102348236029 : ℝ) / 36000000 * Real.sqrt 2) *
      s ^ 3
      + ((-1129351698042493 : ℝ) / 3000000000000 + (119790131 : ℝ) / 450000 * Real.sqrt 2) * s ^ 4
      + ((-112444708907 : ℝ) / 6000000000 + (994303 : ℝ) / 75000 * Real.sqrt 2) * s ^ 5
      + ((-238789 : ℝ) / 300000 + (317593 : ℝ) / 562500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_0 s - (1 : ℝ) / 2000 * (s + (191 : ℝ) / 500) * ((s + (5123 : ℝ) / 1000)
      ^ 2 + ((369 : ℝ) / 500) ^ 2) * ((s - (789 : ℝ) / 250) ^ 2 + ((69 : ℝ) / 100) ^ 2) * ((s + (376
      : ℝ) / 125) ^ 2 + ((49 : ℝ) / 500) ^ 2) = ((-3186263467615532731963211279 : ℝ) /
      62500000000000000000000 + (34606648243 : ℝ) / 960000 * Real.sqrt 2) +
      ((-81062782724240063368447387 : ℝ) / 1575000000000000000000 + (14673965931787 : ℝ) / 403200000
      * Real.sqrt 2) * s + ((-23345584216379919375299 : ℝ) / 1125000000000000000 + (176083673201
      : ℝ) / 12000000 * Real.sqrt 2) * s ^ 2 + ((-1005151485607454839 : ℝ) / 250000000000000 +
      (102348236029 : ℝ) / 36000000 * Real.sqrt 2) * s ^ 3
      + ((-1129351698042493 : ℝ) / 3000000000000 + (119790131 : ℝ) / 450000 * Real.sqrt 2) * s ^ 4
      + ((-112444708907 : ℝ) / 6000000000 + (994303 : ℝ) / 75000 * Real.sqrt 2) * s ^ 5
      + ((-238789 : ℝ) / 300000 + (317593 : ℝ) / 562500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_0
    ring
  linarith

private def uBeta_spPair3_1 (s : ℝ) : ℝ :=
  ((-187816200296387 : ℝ) / 3675000000 + (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) +
    ((-8124480615771883 : ℝ) / 157500000000 + (22980184103671369 : ℝ) / 630000000000 * Real.sqrt 2)
    * s
    + ((-654945925208641 : ℝ) / 31500000000 + (3675620819403 : ℝ) / 250000000 * Real.sqrt 2) * s ^ 2
    + ((-6342978030673 : ℝ) / 1575000000 + (89698912475087 : ℝ) / 31500000000 * Real.sqrt 2) * s ^ 3
    + ((-989684061823 : ℝ) / 2625000000 + (1049488751419 : ℝ) / 3937500000 * Real.sqrt 2) * s ^ 4
    + ((-30770681369 : ℝ) / 1640625000 + (87089346899 : ℝ) / 6562500000 * Real.sqrt 2) * s ^ 5
    + ((-324535919 : ℝ) / 410156250 + (347552794 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_1 s := by
  have hc0 : 0 ≤ ((-1502541847944942252331910716111 : ℝ) / 29400000000000000000000000 +
      (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-406235330754621914723153117 : ℝ) / 7875000000000000000000 + (22980184103671369
      : ℝ) / 630000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-2619846114569425169812981 : ℝ) / 126000000000000000000 + (3675620819403 : ℝ) /
      250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-507412438784933671337 : ℝ) / 126000000000000000 + (89698912475087 : ℝ) /
      31500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-316619091184847 : ℝ) / 840000000000 + (1049488751419 : ℝ) / 3937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-492447478889 : ℝ) / 26250000000 + (87089346899 : ℝ) / 6562500000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20905919441 : ℝ) / 26250000000 + (347552794 : ℝ) / 615234375 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (333 : ℝ) / 1000) * ((s + (646 : ℝ) / 125) ^ 2 + ((743 : ℝ) /
      1000) ^ 2) * ((s - (629 : ℝ) / 200) ^ 2 + ((84 : ℝ) / 125) ^ 2) * ((s + (2977 : ℝ) / 1000) ^ 2
      + ((101 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1502541847944942252331910716111 : ℝ) / 29400000000000000000000000 +
      (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) + ((-406235330754621914723153117 : ℝ) /
      7875000000000000000000 + (22980184103671369 : ℝ) / 630000000000 * Real.sqrt 2) * s +
      ((-2619846114569425169812981 : ℝ) / 126000000000000000000 + (3675620819403 : ℝ) / 250000000 *
      Real.sqrt 2) * s ^ 2 + ((-507412438784933671337 : ℝ) / 126000000000000000 + (89698912475087
      : ℝ) / 31500000000 * Real.sqrt 2) * s ^ 3 + ((-316619091184847 : ℝ) / 840000000000 +
      (1049488751419 : ℝ) / 3937500000 * Real.sqrt 2) * s ^ 4
      + ((-492447478889 : ℝ) / 26250000000 + (87089346899 : ℝ) / 6562500000 * Real.sqrt 2) * s ^ 5
      + ((-20905919441 : ℝ) / 26250000000 + (347552794 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_1 s - (1 : ℝ) / 2000 * (s + (333 : ℝ) / 1000) * ((s + (646 : ℝ) / 125)
      ^ 2 + ((743 : ℝ) / 1000) ^ 2) * ((s - (629 : ℝ) / 200) ^ 2 + ((84 : ℝ) / 125) ^ 2) * ((s +
      (2977 : ℝ) / 1000) ^ 2 + ((101 : ℝ) / 1000) ^ 2) = ((-1502541847944942252331910716111 : ℝ) /
      29400000000000000000000000 + (13280761324836469 : ℝ) / 367500000000 * Real.sqrt 2) +
      ((-406235330754621914723153117 : ℝ) / 7875000000000000000000 + (22980184103671369 : ℝ) /
      630000000000 * Real.sqrt 2) * s + ((-2619846114569425169812981 : ℝ) / 126000000000000000000 +
      (3675620819403 : ℝ) / 250000000 * Real.sqrt 2) * s ^ 2 + ((-507412438784933671337 : ℝ) /
      126000000000000000 + (89698912475087 : ℝ) / 31500000000 * Real.sqrt 2) * s ^ 3 +
      ((-316619091184847 : ℝ) / 840000000000 + (1049488751419 : ℝ) / 3937500000 * Real.sqrt 2) *
      s ^ 4
      + ((-492447478889 : ℝ) / 26250000000 + (87089346899 : ℝ) / 6562500000 * Real.sqrt 2) * s ^ 5
      + ((-20905919441 : ℝ) / 26250000000 + (347552794 : ℝ) / 615234375 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_1
    ring
  linarith

private def uBeta_spPair3_2 (s : ℝ) : ℝ :=
  ((-17651545543979410907 : ℝ) / 344531250000000 + (149779740943124548463 : ℝ) / 4134375000000000 *
    Real.sqrt 2) + ((-3392900129310795491 : ℝ) / 65625000000000 + (9596842345435260593 : ℝ) /
    262500000000000 * Real.sqrt 2) * s + ((-13020508812296661 : ℝ) / 625000000000 +
    (19334943211313683 : ℝ) / 1312500000000 * Real.sqrt 2) * s ^ 2 + ((-19853719324012507 : ℝ) /
    4921875000000 + (1247824293438381 : ℝ) / 437500000000 * Real.sqrt 2) * s ^ 3 +
    ((-154834057035151 : ℝ) / 410156250000 + (3648664755109 : ℝ) / 13671875000 * Real.sqrt 2) *
    s ^ 4
    + ((-802141442576 : ℝ) / 42724609375 + (6810722247559 : ℝ) / 512695312500 * Real.sqrt 2) * s ^ 5
    + ((-1298885477 : ℝ) / 1640625000 + (1390952977 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_2 s := by
  have hc0 : 0 ≤ ((-22594131897496781686392797437 : ℝ) / 441000000000000000000000 +
      (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-54287860426870444540979903 : ℝ) / 1050000000000000000000 + (9596842345435260593
      : ℝ) / 262500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-10416655145402368536597 : ℝ) / 500000000000000000 + (19334943211313683 : ℝ) /
      1312500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-254114912420183725307 : ℝ) / 63000000000000000 + (1247824293438381 : ℝ) /
      437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-19813765277240663 : ℝ) / 52500000000000 + (3648664755109 : ℝ) / 13671875000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-821583898588449 : ℝ) / 43750000000000 + (6810722247559 : ℝ) / 512695312500 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-10458926941 : ℝ) / 13125000000 + (1390952977 : ℝ) / 2460937500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (141 : ℝ) / 500) * ((s + (5211 : ℝ) / 1000) ^ 2 + ((187 : ℝ) /
      250) ^ 2) * ((s - (783 : ℝ) / 250) ^ 2 + ((327 : ℝ) / 500) ^ 2) * ((s + (2949 : ℝ) / 1000) ^ 2
      + ((101 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-22594131897496781686392797437 : ℝ) / 441000000000000000000000 +
      (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) + ((-54287860426870444540979903
      : ℝ) / 1050000000000000000000 + (9596842345435260593 : ℝ) / 262500000000000 * Real.sqrt 2) * s
      + ((-10416655145402368536597 : ℝ) / 500000000000000000 + (19334943211313683 : ℝ) /
      1312500000000 * Real.sqrt 2) * s ^ 2 + ((-254114912420183725307 : ℝ) / 63000000000000000 +
      (1247824293438381 : ℝ) / 437500000000 * Real.sqrt 2) * s ^ 3 + ((-19813765277240663 : ℝ) /
      52500000000000 + (3648664755109 : ℝ) / 13671875000 * Real.sqrt 2) * s ^ 4 + ((-821583898588449
      : ℝ) / 43750000000000 + (6810722247559 : ℝ) / 512695312500 * Real.sqrt 2) * s ^ 5
      + ((-10458926941 : ℝ) / 13125000000 + (1390952977 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_2 s - (1 : ℝ) / 2000 * (s + (141 : ℝ) / 500) * ((s + (5211 : ℝ) / 1000)
      ^ 2 + ((187 : ℝ) / 250) ^ 2) * ((s - (783 : ℝ) / 250) ^ 2 + ((327 : ℝ) / 500) ^ 2) * ((s +
      (2949 : ℝ) / 1000) ^ 2 + ((101 : ℝ) / 1000) ^ 2) = ((-22594131897496781686392797437 : ℝ) /
      441000000000000000000000 + (149779740943124548463 : ℝ) / 4134375000000000 * Real.sqrt 2) +
      ((-54287860426870444540979903 : ℝ) / 1050000000000000000000 + (9596842345435260593 : ℝ) /
      262500000000000 * Real.sqrt 2) * s + ((-10416655145402368536597 : ℝ) / 500000000000000000 +
      (19334943211313683 : ℝ) / 1312500000000 * Real.sqrt 2) * s ^ 2 + ((-254114912420183725307 : ℝ)
      / 63000000000000000 + (1247824293438381 : ℝ) / 437500000000 * Real.sqrt 2) * s ^ 3 +
      ((-19813765277240663 : ℝ) / 52500000000000 + (3648664755109 : ℝ) / 13671875000 * Real.sqrt 2)
      * s ^ 4 + ((-821583898588449 : ℝ) / 43750000000000 + (6810722247559 : ℝ) / 512695312500 *
      Real.sqrt 2) * s ^ 5
      + ((-10458926941 : ℝ) / 13125000000 + (1390952977 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_2
    ring
  linarith

private def uBeta_spPair3_3 (s : ℝ) : ℝ :=
  ((-4608187856598952814767 : ℝ) / 89721679687500000 + (39102064670171093944561 : ℝ) /
    1076660156250000000 * Real.sqrt 2) + ((-531346639278824156203 : ℝ) / 10253906250000000 +
    (128821342983887237689 : ℝ) / 3515625000000000 * Real.sqrt 2) * s + ((-18346092650279861029 : ℝ)
    / 878906250000000 + (1351350002915065781 : ℝ) / 91552734375000 * Real.sqrt 2) * s ^ 2 +
    ((-62142759844329751303 : ℝ) / 15380859375000000 + (175757845366513902613 : ℝ) /
    61523437500000000 * Real.sqrt 2) * s ^ 3 + ((-276839660215504777 : ℝ) / 732421875000000 +
    (2054968245632120939 : ℝ) / 7690429687500000 * Real.sqrt 2) * s ^ 4 + ((-19271126611097 : ℝ) /
    1025390625000 + (54540753818291 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
    + ((-649813639 : ℝ) / 820312500 + (695847389 : ℝ) / 1230468750 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_3 s := by
  have hc0 : 0 ≤ ((-73731408411213454037831713 : ℝ) / 1435546875000000000000 +
      (39102064670171093944561 : ℝ) / 1076660156250000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-8501766598609496090731 : ℝ) / 164062500000000000 + (128821342983887237689 : ℝ) /
      3515625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1467722326001163937373 : ℝ) / 70312500000000000 + (1351350002915065781 : ℝ) /
      91552734375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-248558829987985732087 : ℝ) / 61523437500000000 + (175757845366513902613 : ℝ) /
      61523437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2214159300018272591 : ℝ) / 5859375000000000 + (2054968245632120939 : ℝ) /
      7690429687500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-154204350573151 : ℝ) / 8203125000000 + (54540753818291 : ℝ) / 4101562500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-10464913849 : ℝ) / 13125000000 + (695847389 : ℝ) / 1230468750 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (23 : ℝ) / 100) * ((s + (1313 : ℝ) / 250) ^ 2 + ((94 : ℝ) /
      125) ^ 2) * ((s - (1559 : ℝ) / 500) ^ 2 + ((317 : ℝ) / 500) ^ 2) * ((s + (731 : ℝ) / 250) ^ 2
      + ((1 : ℝ) / 10) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-73731408411213454037831713 : ℝ) / 1435546875000000000000 +
      (39102064670171093944561 : ℝ) / 1076660156250000000 * Real.sqrt 2) + ((-8501766598609496090731
      : ℝ) / 164062500000000000 + (128821342983887237689 : ℝ) / 3515625000000000 * Real.sqrt 2) * s
      + ((-1467722326001163937373 : ℝ) / 70312500000000000 + (1351350002915065781 : ℝ) /
      91552734375000 * Real.sqrt 2) * s ^ 2 + ((-248558829987985732087 : ℝ) / 61523437500000000 +
      (175757845366513902613 : ℝ) / 61523437500000000 * Real.sqrt 2) * s ^ 3 +
      ((-2214159300018272591 : ℝ) / 5859375000000000 + (2054968245632120939 : ℝ) / 7690429687500000
      * Real.sqrt 2) * s ^ 4 + ((-154204350573151 : ℝ) / 8203125000000 + (54540753818291 : ℝ) /
      4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-10464913849 : ℝ) / 13125000000 + (695847389 : ℝ) / 1230468750 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_3 s - (1 : ℝ) / 2000 * (s + (23 : ℝ) / 100) * ((s + (1313 : ℝ) / 250) ^
      2 + ((94 : ℝ) / 125) ^ 2) * ((s - (1559 : ℝ) / 500) ^ 2 + ((317 : ℝ) / 500) ^ 2) * ((s + (731
      : ℝ) / 250) ^ 2 + ((1 : ℝ) / 10) ^ 2) = ((-73731408411213454037831713 : ℝ) /
      1435546875000000000000 + (39102064670171093944561 : ℝ) / 1076660156250000000 * Real.sqrt 2) +
      ((-8501766598609496090731 : ℝ) / 164062500000000000 + (128821342983887237689 : ℝ) /
      3515625000000000 * Real.sqrt 2) * s + ((-1467722326001163937373 : ℝ) / 70312500000000000 +
      (1351350002915065781 : ℝ) / 91552734375000 * Real.sqrt 2) * s ^ 2 + ((-248558829987985732087
      : ℝ) / 61523437500000000 + (175757845366513902613 : ℝ) / 61523437500000000 * Real.sqrt 2) *
      s ^ 3 + ((-2214159300018272591 : ℝ) / 5859375000000000 + (2054968245632120939 : ℝ) /
      7690429687500000 * Real.sqrt 2) * s ^ 4 + ((-154204350573151 : ℝ) / 8203125000000 +
      (54540753818291 : ℝ) / 4101562500000 * Real.sqrt 2) * s ^ 5
      + ((-10464913849 : ℝ) / 13125000000 + (695847389 : ℝ) / 1230468750 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_3
    ring
  linarith

private def uBeta_spPair3_4 (s : ℝ) : ℝ :=
  ((-769941693071911191830007 : ℝ) / 14953613281250000000 + (783985052522086314144929 : ℝ) /
    21533203125000000000 * Real.sqrt 2) + ((-1331388824157807822849583 : ℝ) / 25634765625000000000 +
    (1613928119680491868622633 : ℝ) / 43945312500000000000 * Real.sqrt 2) * s +
    ((-1608439648272320850243763 : ℝ) / 76904296875000000000 + (37912188966237513708899 : ℝ) /
    2563476562500000000 * Real.sqrt 2) * s ^ 2 + ((-5557393387999452509651 : ℝ) /
    1373291015625000000 + (110025532129685390087671 : ℝ) / 38452148437500000000 * Real.sqrt 2) *
    s ^ 3 + ((-970166205802420003 : ℝ) / 2563476562500000 + (1028782841457257503 : ℝ) /
    3845214843750000 * Real.sqrt 2) * s ^ 4 + ((-4822717955861 : ℝ) / 256347656250 + (13648942331333
    : ℝ) / 1025390625000 * Real.sqrt 2) * s ^ 5
    + ((-1300369079 : ℝ) / 1640625000 + (1392436579 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_4 s := by
  have hc0 : 0 ≤ ((-1009182148854489949760042216493 : ℝ) / 19600000000000000000000000 +
      (783985052522086314144929 : ℝ) / 21533203125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-10907009477864973126262731551 : ℝ) / 210000000000000000000000 +
      (1613928119680491868622633 : ℝ) / 43945312500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1647081311398620572483152687 : ℝ) / 78750000000000000000000 +
      (37912188966237513708899 : ℝ) / 2563476562500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-5690496425749541455429499 : ℝ) / 1406250000000000000000 +
      (110025532129685390087671 : ℝ) / 38452148437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-248300035485652692643 : ℝ) / 656250000000000000 + (1028782841457257503 : ℝ) /
      3845214843750000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-2469788925591457 : ℝ) / 131250000000000 + (13648942331333 : ℝ) / 1025390625000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20941762139 : ℝ) / 26250000000 + (1392436579 : ℝ) / 2460937500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (177 : ℝ) / 1000) * ((s + (529 : ℝ) / 100) ^ 2 + ((757 : ℝ) /
      1000) ^ 2) * ((s - (3103 : ℝ) / 1000) ^ 2 + ((307 : ℝ) / 500) ^ 2) * ((s + (29 : ℝ) / 10) ^ 2
      + ((97 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-1009182148854489949760042216493 : ℝ) / 19600000000000000000000000 +
      (783985052522086314144929 : ℝ) / 21533203125000000000 * Real.sqrt 2) +
      ((-10907009477864973126262731551 : ℝ) / 210000000000000000000000 + (1613928119680491868622633
      : ℝ) / 43945312500000000000 * Real.sqrt 2) * s + ((-1647081311398620572483152687 : ℝ) /
      78750000000000000000000 + (37912188966237513708899 : ℝ) / 2563476562500000000 * Real.sqrt 2) *
      s ^ 2 + ((-5690496425749541455429499 : ℝ) / 1406250000000000000000 + (110025532129685390087671
      : ℝ) / 38452148437500000000 * Real.sqrt 2) * s ^ 3 + ((-248300035485652692643 : ℝ) /
      656250000000000000 + (1028782841457257503 : ℝ) / 3845214843750000 * Real.sqrt 2) * s ^ 4 +
      ((-2469788925591457 : ℝ) / 131250000000000 + (13648942331333 : ℝ) / 1025390625000 *
      Real.sqrt 2) * s ^ 5
      + ((-20941762139 : ℝ) / 26250000000 + (1392436579 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_4 s - (1 : ℝ) / 2000 * (s + (177 : ℝ) / 1000) * ((s + (529 : ℝ) / 100)
      ^ 2 + ((757 : ℝ) / 1000) ^ 2) * ((s - (3103 : ℝ) / 1000) ^ 2 + ((307 : ℝ) / 500) ^ 2) * ((s +
      (29 : ℝ) / 10) ^ 2 + ((97 : ℝ) / 1000) ^ 2) = ((-1009182148854489949760042216493 : ℝ) /
      19600000000000000000000000 + (783985052522086314144929 : ℝ) / 21533203125000000000 *
      Real.sqrt 2) + ((-10907009477864973126262731551 : ℝ) / 210000000000000000000000 +
      (1613928119680491868622633 : ℝ) / 43945312500000000000 * Real.sqrt 2) * s +
      ((-1647081311398620572483152687 : ℝ) / 78750000000000000000000 + (37912188966237513708899 : ℝ)
      / 2563476562500000000 * Real.sqrt 2) * s ^ 2 + ((-5690496425749541455429499 : ℝ) /
      1406250000000000000000 + (110025532129685390087671 : ℝ) / 38452148437500000000 * Real.sqrt 2)
      * s ^ 3 + ((-248300035485652692643 : ℝ) / 656250000000000000 + (1028782841457257503 : ℝ) /
      3845214843750000 * Real.sqrt 2) * s ^ 4 + ((-2469788925591457 : ℝ) / 131250000000000 +
      (13648942331333 : ℝ) / 1025390625000 * Real.sqrt 2) * s ^ 5
      + ((-20941762139 : ℝ) / 26250000000 + (1392436579 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_4
    ring
  linarith

private def uBeta_spPair3_5 (s : ℝ) : ℝ :=
  ((-434169717206149185243929647 : ℝ) / 8411407470703125000000 + (18420330714630616292293570243 : ℝ)
    / 504684448242187500000000 * Real.sqrt 2) + ((-417005721663801730131115207 : ℝ) /
    8010864257812500000000 + (1179498724979702834596446653 : ℝ) / 32043457031250000000000 *
    Real.sqrt 2) * s + ((-167875266411954290606403001 : ℝ) / 8010864257812500000000 +
    (19784754125805872631712139 : ℝ) / 1335144042968750000000 * Real.sqrt 2) * s ^ 2 +
    ((-865875158833878246673 : ℝ) / 213623046875000000 + (7346846252621622430057 : ℝ) /
    2563476562500000000 * Real.sqrt 2) * s ^ 3 + ((-388558017175532503 : ℝ) / 1025390625000000 +
    (137344415949690001 : ℝ) / 512695312500000 * Real.sqrt 2) * s ^ 4 + ((-1287375350591 : ℝ) /
    68359375000 + (1561452128617 : ℝ) / 117187500000 * Real.sqrt 2) * s ^ 5
    + ((-32527772 : ℝ) / 41015625 + (69658919 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_5 s := by
  have hc0 : 0 ≤ ((-14226919198792994737677325893671 : ℝ) / 275625000000000000000000000 +
      (18420330714630616292293570243 : ℝ) / 504684448242187500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1708096517011553586019639928497 : ℝ) / 32812500000000000000000000 +
      (1179498724979702834596446653 : ℝ) / 32043457031250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-42976922056609882072528621381 : ℝ) / 2050781250000000000000000 +
      (19784754125805872631712139 : ℝ) / 1335144042968750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-221652025639936396382663 : ℝ) / 54687500000000000000 + (7346846252621622430057
      : ℝ) / 2563476562500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-776934230025936881 : ℝ) / 2050781250000000 + (137344415949690001 : ℝ) /
      512695312500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-164833164002523 : ℝ) / 8750000000000 + (1561452128617 : ℝ) / 117187500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1047259579 : ℝ) / 1312500000 + (69658919 : ℝ) / 123046875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2000 * (s + (7 : ℝ) / 50) * ((s + (993 : ℝ) / 200) ^ 2 + ((2471 : ℝ) /
      1000) ^ 2) * ((s - (1523 : ℝ) / 500) ^ 2 + ((381 : ℝ) / 1000) ^ 2) * ((s + (573 : ℝ) / 200) ^
      2 + ((31 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-14226919198792994737677325893671 : ℝ) / 275625000000000000000000000 +
      (18420330714630616292293570243 : ℝ) / 504684448242187500000000 * Real.sqrt 2) +
      ((-1708096517011553586019639928497 : ℝ) / 32812500000000000000000000 +
      (1179498724979702834596446653 : ℝ) / 32043457031250000000000 * Real.sqrt 2) * s +
      ((-42976922056609882072528621381 : ℝ) / 2050781250000000000000000 +
      (19784754125805872631712139 : ℝ) / 1335144042968750000000 * Real.sqrt 2) * s ^ 2 +
      ((-221652025639936396382663 : ℝ) / 54687500000000000000 + (7346846252621622430057 : ℝ) /
      2563476562500000000 * Real.sqrt 2) * s ^ 3 + ((-776934230025936881 : ℝ) / 2050781250000000 +
      (137344415949690001 : ℝ) / 512695312500000 * Real.sqrt 2) * s ^ 4 + ((-164833164002523 : ℝ) /
      8750000000000 + (1561452128617 : ℝ) / 117187500000 * Real.sqrt 2) * s ^ 5
      + ((-1047259579 : ℝ) / 1312500000 + (69658919 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_5 s - (1 : ℝ) / 2000 * (s + (7 : ℝ) / 50) * ((s + (993 : ℝ) / 200) ^ 2
      + ((2471 : ℝ) / 1000) ^ 2) * ((s - (1523 : ℝ) / 500) ^ 2 + ((381 : ℝ) / 1000) ^ 2) * ((s +
      (573 : ℝ) / 200) ^ 2 + ((31 : ℝ) / 1000) ^ 2) = ((-14226919198792994737677325893671 : ℝ) /
      275625000000000000000000000 + (18420330714630616292293570243 : ℝ) / 504684448242187500000000 *
      Real.sqrt 2) + ((-1708096517011553586019639928497 : ℝ) / 32812500000000000000000000 +
      (1179498724979702834596446653 : ℝ) / 32043457031250000000000 * Real.sqrt 2) * s +
      ((-42976922056609882072528621381 : ℝ) / 2050781250000000000000000 +
      (19784754125805872631712139 : ℝ) / 1335144042968750000000 * Real.sqrt 2) * s ^ 2 +
      ((-221652025639936396382663 : ℝ) / 54687500000000000000 + (7346846252621622430057 : ℝ) /
      2563476562500000000 * Real.sqrt 2) * s ^ 3 + ((-776934230025936881 : ℝ) / 2050781250000000 +
      (137344415949690001 : ℝ) / 512695312500000 * Real.sqrt 2) * s ^ 4 + ((-164833164002523 : ℝ) /
      8750000000000 + (1561452128617 : ℝ) / 117187500000 * Real.sqrt 2) * s ^ 5
      + ((-1047259579 : ℝ) / 1312500000 + (69658919 : ℝ) / 123046875 * Real.sqrt 2) * s ^ 6
      + ((-76337 : ℝ) / 5250000 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_5
    ring
  linarith

private def uBeta_spPair3_6 (s : ℝ) : ℝ :=
  ((-906771176724483713189312529583 : ℝ) / 17523765563964843750000000 +
    (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
    ((-1567330162707014213291027630497 : ℝ) / 30040740966796875000000000 +
    (4433179856984365579254277986491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) * s +
    ((-144176057852375350035479273 : ℝ) / 6866455078125000000000 + (39647309641981334707123793 : ℝ)
    / 2670288085937500000000 * Real.sqrt 2) * s ^ 2 + ((-7805422070081324312671 : ℝ) /
    1922607421875000000 + (22076027751101266573013 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3
    + ((-48631266174408907 : ℝ) / 128173828125000 + (12892311982962383 : ℝ) / 48065185546875 *
    Real.sqrt 2) * s ^ 4
    + ((-483260047934 : ℝ) / 25634765625 + (1367647983677 : ℝ) / 102539062500 * Real.sqrt 2) * s ^ 5
    + ((-1301852681 : ℝ) / 1640625000 + (1393920181 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_6 s := by
  have hc0 : 0 ≤ ((-29713132638150294111358424233158869 : ℝ) / 574218750000000000000000000000 +
      (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-3209962885558963272871202152929731 : ℝ) / 61523437500000000000000000000 +
      (4433179856984365579254277986491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-9227471708776095981693157847 : ℝ) / 439453125000000000000000 +
      (39647309641981334707123793 : ℝ) / 2670288085937500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1998093094111677584811901 : ℝ) / 492187500000000000000 +
      (22076027751101266573013 : ℝ) / 7690429687500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-6223348399558878671 : ℝ) / 16406250000000000 + (12892311982962383 : ℝ) /
      48065185546875 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-123782978514359 : ℝ) / 6562500000000 + (1367647983677 : ℝ) / 102539062500 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1314162461 : ℝ) / 1640625000 + (1393920181 : ℝ) / 2460937500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (53 : ℝ) / 62500 * (s + (43 : ℝ) / 500) * ((s + (2149 : ℝ) / 500) ^ 2 + ((437 : ℝ) /
      200) ^ 2) * ((s - (2611 : ℝ) / 1000) ^ 2 + ((19 : ℝ) / 20) ^ 2) * ((s + (1347 : ℝ) / 500) ^ 2
      + ((153 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-29713132638150294111358424233158869 : ℝ) / 574218750000000000000000000000 +
      (854913718624880455901918189573 : ℝ) / 23365020751953125000000000 * Real.sqrt 2) +
      ((-3209962885558963272871202152929731 : ℝ) / 61523437500000000000000000000 +
      (4433179856984365579254277986491 : ℝ) / 120162963867187500000000000 * Real.sqrt 2) * s +
      ((-9227471708776095981693157847 : ℝ) / 439453125000000000000000 + (39647309641981334707123793
      : ℝ) / 2670288085937500000000 * Real.sqrt 2) * s ^ 2 + ((-1998093094111677584811901 : ℝ) /
      492187500000000000000 + (22076027751101266573013 : ℝ) / 7690429687500000000 * Real.sqrt 2) *
      s ^ 3 + ((-6223348399558878671 : ℝ) / 16406250000000000 + (12892311982962383 : ℝ) /
      48065185546875 * Real.sqrt 2) * s ^ 4 + ((-123782978514359 : ℝ) / 6562500000000 +
      (1367647983677 : ℝ) / 102539062500 * Real.sqrt 2) * s ^ 5
      + ((-1314162461 : ℝ) / 1640625000 + (1393920181 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_6 s - (53 : ℝ) / 62500 * (s + (43 : ℝ) / 500) * ((s + (2149 : ℝ) / 500)
      ^ 2 + ((437 : ℝ) / 200) ^ 2) * ((s - (2611 : ℝ) / 1000) ^ 2 + ((19 : ℝ) / 20) ^ 2) * ((s +
      (1347 : ℝ) / 500) ^ 2 + ((153 : ℝ) / 1000) ^ 2) = ((-29713132638150294111358424233158869 : ℝ)
      / 574218750000000000000000000000 + (854913718624880455901918189573 : ℝ) /
      23365020751953125000000000 * Real.sqrt 2) + ((-3209962885558963272871202152929731 : ℝ) /
      61523437500000000000000000000 + (4433179856984365579254277986491 : ℝ) /
      120162963867187500000000000 * Real.sqrt 2) * s + ((-9227471708776095981693157847 : ℝ) /
      439453125000000000000000 + (39647309641981334707123793 : ℝ) / 2670288085937500000000 *
      Real.sqrt 2) * s ^ 2 + ((-1998093094111677584811901 : ℝ) / 492187500000000000000 +
      (22076027751101266573013 : ℝ) / 7690429687500000000 * Real.sqrt 2) * s ^ 3 +
      ((-6223348399558878671 : ℝ) / 16406250000000000 + (12892311982962383 : ℝ) / 48065185546875 *
      Real.sqrt 2) * s ^ 4 + ((-123782978514359 : ℝ) / 6562500000000 + (1367647983677 : ℝ) /
      102539062500 * Real.sqrt 2) * s ^ 5
      + ((-1314162461 : ℝ) / 1640625000 + (1393920181 : ℝ) / 2460937500 * Real.sqrt 2) * s ^ 6
      + ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_6
    ring
  linarith

private def uBeta_spPair3_7 (s : ℝ) : ℝ :=
  ((-7729831950794280159599352301619 : ℝ) / 149011611938476562500000000 +
    (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) +
    ((-196362177428696696193169160513 : ℝ) / 3755092620849609375000000 +
    (555407959818867362973662171539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) * s +
    ((-18057450141454136628068471 : ℝ) / 858306884765625000000 + (4256278714274741290759313 : ℝ) /
    286102294921875000000 * Real.sqrt 2) * s ^ 2 + ((-124095042787082626673 : ℝ) / 30517578125000000
    + (3158796212893398860171 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 3 +
    ((-55648974215722189 : ℝ) / 146484375000000 + (59010763418564689 : ℝ) / 219726562500000 *
    Real.sqrt 2) * s ^ 4 + ((-2764312399847 : ℝ) / 146484375000 + (7823007694541 : ℝ) / 585937500000
    * Real.sqrt 2) * s ^ 5
    + ((-93042463 : ℝ) / 117187500 + (99618713 : ℝ) / 175781250 * Real.sqrt 2) * s ^ 6
    + ((-4607 : ℝ) / 328125 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem uBeta_spPair3_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spPair3_7 s := by
  have hc0 : 0 ≤ ((-63322789760624915714838922277547223 : ℝ) / 1220703125000000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1608632313749144585041875131984371 : ℝ) / 30761718750000000000000000000 +
      (555407959818867362973662171539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-73964930990909187093436432091 : ℝ) / 3515625000000000000000000 +
      (4256278714274741290759313 : ℝ) / 286102294921875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-31766834791593353297213 : ℝ) / 7812500000000000000 + (3158796212893398860171
      : ℝ) / 1098632812500000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-356069445121590343 : ℝ) / 937500000000000 + (59010763418564689 : ℝ) /
      219726562500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1382898854659 : ℝ) / 73242187500 + (7823007694541 : ℝ) / 585937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-7513491077 : ℝ) / 9375000000 + (99618713 : ℝ) / 175781250 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (53 : ℝ) / 62500 * (s + (243 : ℝ) / 50000) * ((s + (4323 : ℝ) / 1000) ^ 2 + ((1099
      : ℝ) / 500) ^ 2) * ((s - (1297 : ℝ) / 500) ^ 2 + ((453 : ℝ) / 500) ^ 2) * ((s + (2677 : ℝ) /
      1000) ^ 2 + ((71 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-63322789760624915714838922277547223 : ℝ) / 1220703125000000000000000000000 +
      (8198725757525686727343811240369 : ℝ) / 223517417907714843750000000 * Real.sqrt 2) +
      ((-1608632313749144585041875131984371 : ℝ) / 30761718750000000000000000000 +
      (555407959818867362973662171539 : ℝ) / 15020370483398437500000000 * Real.sqrt 2) * s +
      ((-73964930990909187093436432091 : ℝ) / 3515625000000000000000000 + (4256278714274741290759313
      : ℝ) / 286102294921875000000 * Real.sqrt 2) * s ^ 2 + ((-31766834791593353297213 : ℝ) /
      7812500000000000000 + (3158796212893398860171 : ℝ) / 1098632812500000000 * Real.sqrt 2) *
      s ^ 3 + ((-356069445121590343 : ℝ) / 937500000000000 + (59010763418564689 : ℝ) /
      219726562500000 * Real.sqrt 2) * s ^ 4 + ((-1382898854659 : ℝ) / 73242187500 + (7823007694541
      : ℝ) / 585937500000 * Real.sqrt 2) * s ^ 5
      + ((-7513491077 : ℝ) / 9375000000 + (99618713 : ℝ) / 175781250 * Real.sqrt 2) * s ^ 6
      + ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spPair3_7 s - (53 : ℝ) / 62500 * (s + (243 : ℝ) / 50000) * ((s + (4323 : ℝ) /
      1000) ^ 2 + ((1099 : ℝ) / 500) ^ 2) * ((s - (1297 : ℝ) / 500) ^ 2 + ((453 : ℝ) / 500) ^ 2) *
      ((s + (2677 : ℝ) / 1000) ^ 2 + ((71 : ℝ) / 500) ^ 2) = ((-63322789760624915714838922277547223
      : ℝ) / 1220703125000000000000000000000 + (8198725757525686727343811240369 : ℝ) /
      223517417907714843750000000 * Real.sqrt 2) + ((-1608632313749144585041875131984371 : ℝ) /
      30761718750000000000000000000 + (555407959818867362973662171539 : ℝ) /
      15020370483398437500000000 * Real.sqrt 2) * s + ((-73964930990909187093436432091 : ℝ) /
      3515625000000000000000000 + (4256278714274741290759313 : ℝ) / 286102294921875000000 *
      Real.sqrt 2) * s ^ 2 + ((-31766834791593353297213 : ℝ) / 7812500000000000000 +
      (3158796212893398860171 : ℝ) / 1098632812500000000 * Real.sqrt 2) * s ^ 3 +
      ((-356069445121590343 : ℝ) / 937500000000000 + (59010763418564689 : ℝ) / 219726562500000 *
      Real.sqrt 2) * s ^ 4 + ((-1382898854659 : ℝ) / 73242187500 + (7823007694541 : ℝ) /
      585937500000 * Real.sqrt 2) * s ^ 5
      + ((-7513491077 : ℝ) / 9375000000 + (99618713 : ℝ) / 175781250 * Real.sqrt 2) * s ^ 6
      + ((-19541 : ℝ) / 1312500 + (4607 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spPair3_7
    ring
  linarith

private theorem u_spPair3_bern (v s : ℝ) :
    uSpPairB 3 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spPair3_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spPair3_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spPair3_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spPair3_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spPair3_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spPair3_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spPair3_6 s
      + v ^ 7 * uBeta_spPair3_7 s
      := by
  unfold uSpPairB bernB0 bernB1 bernB2 bernB3 uPair_c0 uPair_c1 uPair_c2 uPair_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spPair3_0 uBeta_spPair3_1
    uBeta_spPair3_2 uBeta_spPair3_3 uBeta_spPair3_4 uBeta_spPair3_5 uBeta_spPair3_6 uBeta_spPair3_7
  ring

private theorem u_spPair3_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpPairB 3 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spPair3_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spPair3_0_nonneg hs) (uBeta_spPair3_1_nonneg hs) (uBeta_spPair3_2_nonneg hs)
    (uBeta_spPair3_3_nonneg hs) (uBeta_spPair3_4_nonneg hs) (uBeta_spPair3_5_nonneg hs)
    (uBeta_spPair3_6_nonneg hs) (uBeta_spPair3_7_nonneg hs)

/-! ### Test polynomial `spTail0` -/

private def uBeta_spTail0_0 (s : ℝ) : ℝ :=
  ((-13845485659 : ℝ) / 9600000 + (8437489159 : ℝ) / 7680000 * Real.sqrt 2)
    + ((-27806567389 : ℝ) / 14400000 + (1108535736739 : ℝ) / 806400000 * Real.sqrt 2) * s
    + ((-162509607389 : ℝ) / 144000000 + (2188221469 : ℝ) / 2880000 * Real.sqrt 2) * s ^ 2
    + ((-389773 : ℝ) / 1125 + (379788647 : ℝ) / 1600000 * Real.sqrt 2) * s ^ 3
    + ((-2572541 : ℝ) / 45000 + (1624939 : ℝ) / 36000 * Real.sqrt 2) * s ^ 4
    + ((-119533 : ℝ) / 25000 + (4708339 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
    + ((-119533 : ℝ) / 750000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_0 s := by
  have hc0 : 0 ≤ ((-90658142656603948112419 : ℝ) / 58593750000000000000 + (8437489159 : ℝ) / 7680000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-273179653406173616096953 : ℝ) / 140625000000000000000 + (1108535736739 : ℝ) /
      806400000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-604035454047832481243 : ℝ) / 562500000000000000 + (2188221469 : ℝ) / 2880000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-754975835251848731 : ℝ) / 2250000000000000 + (379788647 : ℝ) / 1600000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-573910803399373 : ℝ) / 9000000000000 + (1624939 : ℝ) / 36000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-7349489643 : ℝ) / 1000000000 + (4708339 : ℝ) / 900000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-283661 : ℝ) / 600000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (233 : ℝ) / 40) * (s + (901 : ℝ) / 250) * (s + (228 : ℝ) /
      125) * ((s + (2041 : ℝ) / 250) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s - (1737 : ℝ) / 1000) ^ 2 +
      ((131 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-90658142656603948112419 : ℝ) / 58593750000000000000 + (8437489159 : ℝ) /
      7680000 * Real.sqrt 2) + ((-273179653406173616096953 : ℝ) / 140625000000000000000 +
      (1108535736739 : ℝ) / 806400000 * Real.sqrt 2) * s + ((-604035454047832481243 : ℝ) /
      562500000000000000 + (2188221469 : ℝ) / 2880000 * Real.sqrt 2) * s ^ 2 + ((-754975835251848731
      : ℝ) / 2250000000000000 + (379788647 : ℝ) / 1600000 * Real.sqrt 2) * s ^ 3
      + ((-573910803399373 : ℝ) / 9000000000000 + (1624939 : ℝ) / 36000 * Real.sqrt 2) * s ^ 4
      + ((-7349489643 : ℝ) / 1000000000 + (4708339 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
      + ((-283661 : ℝ) / 600000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_0 s - (13 : ℝ) / 1000 * (s + (233 : ℝ) / 40) * (s + (901 : ℝ) / 250) *
      (s + (228 : ℝ) / 125) * ((s + (2041 : ℝ) / 250) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s - (1737
      : ℝ) / 1000) ^ 2 + ((131 : ℝ) / 500) ^ 2) = ((-90658142656603948112419 : ℝ) /
      58593750000000000000 + (8437489159 : ℝ) / 7680000 * Real.sqrt 2) + ((-273179653406173616096953
      : ℝ) / 140625000000000000000 + (1108535736739 : ℝ) / 806400000 * Real.sqrt 2) * s +
      ((-604035454047832481243 : ℝ) / 562500000000000000 + (2188221469 : ℝ) / 2880000 * Real.sqrt 2)
      * s ^ 2 + ((-754975835251848731 : ℝ) / 2250000000000000 + (379788647 : ℝ) / 1600000 *
      Real.sqrt 2) * s ^ 3
      + ((-573910803399373 : ℝ) / 9000000000000 + (1624939 : ℝ) / 36000 * Real.sqrt 2) * s ^ 4
      + ((-7349489643 : ℝ) / 1000000000 + (4708339 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
      + ((-283661 : ℝ) / 600000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_0
    ring
  linarith

private def uBeta_spTail0_1 (s : ℝ) : ℝ :=
  ((-42512566555721 : ℝ) / 29400000000 + (1233379947577 : ℝ) / 1120000000 * Real.sqrt 2)
    + ((-967663034367 : ℝ) / 500000000 + (7715875891217 : ℝ) / 5600000000 * Real.sqrt 2) * s +
    ((-39573074370569 : ℝ) / 35000000000 + (9592381437637 : ℝ) / 12600000000 * Real.sqrt 2) * s ^ 2
    + ((-2602734229 : ℝ) / 7500000 + (14975354938679 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3
    + ((-20038562641 : ℝ) / 350000000 + (71146854223 : ℝ) / 1575000000 * Real.sqrt 2) * s ^ 4
    + ((-261853427 : ℝ) / 54687500 + (206045604223 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
    + ((-261853427 : ℝ) / 1640625000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_1 s := by
  have hc0 : 0 ≤ ((-445280290826260540811903 : ℝ) / 287109375000000000000 + (1233379947577 : ℝ) /
      1120000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-6084646288324505223859 : ℝ) / 3125000000000000000 + (7715875891217 : ℝ) /
      5600000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1883005584875029520869 : ℝ) / 1750000000000000000 + (9592381437637 : ℝ) /
      12600000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-504074352717752213 : ℝ) / 1500000000000000 + (14975354938679 : ℝ) / 63000000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-11169685982907 : ℝ) / 175000000000 + (71146854223 : ℝ) / 1575000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-51468799101 : ℝ) / 7000000000 + (206045604223 : ℝ) / 39375000000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3102933083 : ℝ) / 6562500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (728 : ℝ) / 125) * (s + (18 : ℝ) / 5) * (s + (911 : ℝ) / 500)
      * ((s + (8163 : ℝ) / 1000) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s - (1739 : ℝ) / 1000) ^ 2 + ((259
      : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-445280290826260540811903 : ℝ) / 287109375000000000000 + (1233379947577 : ℝ) /
      1120000000 * Real.sqrt 2) + ((-6084646288324505223859 : ℝ) / 3125000000000000000 +
      (7715875891217 : ℝ) / 5600000000 * Real.sqrt 2) * s + ((-1883005584875029520869 : ℝ) /
      1750000000000000000 + (9592381437637 : ℝ) / 12600000000 * Real.sqrt 2) * s ^ 2 +
      ((-504074352717752213 : ℝ) / 1500000000000000 + (14975354938679 : ℝ) / 63000000000 *
      Real.sqrt 2) * s ^ 3 + ((-11169685982907 : ℝ) / 175000000000 + (71146854223 : ℝ) / 1575000000
      * Real.sqrt 2) * s ^ 4
      + ((-51468799101 : ℝ) / 7000000000 + (206045604223 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-3102933083 : ℝ) / 6562500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_1 s - (13 : ℝ) / 1000 * (s + (728 : ℝ) / 125) * (s + (18 : ℝ) / 5) * (s
      + (911 : ℝ) / 500) * ((s + (8163 : ℝ) / 1000) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s - (1739 : ℝ)
      / 1000) ^ 2 + ((259 : ℝ) / 1000) ^ 2) = ((-445280290826260540811903 : ℝ) /
      287109375000000000000 + (1233379947577 : ℝ) / 1120000000 * Real.sqrt 2) +
      ((-6084646288324505223859 : ℝ) / 3125000000000000000 + (7715875891217 : ℝ) / 5600000000 *
      Real.sqrt 2) * s + ((-1883005584875029520869 : ℝ) / 1750000000000000000 + (9592381437637 : ℝ)
      / 12600000000 * Real.sqrt 2) * s ^ 2 + ((-504074352717752213 : ℝ) / 1500000000000000 +
      (14975354938679 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3 + ((-11169685982907 : ℝ) /
      175000000000 + (71146854223 : ℝ) / 1575000000 * Real.sqrt 2) * s ^ 4
      + ((-51468799101 : ℝ) / 7000000000 + (206045604223 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-3102933083 : ℝ) / 6562500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_1
    ring
  linarith

private def uBeta_spTail0_2 (s : ℝ) : ℝ :=
  ((-11987895128899964011 : ℝ) / 8268750000000000 + (1043128844873163313 : ℝ) / 945000000000000 *
    Real.sqrt 2) + ((-3054949068602623 : ℝ) / 1575000000000 + (932178637339856759 : ℝ) /
    675000000000000 * Real.sqrt 2) * s + ((-17841330736670783 : ℝ) / 15750000000000 +
    (6007085144011957 : ℝ) / 7875000000000 * Real.sqrt 2) * s ^ 2 + ((-85541705187713 : ℝ) /
    246093750000 + (28118581822807157 : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3 +
    ((-282213017562713 : ℝ) / 4921875000000 + (22250857299247 : ℝ) / 492187500000 * Real.sqrt 2) *
    s ^ 4
    + ((-524456833 : ℝ) / 109375000 + (64406716674247 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
    + ((-524456833 : ℝ) / 3281250000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_2 s := by
  have hc0 : 0 ≤ ((-10283949196862938460851776599 : ℝ) / 6615000000000000000000000 +
      (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-30738846844043922819025327 : ℝ) / 15750000000000000000000 + (932178637339856759
      : ℝ) / 675000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-33962515891338151088473 : ℝ) / 31500000000000000000 + (6007085144011957 : ℝ) /
      7875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-21201418986186722081 : ℝ) / 63000000000000000 + (28118581822807157 : ℝ) /
      118125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-10060494470554741 : ℝ) / 157500000000000 + (22250857299247 : ℝ) / 492187500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-80440259 : ℝ) / 10937500 + (64406716674247 : ℝ) / 12304687500000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-387862177 : ℝ) / 820312500 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (2911 : ℝ) / 500) * (s + (3597 : ℝ) / 1000) * (s + (1819 : ℝ)
      / 1000) * ((s + (8161 : ℝ) / 1000) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s - (871 : ℝ) / 500) ^ 2 +
      ((32 : ℝ) / 125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-10283949196862938460851776599 : ℝ) / 6615000000000000000000000 +
      (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) + ((-30738846844043922819025327
      : ℝ) / 15750000000000000000000 + (932178637339856759 : ℝ) / 675000000000000 * Real.sqrt 2) * s
      + ((-33962515891338151088473 : ℝ) / 31500000000000000000 + (6007085144011957 : ℝ) /
      7875000000000 * Real.sqrt 2) * s ^ 2 + ((-21201418986186722081 : ℝ) / 63000000000000000 +
      (28118581822807157 : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3 + ((-10060494470554741 : ℝ) /
      157500000000000 + (22250857299247 : ℝ) / 492187500000 * Real.sqrt 2) * s ^ 4
      + ((-80440259 : ℝ) / 10937500 + (64406716674247 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-387862177 : ℝ) / 820312500 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_2 s - (13 : ℝ) / 1000 * (s + (2911 : ℝ) / 500) * (s + (3597 : ℝ) /
      1000) * (s + (1819 : ℝ) / 1000) * ((s + (8161 : ℝ) / 1000) ^ 2 + ((163 : ℝ) / 125) ^ 2) * ((s
      - (871 : ℝ) / 500) ^ 2 + ((32 : ℝ) / 125) ^ 2) = ((-10283949196862938460851776599 : ℝ) /
      6615000000000000000000000 + (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) +
      ((-30738846844043922819025327 : ℝ) / 15750000000000000000000 + (932178637339856759 : ℝ) /
      675000000000000 * Real.sqrt 2) * s + ((-33962515891338151088473 : ℝ) / 31500000000000000000 +
      (6007085144011957 : ℝ) / 7875000000000 * Real.sqrt 2) * s ^ 2 + ((-21201418986186722081 : ℝ) /
      63000000000000000 + (28118581822807157 : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-10060494470554741 : ℝ) / 157500000000000 + (22250857299247 : ℝ) / 492187500000 *
      Real.sqrt 2) * s ^ 4
      + ((-80440259 : ℝ) / 10937500 + (64406716674247 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-387862177 : ℝ) / 820312500 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_2
    ring
  linarith

private def uBeta_spTail0_3 (s : ℝ) : ℝ :=
  ((-347778178944511495769 : ℝ) / 239257812500000000 + (7779763628235171673 : ℝ) / 7031250000000000
    * Real.sqrt 2) + ((-11960058180155058161 : ℝ) / 6152343750000000 + (340638915077529460211 : ℝ) /
    246093750000000000 * Real.sqrt 2) * s + ((-69823555874109589561 : ℝ) / 61523437500000000 +
    (3761848958939999551 : ℝ) / 4921875000000000 * Real.sqrt 2) * s ^ 2 + ((-535508181594772657 : ℝ)
    / 1538085937500000 + (5866345346081166517 : ℝ) / 24609375000000000 * Real.sqrt 2) * s ^ 3 +
    ((-252351663888538951 : ℝ) / 4394531250000000 + (44536717908607 : ℝ) / 984375000000 *
    Real.sqrt 2) * s ^ 4
    + ((-131301703 : ℝ) / 27343750 + (128848436658607 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-131301703 : ℝ) / 820312500 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_3 s := by
  have hc0 : 0 ≤ ((-3818143783707765959037632161 : ℝ) / 2450000000000000000000000 +
      (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-30810913099900101968138267 : ℝ) / 15750000000000000000000 +
      (340638915077529460211 : ℝ) / 246093750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-17015385247502102411707 : ℝ) / 15750000000000000000 + (3761848958939999551 : ℝ)
      / 4921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-66349621438911951521 : ℝ) / 196875000000000000 + (5866345346081166517 : ℝ) /
      24609375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-8989730560958949557 : ℝ) / 140625000000000000 + (44536717908607 : ℝ) /
      984375000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-51496343301 : ℝ) / 7000000000 + (128848436658607 : ℝ) / 24609375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-6205894123 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (5821 : ℝ) / 1000) * (s + (3593 : ℝ) / 1000) * (s + (1817
      : ℝ) / 1000) * ((s + (8159 : ℝ) / 1000) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) * ((s - (349 : ℝ) /
      200) ^ 2 + ((253 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3818143783707765959037632161 : ℝ) / 2450000000000000000000000 +
      (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) + ((-30810913099900101968138267
      : ℝ) / 15750000000000000000000 + (340638915077529460211 : ℝ) / 246093750000000000 *
      Real.sqrt 2) * s + ((-17015385247502102411707 : ℝ) / 15750000000000000000 +
      (3761848958939999551 : ℝ) / 4921875000000000 * Real.sqrt 2) * s ^ 2 + ((-66349621438911951521
      : ℝ) / 196875000000000000 + (5866345346081166517 : ℝ) / 24609375000000000 * Real.sqrt 2) *
      s ^ 3 + ((-8989730560958949557 : ℝ) / 140625000000000000 + (44536717908607 : ℝ) / 984375000000
      * Real.sqrt 2) * s ^ 4 + ((-51496343301 : ℝ) / 7000000000 + (128848436658607 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-6205894123 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_3 s - (13 : ℝ) / 1000 * (s + (5821 : ℝ) / 1000) * (s + (3593 : ℝ) /
      1000) * (s + (1817 : ℝ) / 1000) * ((s + (8159 : ℝ) / 1000) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) *
      ((s - (349 : ℝ) / 200) ^ 2 + ((253 : ℝ) / 1000) ^ 2) = ((-3818143783707765959037632161 : ℝ) /
      2450000000000000000000000 + (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) +
      ((-30810913099900101968138267 : ℝ) / 15750000000000000000000 + (340638915077529460211 : ℝ) /
      246093750000000000 * Real.sqrt 2) * s + ((-17015385247502102411707 : ℝ) / 15750000000000000000
      + (3761848958939999551 : ℝ) / 4921875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-66349621438911951521 : ℝ) / 196875000000000000 + (5866345346081166517 : ℝ) /
      24609375000000000 * Real.sqrt 2) * s ^ 3 + ((-8989730560958949557 : ℝ) / 140625000000000000 +
      (44536717908607 : ℝ) / 984375000000 * Real.sqrt 2) * s ^ 4 + ((-51496343301 : ℝ) / 7000000000
      + (128848436658607 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-6205894123 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_3
    ring
  linarith

private def uBeta_spTail0_4 (s : ℝ) : ℝ :=
  ((-523030202120058670728479 : ℝ) / 358886718750000000000 + (136468555550965885484743 : ℝ) /
    123046875000000000000 * Real.sqrt 2) + ((-29966954001245378448691 : ℝ) / 15380859375000000000 +
    (853557351627711840025943 : ℝ) / 615234375000000000000 * Real.sqrt 2) * s +
    ((-174886546425078192448691 : ℝ) / 153808593750000000000 + (11779019507986219659059 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-134095357657228907 : ℝ) / 384521484375000 +
    (18358345080638114886353 : ℝ) / 76904296875000000000 * Real.sqrt 2) * s ^ 3 +
    ((-442273164883791407 : ℝ) / 7690429687500000 + (3183699558551 : ℝ) / 70312500000 * Real.sqrt 2)
    * s ^ 4
    + ((-525956791 : ℝ) / 109375000 + (9205965183551 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
    + ((-525956791 : ℝ) / 3281250000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_4 s := by
  have hc0 : 0 ≤ ((-4592999853819005574918754813 : ℝ) / 2940000000000000000000000 +
      (136468555550965885484743 : ℝ) / 123046875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-123531010707129202098946111 : ℝ) / 63000000000000000000000 +
      (853557351627711840025943 : ℝ) / 615234375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-166495367567725079604941 : ℝ) / 153808593750000000000 + (11779019507986219659059
      : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-531556923505163022497 : ℝ) / 1575000000000000000 + (18358345080638114886353 : ℝ)
      / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-31490192836765540673 : ℝ) / 492187500000000000 + (3183699558551 : ℝ) /
      70312500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-51514230421 : ℝ) / 7000000000 + (9205965183551 : ℝ) / 1757812500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-775791833 : ℝ) / 1640625000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (5819 : ℝ) / 1000) * (s + (359 : ℝ) / 100) * (s + (363 : ℝ) /
      200) * ((s + (4079 : ℝ) / 500) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) * ((s - (437 : ℝ) / 250) ^ 2 +
      ((249 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-4592999853819005574918754813 : ℝ) / 2940000000000000000000000 +
      (136468555550965885484743 : ℝ) / 123046875000000000000 * Real.sqrt 2) +
      ((-123531010707129202098946111 : ℝ) / 63000000000000000000000 + (853557351627711840025943 : ℝ)
      / 615234375000000000000 * Real.sqrt 2) * s + ((-166495367567725079604941 : ℝ) /
      153808593750000000000 + (11779019507986219659059 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
      s ^ 2 + ((-531556923505163022497 : ℝ) / 1575000000000000000 + (18358345080638114886353 : ℝ) /
      76904296875000000000 * Real.sqrt 2) * s ^ 3 + ((-31490192836765540673 : ℝ) /
      492187500000000000 + (3183699558551 : ℝ) / 70312500000 * Real.sqrt 2) * s ^ 4 + ((-51514230421
      : ℝ) / 7000000000 + (9205965183551 : ℝ) / 1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-775791833 : ℝ) / 1640625000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_4 s - (13 : ℝ) / 1000 * (s + (5819 : ℝ) / 1000) * (s + (359 : ℝ) / 100)
      * (s + (363 : ℝ) / 200) * ((s + (4079 : ℝ) / 500) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) * ((s - (437
      : ℝ) / 250) ^ 2 + ((249 : ℝ) / 1000) ^ 2) = ((-4592999853819005574918754813 : ℝ) /
      2940000000000000000000000 + (136468555550965885484743 : ℝ) / 123046875000000000000 *
      Real.sqrt 2) + ((-123531010707129202098946111 : ℝ) / 63000000000000000000000 +
      (853557351627711840025943 : ℝ) / 615234375000000000000 * Real.sqrt 2) * s +
      ((-166495367567725079604941 : ℝ) / 153808593750000000000 + (11779019507986219659059 : ℝ) /
      15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-531556923505163022497 : ℝ) /
      1575000000000000000 + (18358345080638114886353 : ℝ) / 76904296875000000000 * Real.sqrt 2) *
      s ^ 3 + ((-31490192836765540673 : ℝ) / 492187500000000000 + (3183699558551 : ℝ) / 70312500000
      * Real.sqrt 2) * s ^ 4 + ((-51514230421 : ℝ) / 7000000000 + (9205965183551 : ℝ) /
      1757812500000 * Real.sqrt 2) * s ^ 5
      + ((-775791833 : ℝ) / 1640625000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_4
    ring
  linarith

private def uBeta_spTail0_5 (s : ℝ) : ℝ :=
  ((-58994635807682522453025391 : ℝ) / 40374755859375000000000 + (128242637397630690846616709 : ℝ) /
    115356445312500000000000 * Real.sqrt 2) + ((-375423914838767844092783 : ℝ) /
    192260742187500000000 + (802052049290977739477241709 : ℝ) / 576782226562500000000000 *
    Real.sqrt 2) * s + ((-730061322958153750114261 : ℝ) / 640869140625000000000 +
    (2360462548517792777809 : ℝ) / 3076171875000000000 * Real.sqrt 2) * s ^ 2 +
    ((-107451081416642189 : ℝ) / 307617187500000 + (11030649605334980277809 : ℝ) /
    46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-354344879854142189 : ℝ) / 6152343750000000 +
    (8921388466363 : ℝ) / 196875000000 * Real.sqrt 2) * s ^ 4
    + ((-52670677 : ℝ) / 10937500 + (25783732216363 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-52670677 : ℝ) / 328125000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_5 s := by
  have hc0 : 0 ≤ ((-129488359648191812841405163403 : ℝ) / 82687500000000000000000000 +
      (128242637397630690846616709 : ℝ) / 115356445312500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-773888551757404215095607559 : ℝ) / 393750000000000000000000 +
      (802052049290977739477241709 : ℝ) / 576782226562500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-44488593670281980515234579 : ℝ) / 41015625000000000000000 +
      (2360462548517792777809 : ℝ) / 3076171875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-106463401876215351251 : ℝ) / 315000000000000000 + (11030649605334980277809 : ℝ)
      / 46142578125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-6302884864776434399 : ℝ) / 98437500000000000 + (8921388466363 : ℝ) /
      196875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-25763534567 : ℝ) / 3500000000 + (25783732216363 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-620626333 : ℝ) / 1312500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (2909 : ℝ) / 500) * (s + (1793 : ℝ) / 500) * (s + (453 : ℝ) /
      250) * ((s + (2039 : ℝ) / 250) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) * ((s - (1751 : ℝ) / 1000) ^ 2 +
      ((123 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-129488359648191812841405163403 : ℝ) / 82687500000000000000000000 +
      (128242637397630690846616709 : ℝ) / 115356445312500000000000 * Real.sqrt 2) +
      ((-773888551757404215095607559 : ℝ) / 393750000000000000000000 + (802052049290977739477241709
      : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s + ((-44488593670281980515234579 : ℝ) /
      41015625000000000000000 + (2360462548517792777809 : ℝ) / 3076171875000000000 * Real.sqrt 2) *
      s ^ 2 + ((-106463401876215351251 : ℝ) / 315000000000000000 + (11030649605334980277809 : ℝ) /
      46142578125000000000 * Real.sqrt 2) * s ^ 3 + ((-6302884864776434399 : ℝ) / 98437500000000000
      + (8921388466363 : ℝ) / 196875000000 * Real.sqrt 2) * s ^ 4 + ((-25763534567 : ℝ) / 3500000000
      + (25783732216363 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-620626333 : ℝ) / 1312500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_5 s - (13 : ℝ) / 1000 * (s + (2909 : ℝ) / 500) * (s + (1793 : ℝ) / 500)
      * (s + (453 : ℝ) / 250) * ((s + (2039 : ℝ) / 250) ^ 2 + ((1303 : ℝ) / 1000) ^ 2) * ((s - (1751
      : ℝ) / 1000) ^ 2 + ((123 : ℝ) / 500) ^ 2) = ((-129488359648191812841405163403 : ℝ) /
      82687500000000000000000000 + (128242637397630690846616709 : ℝ) / 115356445312500000000000 *
      Real.sqrt 2) + ((-773888551757404215095607559 : ℝ) / 393750000000000000000000 +
      (802052049290977739477241709 : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s +
      ((-44488593670281980515234579 : ℝ) / 41015625000000000000000 + (2360462548517792777809 : ℝ) /
      3076171875000000000 * Real.sqrt 2) * s ^ 2 + ((-106463401876215351251 : ℝ) /
      315000000000000000 + (11030649605334980277809 : ℝ) / 46142578125000000000 * Real.sqrt 2) *
      s ^ 3 + ((-6302884864776434399 : ℝ) / 98437500000000000 + (8921388466363 : ℝ) / 196875000000 *
      Real.sqrt 2) * s ^ 4 + ((-25763534567 : ℝ) / 3500000000 + (25783732216363 : ℝ) / 4921875000000
      * Real.sqrt 2) * s ^ 5
      + ((-620626333 : ℝ) / 1312500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_5
    ring
  linarith

private def uBeta_spTail0_6 (s : ℝ) : ℝ :=
  ((-205377720152676256843055571763 : ℝ) / 140190124511718750000000000 +
    (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) +
    ((-11944850612913851531417 : ℝ) / 6103515625000000000 + (15950368257928453817582066119 : ℝ) /
    11444091796875000000000000 * Real.sqrt 2) * s + ((-487620568764680835719919 : ℝ) /
    427246093750000000000 + (2365131547516263952177 : ℝ) / 3076171875000000000 * Real.sqrt 2) *
    s ^ 2 + ((-17937670450507813 : ℝ) / 51269531250000 + (3682108400725212984059 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-2816439474577753 : ℝ) / 48828125000000 +
    (4464216344491 : ℝ) / 98437500000 * Real.sqrt 2) * s ^ 4
    + ((-527456749 : ℝ) / 109375000 + (12895388219491 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
    + ((-527456749 : ℝ) / 3281250000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_6 s := by
  have hc0 : 0 ≤ ((-28169448375980761015143376857539 : ℝ) / 17944335937500000000000000000 +
      (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-3078180054372599569867127 : ℝ) / 1562500000000000000000 +
      (15950368257928453817582066119 : ℝ) / 11444091796875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-7429637670289901406440579 : ℝ) / 6835937500000000000000 +
      (2365131547516263952177 : ℝ) / 3076171875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-17769484488284620297 : ℝ) / 52500000000000000 + (3682108400725212984059 : ℝ) /
      15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-200252552603216817 : ℝ) / 3125000000000000 + (4464216344491 : ℝ) / 98437500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-10308384117 : ℝ) / 1400000000 + (12895388219491 : ℝ) / 2460937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-6206362621 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (727 : ℝ) / 125) * (s + (3583 : ℝ) / 1000) * (s + (181 : ℝ) /
      100) * ((s + (4077 : ℝ) / 500) ^ 2 + ((651 : ℝ) / 500) ^ 2) * ((s - (877 : ℝ) / 500) ^ 2 +
      ((243 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-28169448375980761015143376857539 : ℝ) / 17944335937500000000000000000 +
      (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) +
      ((-3078180054372599569867127 : ℝ) / 1562500000000000000000 + (15950368257928453817582066119
      : ℝ) / 11444091796875000000000000 * Real.sqrt 2) * s + ((-7429637670289901406440579 : ℝ) /
      6835937500000000000000 + (2365131547516263952177 : ℝ) / 3076171875000000000 * Real.sqrt 2) *
      s ^ 2 + ((-17769484488284620297 : ℝ) / 52500000000000000 + (3682108400725212984059 : ℝ) /
      15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-200252552603216817 : ℝ) / 3125000000000000 +
      (4464216344491 : ℝ) / 98437500000 * Real.sqrt 2) * s ^ 4 + ((-10308384117 : ℝ) / 1400000000 +
      (12895388219491 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-6206362621 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_6 s - (13 : ℝ) / 1000 * (s + (727 : ℝ) / 125) * (s + (3583 : ℝ) / 1000)
      * (s + (181 : ℝ) / 100) * ((s + (4077 : ℝ) / 500) ^ 2 + ((651 : ℝ) / 500) ^ 2) * ((s - (877
      : ℝ) / 500) ^ 2 + ((243 : ℝ) / 1000) ^ 2) = ((-28169448375980761015143376857539 : ℝ) /
      17944335937500000000000000000 + (17853728980899441291043212833 : ℝ) /
      16021728515625000000000000 * Real.sqrt 2) + ((-3078180054372599569867127 : ℝ) /
      1562500000000000000000 + (15950368257928453817582066119 : ℝ) / 11444091796875000000000000 *
      Real.sqrt 2) * s + ((-7429637670289901406440579 : ℝ) / 6835937500000000000000 +
      (2365131547516263952177 : ℝ) / 3076171875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-17769484488284620297 : ℝ) / 52500000000000000 + (3682108400725212984059 : ℝ) /
      15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-200252552603216817 : ℝ) / 3125000000000000 +
      (4464216344491 : ℝ) / 98437500000 * Real.sqrt 2) * s ^ 4 + ((-10308384117 : ℝ) / 1400000000 +
      (12895388219491 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-6206362621 : ℝ) / 13125000000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_6
    ring
  linarith

private def uBeta_spTail0_7 (s : ℝ) : ℝ :=
  ((-1313229477301755856033905346373 : ℝ) / 894069671630859375000000000 +
    (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) +
    ((-6733992323726476184153 : ℝ) / 3433227539062500000 + (41966122734087631196912785171 : ℝ) /
    30040740966796875000000000 * Real.sqrt 2) * s + ((-39257279012628456652903 : ℝ) /
    34332275390625000000 + (338544415152571915309 : ℝ) / 439453125000000000 * Real.sqrt 2) * s ^ 2 +
    ((-15400158642358907 : ℝ) / 43945312500000 + (58529279610477200567 : ℝ) / 244140625000000000 *
    Real.sqrt 2) * s ^ 3 + ((-50771144892358907 : ℝ) / 878906250000000 + (6382493879857 : ℝ) /
    140625000000 * Real.sqrt 2) * s ^ 4
    + ((-9432263 : ℝ) / 1953125 + (18427025129857 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-9432263 : ℝ) / 58593750 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
    + (1713 : ℝ) / 175000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail0_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail0_7 s := by
  have hc0 : 0 ≤ ((-720300780000424899678327847889851 : ℝ) / 457763671875000000000000000000 +
      (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-111068676538085758456931777 : ℝ) / 56250000000000000000000 +
      (41966122734087631196912785171 : ℝ) / 30040740966796875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-19143315134314310849551961 : ℝ) / 17578125000000000000000 +
      (338544415152571915309 : ℝ) / 439453125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-15253894801424841533 : ℝ) / 45000000000000000 + (58529279610477200567 : ℝ) /
      244140625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-901945246273758137 : ℝ) / 14062500000000000 + (6382493879857 : ℝ) / 140625000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-147318493 : ℝ) / 20000000 + (18427025129857 : ℝ) / 3515625000000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-443343083 : ℝ) / 937500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (13 : ℝ) / 1000 * (s + (1163 : ℝ) / 200) * (s + (3579 : ℝ) / 1000) * (s + (226 : ℝ)
      / 125) * ((s + (1019 : ℝ) / 125) ^ 2 + ((651 : ℝ) / 500) ^ 2) * ((s - (439 : ℝ) / 250) ^ 2 +
      ((239 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-720300780000424899678327847889851 : ℝ) / 457763671875000000000000000000 +
      (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) +
      ((-111068676538085758456931777 : ℝ) / 56250000000000000000000 + (41966122734087631196912785171
      : ℝ) / 30040740966796875000000000 * Real.sqrt 2) * s + ((-19143315134314310849551961 : ℝ) /
      17578125000000000000000 + (338544415152571915309 : ℝ) / 439453125000000000 * Real.sqrt 2) *
      s ^ 2 + ((-15253894801424841533 : ℝ) / 45000000000000000 + (58529279610477200567 : ℝ) /
      244140625000000000 * Real.sqrt 2) * s ^ 3 + ((-901945246273758137 : ℝ) / 14062500000000000 +
      (6382493879857 : ℝ) / 140625000000 * Real.sqrt 2) * s ^ 4
      + ((-147318493 : ℝ) / 20000000 + (18427025129857 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-443343083 : ℝ) / 937500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail0_7 s - (13 : ℝ) / 1000 * (s + (1163 : ℝ) / 200) * (s + (3579 : ℝ) /
      1000) * (s + (226 : ℝ) / 125) * ((s + (1019 : ℝ) / 125) ^ 2 + ((651 : ℝ) / 500) ^ 2) * ((s -
      (439 : ℝ) / 250) ^ 2 + ((239 : ℝ) / 1000) ^ 2) = ((-720300780000424899678327847889851 : ℝ) /
      457763671875000000000000000000 + (319573180975021892370660901 : ℝ) / 286102294921875000000000
      * Real.sqrt 2) + ((-111068676538085758456931777 : ℝ) / 56250000000000000000000 +
      (41966122734087631196912785171 : ℝ) / 30040740966796875000000000 * Real.sqrt 2) * s +
      ((-19143315134314310849551961 : ℝ) / 17578125000000000000000 + (338544415152571915309 : ℝ) /
      439453125000000000 * Real.sqrt 2) * s ^ 2 + ((-15253894801424841533 : ℝ) / 45000000000000000 +
      (58529279610477200567 : ℝ) / 244140625000000000 * Real.sqrt 2) * s ^ 3 + ((-901945246273758137
      : ℝ) / 14062500000000000 + (6382493879857 : ℝ) / 140625000000 * Real.sqrt 2) * s ^ 4
      + ((-147318493 : ℝ) / 20000000 + (18427025129857 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-443343083 : ℝ) / 937500000 + (1713 : ℝ) / 5000 * Real.sqrt 2) * s ^ 6
      + ((-13 : ℝ) / 1000 + (1713 : ℝ) / 175000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail0_7
    ring
  linarith

private theorem u_spTail0_bern (v s : ℝ) :
    uSpTailB 0 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spTail0_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spTail0_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spTail0_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spTail0_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spTail0_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spTail0_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spTail0_6 s
      + v ^ 7 * uBeta_spTail0_7 s
      := by
  unfold uSpTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spTail0_0 uBeta_spTail0_1
    uBeta_spTail0_2 uBeta_spTail0_3 uBeta_spTail0_4 uBeta_spTail0_5 uBeta_spTail0_6 uBeta_spTail0_7
  ring

private theorem u_spTail0_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpTailB 0 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spTail0_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spTail0_0_nonneg hs) (uBeta_spTail0_1_nonneg hs) (uBeta_spTail0_2_nonneg hs)
    (uBeta_spTail0_3_nonneg hs) (uBeta_spTail0_4_nonneg hs) (uBeta_spTail0_5_nonneg hs)
    (uBeta_spTail0_6_nonneg hs) (uBeta_spTail0_7_nonneg hs)

/-! ### Test polynomial `spTail1` -/

private def uBeta_spTail1_0 (s : ℝ) : ℝ :=
  ((-13845485659 : ℝ) / 3200000 + (8437489159 : ℝ) / 2560000 * Real.sqrt 2)
    + ((-25741341629 : ℝ) / 4800000 + (1028692617187 : ℝ) / 268800000 * Real.sqrt 2) * s
    + ((-404815299367 : ℝ) / 144000000 + (137525254729 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2
    + ((-674901179 : ℝ) / 900000 + (37130673451 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3
    + ((-185546597 : ℝ) / 1800000 + (17834767 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
    + ((-169431 : ℝ) / 25000 + (3026597 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
    + ((-40713 : ℝ) / 250000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_0 s := by
  have hc0 : 0 ≤ ((-9100792208325807139307761 : ℝ) / 1953125000000000000000 + (8437489159 : ℝ) /
      2560000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-10147385369868080806358831 : ℝ) / 1875000000000000000000 + (1028692617187 : ℝ) /
      268800000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-607759570480881553164823 : ℝ) / 225000000000000000000 + (137525254729 : ℝ) /
      72000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-164055939010056557309 : ℝ) / 225000000000000000 + (37130673451 : ℝ) / 72000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-100864012309627273 : ℝ) / 900000000000000 + (17834767 : ℝ) / 225000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-190108524303 : ℝ) / 20000000000 + (3026597 : ℝ) / 450000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-38710603 : ℝ) / 100000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (473 : ℝ) / 100000 * (s + (15411 : ℝ) / 500) * (s + (1063 : ℝ) / 125) * (s + (168
      : ℝ) / 25) * (s + (3497 : ℝ) / 1000) * (s + (1137 : ℝ) / 500) * ((s - (2203 : ℝ) / 1000) ^ 2 +
      ((207 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-9100792208325807139307761 : ℝ) / 1953125000000000000000 + (8437489159 : ℝ) /
      2560000 * Real.sqrt 2) + ((-10147385369868080806358831 : ℝ) / 1875000000000000000000 +
      (1028692617187 : ℝ) / 268800000 * Real.sqrt 2) * s + ((-607759570480881553164823 : ℝ) /
      225000000000000000000 + (137525254729 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2 +
      ((-164055939010056557309 : ℝ) / 225000000000000000 + (37130673451 : ℝ) / 72000000 *
      Real.sqrt 2) * s ^ 3 + ((-100864012309627273 : ℝ) / 900000000000000 + (17834767 : ℝ) / 225000
      * Real.sqrt 2) * s ^ 4
      + ((-190108524303 : ℝ) / 20000000000 + (3026597 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
      + ((-38710603 : ℝ) / 100000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_0 s - (473 : ℝ) / 100000 * (s + (15411 : ℝ) / 500) * (s + (1063 : ℝ) /
      125) * (s + (168 : ℝ) / 25) * (s + (3497 : ℝ) / 1000) * (s + (1137 : ℝ) / 500) * ((s - (2203
      : ℝ) / 1000) ^ 2 + ((207 : ℝ) / 500) ^ 2) = ((-9100792208325807139307761 : ℝ) /
      1953125000000000000000 + (8437489159 : ℝ) / 2560000 * Real.sqrt 2) +
      ((-10147385369868080806358831 : ℝ) / 1875000000000000000000 + (1028692617187 : ℝ) / 268800000
      * Real.sqrt 2) * s + ((-607759570480881553164823 : ℝ) / 225000000000000000000 + (137525254729
      : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2 + ((-164055939010056557309 : ℝ) / 225000000000000000 +
      (37130673451 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3 + ((-100864012309627273 : ℝ) /
      900000000000000 + (17834767 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-190108524303 : ℝ) / 20000000000 + (3026597 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
      + ((-38710603 : ℝ) / 100000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_0
    ring
  linarith

private def uBeta_spTail1_1 (s : ℝ) : ℝ :=
  ((-42512566555721 : ℝ) / 9800000000 + (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2)
    + ((-282177580111781 : ℝ) / 52500000000 + (64440804940441 : ℝ) / 16800000000 * Real.sqrt 2) * s
    + ((-887223351183427 : ℝ) / 315000000000 + (120572190442091 : ℝ) / 63000000000 * Real.sqrt 2) *
    s ^ 2
    + ((-2957646695851 : ℝ) / 3937500000 + (32536318777061 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3
    + ((-1626049456391 : ℝ) / 15750000000 + (624744186551 : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 4
    + ((-53027299 : ℝ) / 7812500 + (264913174039 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
    + ((-66899699 : ℝ) / 410156250 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_1 s := by
  have hc0 : 0 ≤ ((-572178481527980523585947595073 : ℝ) / 122500000000000000000000000 +
      (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1423927829424910578186535963 : ℝ) / 262500000000000000000000 + (64440804940441
      : ℝ) / 16800000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-8525377361107546993876861 : ℝ) / 3150000000000000000000 + (120572190442091 : ℝ)
      / 63000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1150021113370276076329 : ℝ) / 1575000000000000000 + (32536318777061 : ℝ) /
      63000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-141325237573956511 : ℝ) / 1260000000000000 + (624744186551 : ℝ) / 7875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-950840400651 : ℝ) / 100000000000 + (264913174039 : ℝ) / 39375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-20323088497 : ℝ) / 52500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (473 : ℝ) / 100000 * (s + (30789 : ℝ) / 1000) * (s + (8503 : ℝ) / 1000) * (s + (3359
      : ℝ) / 500) * (s + (1747 : ℝ) / 500) * (s + (2271 : ℝ) / 1000) * ((s - (2209 : ℝ) / 1000) ^ 2
      + ((403 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-572178481527980523585947595073 : ℝ) / 122500000000000000000000000 +
      (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2) + ((-1423927829424910578186535963 : ℝ) /
      262500000000000000000000 + (64440804940441 : ℝ) / 16800000000 * Real.sqrt 2) * s +
      ((-8525377361107546993876861 : ℝ) / 3150000000000000000000 + (120572190442091 : ℝ) /
      63000000000 * Real.sqrt 2) * s ^ 2 + ((-1150021113370276076329 : ℝ) / 1575000000000000000 +
      (32536318777061 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3 + ((-141325237573956511 : ℝ) /
      1260000000000000 + (624744186551 : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 4 + ((-950840400651
      : ℝ) / 100000000000 + (264913174039 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-20323088497 : ℝ) / 52500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_1 s - (473 : ℝ) / 100000 * (s + (30789 : ℝ) / 1000) * (s + (8503 : ℝ) /
      1000) * (s + (3359 : ℝ) / 500) * (s + (1747 : ℝ) / 500) * (s + (2271 : ℝ) / 1000) * ((s -
      (2209 : ℝ) / 1000) ^ 2 + ((403 : ℝ) / 1000) ^ 2) = ((-572178481527980523585947595073 : ℝ) /
      122500000000000000000000000 + (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2) +
      ((-1423927829424910578186535963 : ℝ) / 262500000000000000000000 + (64440804940441 : ℝ) /
      16800000000 * Real.sqrt 2) * s + ((-8525377361107546993876861 : ℝ) / 3150000000000000000000 +
      (120572190442091 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 2 + ((-1150021113370276076329 : ℝ) /
      1575000000000000000 + (32536318777061 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3 +
      ((-141325237573956511 : ℝ) / 1260000000000000 + (624744186551 : ℝ) / 7875000000 * Real.sqrt 2)
      * s ^ 4 + ((-950840400651 : ℝ) / 100000000000 + (264913174039 : ℝ) / 39375000000 *
      Real.sqrt 2) * s ^ 5
      + ((-20323088497 : ℝ) / 52500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_1
    ring
  linarith

private def uBeta_spTail1_2 (s : ℝ) : ℝ :=
  ((-11987895128899964011 : ℝ) / 2756250000000000 + (1043128844873163313 : ℝ) / 315000000000000 *
    Real.sqrt 2) + ((-212107992242461141 : ℝ) / 39375000000000 + (6055189267246410113 : ℝ) /
    1575000000000000 * Real.sqrt 2) * s + ((-222228974430949313 : ℝ) / 78750000000000 +
    (75506455429006949 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-88172765658473 : ℝ) /
    117187500000 + (20364627016691983 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
    ((-14136865565133 : ℝ) / 136718750000 + (97698862143347 : ℝ) / 1230468750000 * Real.sqrt 2) *
    s ^ 4
    + ((-106214821 : ℝ) / 15625000 + (10351535686987 : ℝ) / 1538085937500 * Real.sqrt 2) * s ^ 5
    + ((-536037059 : ℝ) / 3281250000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_2 s := by
  have hc0 : 0 ≤ ((-2064738886944287151808732803781 : ℝ) / 441000000000000000000000000 +
      (1043128844873163313 : ℝ) / 315000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1370104627742751996614575723 : ℝ) / 252000000000000000000000 +
      (6055189267246410113 : ℝ) / 1575000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-66736901548528882801177 : ℝ) / 24609375000000000000 + (75506455429006949 : ℝ) /
      39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-43875029223367189369 : ℝ) / 60000000000000000 + (20364627016691983 : ℝ) /
      39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-19645717867756047 : ℝ) / 175000000000000 + (97698862143347 : ℝ) / 1230468750000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-951170078907 : ℝ) / 100000000000 + (10351535686987 : ℝ) / 1538085937500 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-2540419843 : ℝ) / 6562500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (473 : ℝ) / 100000 * (s + (7689 : ℝ) / 250) * (s + (8501 : ℝ) / 1000) * (s + (1343
      : ℝ) / 200) * (s + (3491 : ℝ) / 1000) * (s + (2269 : ℝ) / 1000) * ((s - (1107 : ℝ) / 500) ^ 2
      + ((393 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-2064738886944287151808732803781 : ℝ) / 441000000000000000000000000 +
      (1043128844873163313 : ℝ) / 315000000000000 * Real.sqrt 2) + ((-1370104627742751996614575723
      : ℝ) / 252000000000000000000000 + (6055189267246410113 : ℝ) / 1575000000000000 * Real.sqrt 2)
      * s + ((-66736901548528882801177 : ℝ) / 24609375000000000000 + (75506455429006949 : ℝ) /
      39375000000000 * Real.sqrt 2) * s ^ 2 + ((-43875029223367189369 : ℝ) / 60000000000000000 +
      (20364627016691983 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 + ((-19645717867756047 : ℝ) /
      175000000000000 + (97698862143347 : ℝ) / 1230468750000 * Real.sqrt 2) * s ^ 4 +
      ((-951170078907 : ℝ) / 100000000000 + (10351535686987 : ℝ) / 1538085937500 * Real.sqrt 2) *
      s ^ 5 + ((-2540419843 : ℝ) / 6562500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_2 s - (473 : ℝ) / 100000 * (s + (7689 : ℝ) / 250) * (s + (8501 : ℝ) /
      1000) * (s + (1343 : ℝ) / 200) * (s + (3491 : ℝ) / 1000) * (s + (2269 : ℝ) / 1000) * ((s -
      (1107 : ℝ) / 500) ^ 2 + ((393 : ℝ) / 1000) ^ 2) = ((-2064738886944287151808732803781 : ℝ) /
      441000000000000000000000000 + (1043128844873163313 : ℝ) / 315000000000000 * Real.sqrt 2) +
      ((-1370104627742751996614575723 : ℝ) / 252000000000000000000000 + (6055189267246410113 : ℝ) /
      1575000000000000 * Real.sqrt 2) * s + ((-66736901548528882801177 : ℝ) / 24609375000000000000 +
      (75506455429006949 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-43875029223367189369 : ℝ)
      / 60000000000000000 + (20364627016691983 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-19645717867756047 : ℝ) / 175000000000000 + (97698862143347 : ℝ) / 1230468750000 *
      Real.sqrt 2) * s ^ 4 + ((-951170078907 : ℝ) / 100000000000 + (10351535686987 : ℝ) /
      1538085937500 * Real.sqrt 2) * s ^ 5
      + ((-2540419843 : ℝ) / 6562500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_2
    ring
  linarith

private def uBeta_spTail1_3 (s : ℝ) : ℝ :=
  ((-1043334536833534487307 : ℝ) / 239257812500000000 + (7779763628235171673 : ℝ) / 2343750000000000
    * Real.sqrt 2) + ((-7908626057465862043 : ℝ) / 1464843750000000 + (316098295058461851091 : ℝ) /
    82031250000000000 * Real.sqrt 2) * s + ((-173947483767790317367 : ℝ) / 61523437500000000 +
    (236423853521559330169 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-5796030009875530693
    : ℝ) / 7690429687500000 + (63731626252448927071 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3
    + ((-3185713079699729639 : ℝ) / 30761718750000000 + (391126524062039 : ℝ) / 4921875000000 *
    Real.sqrt 2) * s ^ 4
    + ((-26593761 : ℝ) / 3906250 + (165678535089751 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-89479421 : ℝ) / 546875000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_3 s := by
  have hc0 : 0 ≤ ((-8982551811981187170365359 : ℝ) / 1914062500000000000000 + (7779763628235171673
      : ℝ) / 2343750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2554402823925366475520177 : ℝ) / 468750000000000000000 + (316098295058461851091
      : ℝ) / 82031250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1069915759557974545452661 : ℝ) / 393750000000000000000 + (236423853521559330169
      : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-5767057533455130447847 : ℝ) / 7875000000000000000 + (63731626252448927071 : ℝ) /
      123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-13825337009559420431 : ℝ) / 123046875000000000 + (391126524062039 : ℝ) /
      4921875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-951489501577 : ℝ) / 100000000000 + (165678535089751 : ℝ) / 24609375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-3387230111 : ℝ) / 8750000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (473 : ℝ) / 100000 * (s + (15361 : ℝ) / 500) * (s + (17 : ℝ) / 2) * (s + (839 : ℝ) /
      125) * (s + (436 : ℝ) / 125) * (s + (1133 : ℝ) / 500) * ((s - (2219 : ℝ) / 1000) ^ 2 + ((191
      : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-8982551811981187170365359 : ℝ) / 1914062500000000000000 + (7779763628235171673
      : ℝ) / 2343750000000000 * Real.sqrt 2) + ((-2554402823925366475520177 : ℝ) /
      468750000000000000000 + (316098295058461851091 : ℝ) / 82031250000000000 * Real.sqrt 2) * s +
      ((-1069915759557974545452661 : ℝ) / 393750000000000000000 + (236423853521559330169 : ℝ) /
      123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-5767057533455130447847 : ℝ) /
      7875000000000000000 + (63731626252448927071 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-13825337009559420431 : ℝ) / 123046875000000000 + (391126524062039 : ℝ) / 4921875000000 *
      Real.sqrt 2) * s ^ 4 + ((-951489501577 : ℝ) / 100000000000 + (165678535089751 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-3387230111 : ℝ) / 8750000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_3 s - (473 : ℝ) / 100000 * (s + (15361 : ℝ) / 500) * (s + (17 : ℝ) / 2)
      * (s + (839 : ℝ) / 125) * (s + (436 : ℝ) / 125) * (s + (1133 : ℝ) / 500) * ((s - (2219 : ℝ) /
      1000) ^ 2 + ((191 : ℝ) / 500) ^ 2) = ((-8982551811981187170365359 : ℝ) /
      1914062500000000000000 + (7779763628235171673 : ℝ) / 2343750000000000 * Real.sqrt 2) +
      ((-2554402823925366475520177 : ℝ) / 468750000000000000000 + (316098295058461851091 : ℝ) /
      82031250000000000 * Real.sqrt 2) * s + ((-1069915759557974545452661 : ℝ) /
      393750000000000000000 + (236423853521559330169 : ℝ) / 123046875000000000 * Real.sqrt 2) *
      s ^ 2 + ((-5767057533455130447847 : ℝ) / 7875000000000000000 + (63731626252448927071 : ℝ) /
      123046875000000000 * Real.sqrt 2) * s ^ 3 + ((-13825337009559420431 : ℝ) / 123046875000000000
      + (391126524062039 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 4 + ((-951489501577 : ℝ) /
      100000000000 + (165678535089751 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-3387230111 : ℝ) / 8750000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_3
    ring
  linarith

private def uBeta_spTail1_4 (s : ℝ) : ℝ :=
  ((-523030202120058670728479 : ℝ) / 119628906250000000000 + (136468555550965885484743 : ℝ) /
    41015625000000000000 * Real.sqrt 2) + ((-138711469745906812402463 : ℝ) / 25634765625000000000 +
    (264019943847605906873821 : ℝ) / 68359375000000000000 * Real.sqrt 2) * s +
    ((-87139552596724508396917 : ℝ) / 30761718750000000000 + (148056938204911162236379 : ℝ) /
    76904296875000000000 * Real.sqrt 2) * s ^ 2 + ((-5805730524913925897 : ℝ) / 7690429687500000 +
    (1595599953300665696809 : ℝ) / 3076171875000000000 * Real.sqrt 2) * s ^ 3 +
    ((-1595316416424918653 : ℝ) / 15380859375000000 + (48932292882541 : ℝ) / 615234375000 *
    Real.sqrt 2) * s ^ 4
    + ((-106535267 : ℝ) / 15625000 + (41433156517063 : ℝ) / 6152343750000 * Real.sqrt 2) * s ^ 5
    + ((-537715993 : ℝ) / 3281250000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_4 s := by
  have hc0 : 0 ≤ ((-115251038005294793415555666347858209 : ℝ) / 24500000000000000000000000000000 +
      (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-229403686462196656407439003618409 : ℝ) / 42000000000000000000000000000 +
      (264019943847605906873821 : ℝ) / 68359375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-343052246446964614330001660497 : ℝ) / 126000000000000000000000000 +
      (148056938204911162236379 : ℝ) / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-46203022464411216250943221 : ℝ) / 63000000000000000000000 +
      (1595599953300665696809 : ℝ) / 3076171875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-885560370710822694241 : ℝ) / 7875000000000000000 + (48932292882541 : ℝ) /
      615234375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-9517919096329 : ℝ) / 1000000000000 + (41433156517063 : ℝ) / 6152343750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-40646854841 : ℝ) / 105000000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (473 : ℝ) / 100000 * (s + (306893 : ℝ) / 10000) * (s + (16997 : ℝ) / 2000) * (s +
      (33549 : ℝ) / 5000) * (s + (6969 : ℝ) / 2000) * (s + (2829 : ℝ) / 1250) * ((s - (11123 : ℝ) /
      5000) ^ 2 + ((3707 : ℝ) / 10000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-115251038005294793415555666347858209 : ℝ) / 24500000000000000000000000000000 +
      (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2) +
      ((-229403686462196656407439003618409 : ℝ) / 42000000000000000000000000000 +
      (264019943847605906873821 : ℝ) / 68359375000000000000 * Real.sqrt 2) * s +
      ((-343052246446964614330001660497 : ℝ) / 126000000000000000000000000 +
      (148056938204911162236379 : ℝ) / 76904296875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-46203022464411216250943221 : ℝ) / 63000000000000000000000 + (1595599953300665696809 : ℝ) /
      3076171875000000000 * Real.sqrt 2) * s ^ 3 + ((-885560370710822694241 : ℝ) /
      7875000000000000000 + (48932292882541 : ℝ) / 615234375000 * Real.sqrt 2) * s ^ 4 +
      ((-9517919096329 : ℝ) / 1000000000000 + (41433156517063 : ℝ) / 6152343750000 * Real.sqrt 2) *
      s ^ 5 + ((-40646854841 : ℝ) / 105000000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_4 s - (473 : ℝ) / 100000 * (s + (306893 : ℝ) / 10000) * (s + (16997
      : ℝ) / 2000) * (s + (33549 : ℝ) / 5000) * (s + (6969 : ℝ) / 2000) * (s + (2829 : ℝ) / 1250) *
      ((s - (11123 : ℝ) / 5000) ^ 2 + ((3707 : ℝ) / 10000) ^ 2) =
      ((-115251038005294793415555666347858209 : ℝ) / 24500000000000000000000000000000 +
      (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2) +
      ((-229403686462196656407439003618409 : ℝ) / 42000000000000000000000000000 +
      (264019943847605906873821 : ℝ) / 68359375000000000000 * Real.sqrt 2) * s +
      ((-343052246446964614330001660497 : ℝ) / 126000000000000000000000000 +
      (148056938204911162236379 : ℝ) / 76904296875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-46203022464411216250943221 : ℝ) / 63000000000000000000000 + (1595599953300665696809 : ℝ) /
      3076171875000000000 * Real.sqrt 2) * s ^ 3 + ((-885560370710822694241 : ℝ) /
      7875000000000000000 + (48932292882541 : ℝ) / 615234375000 * Real.sqrt 2) * s ^ 4 +
      ((-9517919096329 : ℝ) / 1000000000000 + (41433156517063 : ℝ) / 6152343750000 * Real.sqrt 2) *
      s ^ 5 + ((-40646854841 : ℝ) / 105000000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-473 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_4
    ring
  linarith

private def uBeta_spTail1_5 (s : ℝ) : ℝ :=
  ((-58994635807682522453025391 : ℝ) / 13458251953125000000000 + (128242637397630690846616709 : ℝ) /
    38452148437500000000000 * Real.sqrt 2) + ((-130333766758795989957014809 : ℝ) /
    24032592773437500000000 + (744260991269758838831241709 : ℝ) / 192260742187500000000000 *
    Real.sqrt 2) * s + ((-136415041004580285486819317 : ℝ) / 48065185546875000000000 +
    (29669927099234261243879 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 +
    ((-387695954861179837 : ℝ) / 512695312500000 + (319582875555091687009 : ℝ) / 615234375000000000
    * Real.sqrt 2) * s ^ 3 + ((-213036934487133301 : ℝ) / 2050781250000000 + (78358181113651 : ℝ) /
    984375000000 * Real.sqrt 2) * s ^ 4
    + ((-10669549 : ℝ) / 1562500 + (33157368785459 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-26927773 : ℝ) / 164062500 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_5 s := by
  have hc0 : 0 ≤ ((-3249953910140950296328439597 : ℝ) / 689062500000000000000000 +
      (128242637397630690846616709 : ℝ) / 38452148437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-67342083720919908440788683083 : ℝ) / 12304687500000000000000000 +
      (744260991269758838831241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-16783429965255453051287075701 : ℝ) / 6152343750000000000000000 +
      (29669927099234261243879 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-48208592021254283741 : ℝ) / 65625000000000000 + (319582875555091687009 : ℝ) /
      615234375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-923201219121710329 : ℝ) / 8203125000000000 + (78358181113651 : ℝ) / 984375000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-3715232707 : ℝ) / 390625000 + (33157368785459 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-4057789237 : ℝ) / 10500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-477 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (477 : ℝ) / 100000 * (s + (15019 : ℝ) / 500) * (s + (2141 : ℝ) / 250) * (s + (6721
      : ℝ) / 1000) * (s + (69 : ℝ) / 20) * (s + (287 : ℝ) / 125) * ((s - (223 : ℝ) / 100) ^ 2 + ((44
      : ℝ) / 125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-3249953910140950296328439597 : ℝ) / 689062500000000000000000 +
      (128242637397630690846616709 : ℝ) / 38452148437500000000000 * Real.sqrt 2) +
      ((-67342083720919908440788683083 : ℝ) / 12304687500000000000000000 +
      (744260991269758838831241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) * s +
      ((-16783429965255453051287075701 : ℝ) / 6152343750000000000000000 + (29669927099234261243879
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-48208592021254283741 : ℝ) /
      65625000000000000 + (319582875555091687009 : ℝ) / 615234375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-923201219121710329 : ℝ) / 8203125000000000 + (78358181113651 : ℝ) / 984375000000 *
      Real.sqrt 2) * s ^ 4
      + ((-3715232707 : ℝ) / 390625000 + (33157368785459 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-4057789237 : ℝ) / 10500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-477 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_5 s - (477 : ℝ) / 100000 * (s + (15019 : ℝ) / 500) * (s + (2141 : ℝ) /
      250) * (s + (6721 : ℝ) / 1000) * (s + (69 : ℝ) / 20) * (s + (287 : ℝ) / 125) * ((s - (223 : ℝ)
      / 100) ^ 2 + ((44 : ℝ) / 125) ^ 2) = ((-3249953910140950296328439597 : ℝ) /
      689062500000000000000000 + (128242637397630690846616709 : ℝ) / 38452148437500000000000 *
      Real.sqrt 2) + ((-67342083720919908440788683083 : ℝ) / 12304687500000000000000000 +
      (744260991269758838831241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) * s +
      ((-16783429965255453051287075701 : ℝ) / 6152343750000000000000000 + (29669927099234261243879
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-48208592021254283741 : ℝ) /
      65625000000000000 + (319582875555091687009 : ℝ) / 615234375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-923201219121710329 : ℝ) / 8203125000000000 + (78358181113651 : ℝ) / 984375000000 *
      Real.sqrt 2) * s ^ 4
      + ((-3715232707 : ℝ) / 390625000 + (33157368785459 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-4057789237 : ℝ) / 10500000000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-477 : ℝ) / 100000 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_5
    ring
  linarith

private def uBeta_spTail1_6 (s : ℝ) : ℝ :=
  ((-205377720152676256843055571763 : ℝ) / 46730041503906250000000000 +
    (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) +
    ((-87084126834850804133093611 : ℝ) / 16021728515625000000000 + (310820867822254022721098388499
    : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s + ((-39049983834788246477960347 : ℝ) /
    13732910156250000000000 + (29728600160670070239137 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
    s ^ 2 + ((-1165031287070413397 : ℝ) / 1538085937500000 + (320046786174748551227 : ℝ) /
    615234375000000000 * Real.sqrt 2) * s ^ 3 + ((-160023831938648389 : ℝ) / 1538085937500000 +
    (2800887225613 : ℝ) / 35156250000 * Real.sqrt 2) * s ^ 4
    + ((-106855713 : ℝ) / 15625000 + (518253714584 : ℝ) / 76904296875 * Real.sqrt 2) * s ^ 5
    + ((-179798309 : ℝ) / 1093750000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_6 s := by
  have hc0 : 0 ≤ ((-883329772149951307575073765177 : ℝ) / 186920166015625000000000000 +
      (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1406607134160759637153966651 : ℝ) / 256347656250000000000000 +
      (310820867822254022721098388499 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-150140775367671683912232013 : ℝ) / 54931640625000000000000 +
      (29728600160670070239137 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-144823674564912425869 : ℝ) / 196875000000000000 + (320046786174748551227 : ℝ) /
      615234375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-2772184284320722099 : ℝ) / 24609375000000000 + (2800887225613 : ℝ) / 35156250000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-118879633639 : ℝ) / 12500000000 + (518253714584 : ℝ) / 76904296875 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-210892667 : ℝ) / 546875000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (59 : ℝ) / 12500 * (s + (15167 : ℝ) / 500) * (s + (4223 : ℝ) / 500) * (s + (6827
      : ℝ) / 1000) * (s + (438 : ℝ) / 125) * (s + (447 : ℝ) / 200) * ((s - (559 : ℝ) / 250) ^ 2 +
      ((17 : ℝ) / 50) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-883329772149951307575073765177 : ℝ) / 186920166015625000000000000 +
      (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) +
      ((-1406607134160759637153966651 : ℝ) / 256347656250000000000000 +
      (310820867822254022721098388499 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s +
      ((-150140775367671683912232013 : ℝ) / 54931640625000000000000 + (29728600160670070239137 : ℝ)
      / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-144823674564912425869 : ℝ) /
      196875000000000000 + (320046786174748551227 : ℝ) / 615234375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-2772184284320722099 : ℝ) / 24609375000000000 + (2800887225613 : ℝ) / 35156250000 *
      Real.sqrt 2) * s ^ 4
      + ((-118879633639 : ℝ) / 12500000000 + (518253714584 : ℝ) / 76904296875 * Real.sqrt 2) * s ^ 5
      + ((-210892667 : ℝ) / 546875000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_6 s - (59 : ℝ) / 12500 * (s + (15167 : ℝ) / 500) * (s + (4223 : ℝ) /
      500) * (s + (6827 : ℝ) / 1000) * (s + (438 : ℝ) / 125) * (s + (447 : ℝ) / 200) * ((s - (559
      : ℝ) / 250) ^ 2 + ((17 : ℝ) / 50) ^ 2) = ((-883329772149951307575073765177 : ℝ) /
      186920166015625000000000000 + (17853728980899441291043212833 : ℝ) / 5340576171875000000000000
      * Real.sqrt 2) + ((-1406607134160759637153966651 : ℝ) / 256347656250000000000000 +
      (310820867822254022721098388499 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s +
      ((-150140775367671683912232013 : ℝ) / 54931640625000000000000 + (29728600160670070239137 : ℝ)
      / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-144823674564912425869 : ℝ) /
      196875000000000000 + (320046786174748551227 : ℝ) / 615234375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-2772184284320722099 : ℝ) / 24609375000000000 + (2800887225613 : ℝ) / 35156250000 *
      Real.sqrt 2) * s ^ 4
      + ((-118879633639 : ℝ) / 12500000000 + (518253714584 : ℝ) / 76904296875 * Real.sqrt 2) * s ^ 5
      + ((-210892667 : ℝ) / 546875000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_6
    ring
  linarith

private def uBeta_spTail1_7 (s : ℝ) : ℝ :=
  ((-1313229477301755856033905346373 : ℝ) / 298023223876953125000000000 +
    (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) +
    ((-259760467755464300134341 : ℝ) / 47683715820312500000 + (38941842331584766931444035171 : ℝ) /
    10013580322265625000000000 * Real.sqrt 2) * s + ((-611318123641022524073393 : ℝ) /
    214576721191406250000 + (4255343845973045903879 : ℝ) / 2197265625000000000 * Real.sqrt 2) *
    s ^ 2 + ((-166710911248064443 : ℝ) / 219726562500000 + (45787388964106619609 : ℝ) /
    87890625000000000 * Real.sqrt 2) * s ^ 3 + ((-91582877227128389 : ℝ) / 878906250000000 +
    (56065465873289 : ℝ) / 703125000000 * Real.sqrt 2) * s ^ 4
    + ((-13376992 : ℝ) / 1953125 + (23699380041001 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-38588171 : ℝ) / 234375000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
    + (2973 : ℝ) / 875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail1_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail1_7 s := by
  have hc0 : 0 ≤ ((-92515073656071964588957469308518803 : ℝ) / 19531250000000000000000000000000 +
      (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-687462277339585291130959546899 : ℝ) / 125000000000000000000000000 +
      (38941842331584766931444035171 : ℝ) / 10013580322265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-19256477798914832970664307959 : ℝ) / 7031250000000000000000000 +
      (4255343845973045903879 : ℝ) / 2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-828788539269633138529241 : ℝ) / 1125000000000000000000 + (45787388964106619609
      : ℝ) / 87890625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-6341924829973745447 : ℝ) / 56250000000000000 + (56065465873289 : ℝ) /
      703125000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1486495750351 : ℝ) / 156250000000 + (23699380041001 : ℝ) / 3515625000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-361533839 : ℝ) / 937500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (59 : ℝ) / 12500 * (s + (37877 : ℝ) / 1250) * (s + (42221 : ℝ) / 5000) * (s + (34119
      : ℝ) / 5000) * (s + (7001 : ℝ) / 2000) * (s + (22323 : ℝ) / 10000) * ((s - (22409 : ℝ) /
      10000) ^ 2 + ((1639 : ℝ) / 5000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-92515073656071964588957469308518803 : ℝ) / 19531250000000000000000000000000 +
      (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) +
      ((-687462277339585291130959546899 : ℝ) / 125000000000000000000000000 +
      (38941842331584766931444035171 : ℝ) / 10013580322265625000000000 * Real.sqrt 2) * s +
      ((-19256477798914832970664307959 : ℝ) / 7031250000000000000000000 + (4255343845973045903879
      : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 2 + ((-828788539269633138529241 : ℝ) /
      1125000000000000000000 + (45787388964106619609 : ℝ) / 87890625000000000 * Real.sqrt 2) * s ^ 3
      + ((-6341924829973745447 : ℝ) / 56250000000000000 + (56065465873289 : ℝ) / 703125000000 *
      Real.sqrt 2) * s ^ 4 + ((-1486495750351 : ℝ) / 156250000000 + (23699380041001 : ℝ) /
      3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-361533839 : ℝ) / 937500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail1_7 s - (59 : ℝ) / 12500 * (s + (37877 : ℝ) / 1250) * (s + (42221 : ℝ) /
      5000) * (s + (34119 : ℝ) / 5000) * (s + (7001 : ℝ) / 2000) * (s + (22323 : ℝ) / 10000) * ((s -
      (22409 : ℝ) / 10000) ^ 2 + ((1639 : ℝ) / 5000) ^ 2) = ((-92515073656071964588957469308518803
      : ℝ) / 19531250000000000000000000000000 + (319573180975021892370660901 : ℝ) /
      95367431640625000000000 * Real.sqrt 2) + ((-687462277339585291130959546899 : ℝ) /
      125000000000000000000000000 + (38941842331584766931444035171 : ℝ) / 10013580322265625000000000
      * Real.sqrt 2) * s + ((-19256477798914832970664307959 : ℝ) / 7031250000000000000000000 +
      (4255343845973045903879 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 2 +
      ((-828788539269633138529241 : ℝ) / 1125000000000000000000 + (45787388964106619609 : ℝ) /
      87890625000000000 * Real.sqrt 2) * s ^ 3 + ((-6341924829973745447 : ℝ) / 56250000000000000 +
      (56065465873289 : ℝ) / 703125000000 * Real.sqrt 2) * s ^ 4 + ((-1486495750351 : ℝ) /
      156250000000 + (23699380041001 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-361533839 : ℝ) / 937500000 + (34341 : ℝ) / 125000 * Real.sqrt 2) * s ^ 6
      + ((-59 : ℝ) / 12500 + (2973 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail1_7
    ring
  linarith

private theorem u_spTail1_bern (v s : ℝ) :
    uSpTailB 1 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spTail1_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spTail1_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spTail1_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spTail1_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spTail1_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spTail1_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spTail1_6 s
      + v ^ 7 * uBeta_spTail1_7 s
      := by
  unfold uSpTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spTail1_0 uBeta_spTail1_1
    uBeta_spTail1_2 uBeta_spTail1_3 uBeta_spTail1_4 uBeta_spTail1_5 uBeta_spTail1_6 uBeta_spTail1_7
  ring

private theorem u_spTail1_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpTailB 1 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spTail1_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spTail1_0_nonneg hs) (uBeta_spTail1_1_nonneg hs) (uBeta_spTail1_2_nonneg hs)
    (uBeta_spTail1_3_nonneg hs) (uBeta_spTail1_4_nonneg hs) (uBeta_spTail1_5_nonneg hs)
    (uBeta_spTail1_6_nonneg hs) (uBeta_spTail1_7_nonneg hs)

/-! ### Test polynomial `spTail2` -/

private def uBeta_spTail2_0 (s : ℝ) : ℝ :=
  ((-13845485659 : ℝ) / 3200000 + (8437489159 : ℝ) / 2560000 * Real.sqrt 2)
    + ((-7892038623 : ℝ) / 1600000 + (189769899527 : ℝ) / 53760000 * Real.sqrt 2) * s
    + ((-330991857847 : ℝ) / 144000000 + (113518155283 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2
    + ((-235496971 : ℝ) / 450000 + (26233482757 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3
    + ((-51985993 : ℝ) / 900000 + (40403221 : ℝ) / 900000 * Real.sqrt 2) * s ^ 4
    + ((-70467 : ℝ) / 25000 + (2554537 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
    + ((-36019 : ℝ) / 750000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_0 s := by
  have hc0 : 0 ≤ ((-92630310446653816059480697 : ℝ) / 20000000000000000000000 + (8437489159 : ℝ) /
      2560000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-124236322044456941634801 : ℝ) / 25000000000000000000 + (189769899527 : ℝ) /
      53760000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-20055904062774073761667 : ℝ) / 9000000000000000000 + (113518155283 : ℝ) /
      72000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-4634043818963334491 : ℝ) / 9000000000000000 + (26233482757 : ℝ) / 72000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-141582716532577 : ℝ) / 2250000000000 + (40403221 : ℝ) / 900000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1956565641 : ℝ) / 500000000 + (2554537 : ℝ) / 900000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-375673 : ℝ) / 3000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (1439 : ℝ) / 200) * (s + (697 : ℝ) / 200) * (s + (2777 : ℝ) /
      1000) * ((s + (8577 : ℝ) / 1000) ^ 2 + ((12183 : ℝ) / 1000) ^ 2) * ((s - (2439 : ℝ) / 1000) ^
      2 + ((79 : ℝ) / 100) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-92630310446653816059480697 : ℝ) / 20000000000000000000000 + (8437489159 : ℝ) /
      2560000 * Real.sqrt 2) + ((-124236322044456941634801 : ℝ) / 25000000000000000000 +
      (189769899527 : ℝ) / 53760000 * Real.sqrt 2) * s + ((-20055904062774073761667 : ℝ) /
      9000000000000000000 + (113518155283 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2 +
      ((-4634043818963334491 : ℝ) / 9000000000000000 + (26233482757 : ℝ) / 72000000 * Real.sqrt 2) *
      s ^ 3
      + ((-141582716532577 : ℝ) / 2250000000000 + (40403221 : ℝ) / 900000 * Real.sqrt 2) * s ^ 4
      + ((-1956565641 : ℝ) / 500000000 + (2554537 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
      + ((-375673 : ℝ) / 3000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_0 s - (3 : ℝ) / 1000 * (s + (1439 : ℝ) / 200) * (s + (697 : ℝ) / 200) *
      (s + (2777 : ℝ) / 1000) * ((s + (8577 : ℝ) / 1000) ^ 2 + ((12183 : ℝ) / 1000) ^ 2) * ((s -
      (2439 : ℝ) / 1000) ^ 2 + ((79 : ℝ) / 100) ^ 2) = ((-92630310446653816059480697 : ℝ) /
      20000000000000000000000 + (8437489159 : ℝ) / 2560000 * Real.sqrt 2) +
      ((-124236322044456941634801 : ℝ) / 25000000000000000000 + (189769899527 : ℝ) / 53760000 *
      Real.sqrt 2) * s + ((-20055904062774073761667 : ℝ) / 9000000000000000000 + (113518155283 : ℝ)
      / 72000000 * Real.sqrt 2) * s ^ 2 + ((-4634043818963334491 : ℝ) / 9000000000000000 +
      (26233482757 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3
      + ((-141582716532577 : ℝ) / 2250000000000 + (40403221 : ℝ) / 900000 * Real.sqrt 2) * s ^ 4
      + ((-1956565641 : ℝ) / 500000000 + (2554537 : ℝ) / 900000 * Real.sqrt 2) * s ^ 5
      + ((-375673 : ℝ) / 3000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_0
    ring
  linarith

private def uBeta_spTail2_1 (s : ℝ) : ℝ :=
  ((-42512566555721 : ℝ) / 9800000000 + (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2)
    + ((-259541304397957 : ℝ) / 52500000000 + (59438726859929 : ℝ) / 16800000000 * Real.sqrt 2) * s
    + ((-725449162173331 : ℝ) / 315000000000 + (99523958197067 : ℝ) / 63000000000 * Real.sqrt 2) *
    s ^ 2
    + ((-2064164447491 : ℝ) / 3937500000 + (22987577952293 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3
    + ((-182249539099 : ℝ) / 3150000000 + (70765808641 : ℝ) / 1575000000 * Real.sqrt 2) * s ^ 4
    + ((-154409081 : ℝ) / 54687500 + (111797382889 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
    + ((-78949271 : ℝ) / 1640625000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_1 s := by
  have hc0 : 0 ≤ ((-11375489602403813856207839 : ℝ) / 2450000000000000000000 + (3700139842731 : ℝ) /
      1120000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-261507143110641662886679 : ℝ) / 52500000000000000000 + (59438726859929 : ℝ) /
      16800000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-35167948250039513499179 : ℝ) / 15750000000000000000 + (99523958197067 : ℝ) /
      63000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-324873225430724137 : ℝ) / 630000000000000 + (22987577952293 : ℝ) / 63000000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-3968127247117829 : ℝ) / 63000000000000 + (70765808641 : ℝ) / 1575000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-27404602759 : ℝ) / 7000000000 + (111797382889 : ℝ) / 39375000000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1643807293 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (7193 : ℝ) / 1000) * (s + (3483 : ℝ) / 1000) * (s + (111 : ℝ)
      / 40) * ((s + (4287 : ℝ) / 500) ^ 2 + ((1521 : ℝ) / 125) ^ 2) * ((s - (1223 : ℝ) / 500) ^ 2 +
      ((393 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-11375489602403813856207839 : ℝ) / 2450000000000000000000 + (3700139842731 : ℝ)
      / 1120000000 * Real.sqrt 2) + ((-261507143110641662886679 : ℝ) / 52500000000000000000 +
      (59438726859929 : ℝ) / 16800000000 * Real.sqrt 2) * s + ((-35167948250039513499179 : ℝ) /
      15750000000000000000 + (99523958197067 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 2 +
      ((-324873225430724137 : ℝ) / 630000000000000 + (22987577952293 : ℝ) / 63000000000 *
      Real.sqrt 2) * s ^ 3 + ((-3968127247117829 : ℝ) / 63000000000000 + (70765808641 : ℝ) /
      1575000000 * Real.sqrt 2) * s ^ 4
      + ((-27404602759 : ℝ) / 7000000000 + (111797382889 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-1643807293 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_1 s - (3 : ℝ) / 1000 * (s + (7193 : ℝ) / 1000) * (s + (3483 : ℝ) /
      1000) * (s + (111 : ℝ) / 40) * ((s + (4287 : ℝ) / 500) ^ 2 + ((1521 : ℝ) / 125) ^ 2) * ((s -
      (1223 : ℝ) / 500) ^ 2 + ((393 : ℝ) / 500) ^ 2) = ((-11375489602403813856207839 : ℝ) /
      2450000000000000000000 + (3700139842731 : ℝ) / 1120000000 * Real.sqrt 2) +
      ((-261507143110641662886679 : ℝ) / 52500000000000000000 + (59438726859929 : ℝ) / 16800000000 *
      Real.sqrt 2) * s + ((-35167948250039513499179 : ℝ) / 15750000000000000000 + (99523958197067
      : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 2 + ((-324873225430724137 : ℝ) / 630000000000000 +
      (22987577952293 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3 + ((-3968127247117829 : ℝ) /
      63000000000000 + (70765808641 : ℝ) / 1575000000 * Real.sqrt 2) * s ^ 4
      + ((-27404602759 : ℝ) / 7000000000 + (111797382889 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-1643807293 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_1
    ring
  linarith

private def uBeta_spTail2_2 (s : ℝ) : ℝ :=
  ((-11987895128899964011 : ℝ) / 2756250000000000 + (1043128844873163313 : ℝ) / 315000000000000 *
    Real.sqrt 2) + ((-195094804339725557 : ℝ) / 39375000000000 + (5585128073113822913 : ℝ) /
    1575000000000000 * Real.sqrt 2) * s + ((-181713964855925713 : ℝ) / 78750000000000 +
    (62324996332333103 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-35898149559399 : ℝ) /
    68359375000 + (14388086054725801 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
    ((-95077180763303 : ℝ) / 1640625000000 + (110665834591309 : ℝ) / 2460937500000 * Real.sqrt 2) *
    s ^ 4
    + ((-309343199 : ℝ) / 109375000 + (34948087510061 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
    + ((-158213959 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_2 s := by
  have hc0 : 0 ≤ ((-25658163494976203622424391 : ℝ) / 5512500000000000000000 + (1043128844873163313
      : ℝ) / 315000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-786371324739550211638001 : ℝ) / 157500000000000000000 + (5585128073113822913
      : ℝ) / 1575000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-7047650064391589940037 : ℝ) / 3150000000000000000 + (62324996332333103 : ℝ) /
      39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1807497256950311439 : ℝ) / 3500000000000000 + (14388086054725801 : ℝ) /
      39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-1654841691519983 : ℝ) / 26250000000000 + (110665834591309 : ℝ) / 2460937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-219318067 : ℝ) / 56000000 + (34948087510061 : ℝ) / 12304687500000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-102740521 : ℝ) / 820312500 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (719 : ℝ) / 100) * (s + (87 : ℝ) / 25) * (s + (693 : ℝ) / 250)
      * ((s + (8571 : ℝ) / 1000) ^ 2 + ((12153 : ℝ) / 1000) ^ 2) * ((s - (1227 : ℝ) / 500) ^ 2 +
      ((781 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-25658163494976203622424391 : ℝ) / 5512500000000000000000 + (1043128844873163313
      : ℝ) / 315000000000000 * Real.sqrt 2) + ((-786371324739550211638001 : ℝ) /
      157500000000000000000 + (5585128073113822913 : ℝ) / 1575000000000000 * Real.sqrt 2) * s +
      ((-7047650064391589940037 : ℝ) / 3150000000000000000 + (62324996332333103 : ℝ) /
      39375000000000 * Real.sqrt 2) * s ^ 2 + ((-1807497256950311439 : ℝ) / 3500000000000000 +
      (14388086054725801 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 + ((-1654841691519983 : ℝ) /
      26250000000000 + (110665834591309 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 4
      + ((-219318067 : ℝ) / 56000000 + (34948087510061 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-102740521 : ℝ) / 820312500 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_2 s - (3 : ℝ) / 1000 * (s + (719 : ℝ) / 100) * (s + (87 : ℝ) / 25) * (s
      + (693 : ℝ) / 250) * ((s + (8571 : ℝ) / 1000) ^ 2 + ((12153 : ℝ) / 1000) ^ 2) * ((s - (1227
      : ℝ) / 500) ^ 2 + ((781 : ℝ) / 1000) ^ 2) = ((-25658163494976203622424391 : ℝ) /
      5512500000000000000000 + (1043128844873163313 : ℝ) / 315000000000000 * Real.sqrt 2) +
      ((-786371324739550211638001 : ℝ) / 157500000000000000000 + (5585128073113822913 : ℝ) /
      1575000000000000 * Real.sqrt 2) * s + ((-7047650064391589940037 : ℝ) / 3150000000000000000 +
      (62324996332333103 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-1807497256950311439 : ℝ)
      / 3500000000000000 + (14388086054725801 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 3 +
      ((-1654841691519983 : ℝ) / 26250000000000 + (110665834591309 : ℝ) / 2460937500000 *
      Real.sqrt 2) * s ^ 4
      + ((-219318067 : ℝ) / 56000000 + (34948087510061 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
      + ((-102740521 : ℝ) / 820312500 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_2
    ring
  linarith

private def uBeta_spTail2_3 (s : ℝ) : ℝ :=
  ((-1043334536833534487307 : ℝ) / 239257812500000000 + (7779763628235171673 : ℝ) / 2343750000000000
    * Real.sqrt 2) + ((-50920473903746777797 : ℝ) / 10253906250000000 + (97185891679798080657 : ℝ) /
    27343750000000000 * Real.sqrt 2) * s + ((-142239216698823657667 : ℝ) / 61523437500000000 +
    (195149402336042694013 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-4045518379927708507
    : ℝ) / 7690429687500000 + (45028079363077156387 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3
    + ((-357122890257851959 : ℝ) / 6152343750000000 + (221520666382229 : ℝ) / 4921875000000 *
    Real.sqrt 2) * s ^ 4
    + ((-77467059 : ℝ) / 27343750 + (69919053237241 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-9908086 : ℝ) / 205078125 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_3 s := by
  have hc0 : 0 ≤ ((-228629260948287080400013029 : ℝ) / 49000000000000000000000 +
      (7779763628235171673 : ℝ) / 2343750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-3284246629978700389708441 : ℝ) / 656250000000000000000 + (97185891679798080657
      : ℝ) / 27343750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-70618685494978101296741 : ℝ) / 31500000000000000000 + (195149402336042694013
      : ℝ) / 123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-1018246182867448199167 : ℝ) / 1968750000000000000 + (45028079363077156387 : ℝ) /
      123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-12422793297811472063 : ℝ) / 196875000000000000 + (221520666382229 : ℝ) /
      4921875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-27426154167 : ℝ) / 7000000000 + (69919053237241 : ℝ) / 24609375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-1643968129 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (7187 : ℝ) / 1000) * (s + (3477 : ℝ) / 1000) * (s + (2769 : ℝ)
      / 1000) * ((s + (1071 : ℝ) / 125) ^ 2 + ((6069 : ℝ) / 500) ^ 2) * ((s - (2461 : ℝ) / 1000) ^ 2
      + ((777 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-228629260948287080400013029 : ℝ) / 49000000000000000000000 +
      (7779763628235171673 : ℝ) / 2343750000000000 * Real.sqrt 2) + ((-3284246629978700389708441
      : ℝ) / 656250000000000000000 + (97185891679798080657 : ℝ) / 27343750000000000 * Real.sqrt 2) *
      s + ((-70618685494978101296741 : ℝ) / 31500000000000000000 + (195149402336042694013 : ℝ) /
      123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-1018246182867448199167 : ℝ) /
      1968750000000000000 + (45028079363077156387 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 3 +
      ((-12422793297811472063 : ℝ) / 196875000000000000 + (221520666382229 : ℝ) / 4921875000000 *
      Real.sqrt 2) * s ^ 4 + ((-27426154167 : ℝ) / 7000000000 + (69919053237241 : ℝ) /
      24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-1643968129 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_3 s - (3 : ℝ) / 1000 * (s + (7187 : ℝ) / 1000) * (s + (3477 : ℝ) /
      1000) * (s + (2769 : ℝ) / 1000) * ((s + (1071 : ℝ) / 125) ^ 2 + ((6069 : ℝ) / 500) ^ 2) * ((s
      - (2461 : ℝ) / 1000) ^ 2 + ((777 : ℝ) / 1000) ^ 2) = ((-228629260948287080400013029 : ℝ) /
      49000000000000000000000 + (7779763628235171673 : ℝ) / 2343750000000000 * Real.sqrt 2) +
      ((-3284246629978700389708441 : ℝ) / 656250000000000000000 + (97185891679798080657 : ℝ) /
      27343750000000000 * Real.sqrt 2) * s + ((-70618685494978101296741 : ℝ) / 31500000000000000000
      + (195149402336042694013 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-1018246182867448199167 : ℝ) / 1968750000000000000 + (45028079363077156387 : ℝ) /
      123046875000000000 * Real.sqrt 2) * s ^ 3 + ((-12422793297811472063 : ℝ) / 196875000000000000
      + (221520666382229 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 4 + ((-27426154167 : ℝ) /
      7000000000 + (69919053237241 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-1643968129 : ℝ) / 13125000000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_3
    ring
  linarith

private def uBeta_spTail2_4 (s : ℝ) : ℝ :=
  ((-523030202120058670728479 : ℝ) / 119628906250000000000 + (136468555550965885484743 : ℝ) /
    41015625000000000000 * Real.sqrt 2) + ((-18226881355083818937353 : ℝ) / 3662109375000000000 +
    (730562311457923601216983 : ℝ) / 205078125000000000000 * Real.sqrt 2) * s +
    ((-356287090382312422783097 : ℝ) / 153808593750000000000 + (122208811172434029586873 : ℝ) /
    76904296875000000000 * Real.sqrt 2) * s ^ 2 + ((-2026250437575832639 : ℝ) / 3845214843750000 +
    (28183465340802440181391 : ℝ) / 76904296875000000000 * Real.sqrt 2) * s ^ 3 +
    ((-2794582180035862 : ℝ) / 48065185546875 + (110855071800979 : ℝ) / 2460937500000 * Real.sqrt 2)
    * s ^ 4
    + ((-310393273 : ℝ) / 109375000 + (34970999478491 : ℝ) / 12304687500000 * Real.sqrt 2) * s ^ 5
    + ((-158844793 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_4 s := by
  have hc0 : 0 ≤ ((-358117174900645093995109049 : ℝ) / 76562500000000000000000 +
      (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-9405691814539572567436531 : ℝ) / 1875000000000000000000 +
      (730562311457923601216983 : ℝ) / 205078125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-11056244796732226342317229 : ℝ) / 4921875000000000000000 +
      (122208811172434029586873 : ℝ) / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-2039483887517116539211 : ℝ) / 3937500000000000000 + (28183465340802440181391
      : ℝ) / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-6216882872074542251 : ℝ) / 98437500000000000 + (110855071800979 : ℝ) /
      2460937500000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-27436362703 : ℝ) / 7000000000 + (34970999478491 : ℝ) / 12304687500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-411002293 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (898 : ℝ) / 125) * (s + (1737 : ℝ) / 500) * (s + (1383 : ℝ) /
      500) * ((s + (1713 : ℝ) / 200) ^ 2 + ((12123 : ℝ) / 1000) ^ 2) * ((s - (2469 : ℝ) / 1000) ^ 2
      + ((193 : ℝ) / 250) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-358117174900645093995109049 : ℝ) / 76562500000000000000000 +
      (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2) +
      ((-9405691814539572567436531 : ℝ) / 1875000000000000000000 + (730562311457923601216983 : ℝ) /
      205078125000000000000 * Real.sqrt 2) * s + ((-11056244796732226342317229 : ℝ) /
      4921875000000000000000 + (122208811172434029586873 : ℝ) / 76904296875000000000 * Real.sqrt 2)
      * s ^ 2 + ((-2039483887517116539211 : ℝ) / 3937500000000000000 + (28183465340802440181391 : ℝ)
      / 76904296875000000000 * Real.sqrt 2) * s ^ 3 + ((-6216882872074542251 : ℝ) /
      98437500000000000 + (110855071800979 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 4 +
      ((-27436362703 : ℝ) / 7000000000 + (34970999478491 : ℝ) / 12304687500000 * Real.sqrt 2) *
      s ^ 5 + ((-411002293 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_4 s - (3 : ℝ) / 1000 * (s + (898 : ℝ) / 125) * (s + (1737 : ℝ) / 500) *
      (s + (1383 : ℝ) / 500) * ((s + (1713 : ℝ) / 200) ^ 2 + ((12123 : ℝ) / 1000) ^ 2) * ((s - (2469
      : ℝ) / 1000) ^ 2 + ((193 : ℝ) / 250) ^ 2) = ((-358117174900645093995109049 : ℝ) /
      76562500000000000000000 + (136468555550965885484743 : ℝ) / 41015625000000000000 * Real.sqrt 2)
      + ((-9405691814539572567436531 : ℝ) / 1875000000000000000000 + (730562311457923601216983 : ℝ)
      / 205078125000000000000 * Real.sqrt 2) * s + ((-11056244796732226342317229 : ℝ) /
      4921875000000000000000 + (122208811172434029586873 : ℝ) / 76904296875000000000 * Real.sqrt 2)
      * s ^ 2 + ((-2039483887517116539211 : ℝ) / 3937500000000000000 + (28183465340802440181391 : ℝ)
      / 76904296875000000000 * Real.sqrt 2) * s ^ 3 + ((-6216882872074542251 : ℝ) /
      98437500000000000 + (110855071800979 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 4 +
      ((-27436362703 : ℝ) / 7000000000 + (34970999478491 : ℝ) / 12304687500000 * Real.sqrt 2) *
      s ^ 5 + ((-411002293 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_4
    ring
  linarith

private def uBeta_spTail2_5 (s : ℝ) : ℝ :=
  ((-58994635807682522453025391 : ℝ) / 13458251953125000000000 + (128242637397630690846616709 : ℝ) /
    38452148437500000000000 * Real.sqrt 2) + ((-119883565453054038379235993 : ℝ) /
    24032592773437500000000 + (686469933248539938185241709 : ℝ) / 192260742187500000000000 *
    Real.sqrt 2) * s + ((-111555386802036849197929909 : ℝ) / 48065185546875000000000 +
    (24489962599211630820623 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 +
    ((-270632622417606713 : ℝ) / 512695312500000 + (5644895562376604072641 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-23886021001870681 : ℝ) / 410156250000000 +
    (44380020168361 : ℝ) / 984375000000 * Real.sqrt 2) * s ^ 4
    + ((-31091831 : ℝ) / 10937500 + (13993002435869 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-15916021 : ℝ) / 328125000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_5 s := by
  have hc0 : 0 ≤ ((-8077421097780002668128615173 : ℝ) / 1722656250000000000000000 +
      (128242637397630690846616709 : ℝ) / 38452148437500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-61869680715935525277211937791 : ℝ) / 12304687500000000000000000 +
      (686469933248539938185241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-6924068799675897548086654801 : ℝ) / 3076171875000000000000000 +
      (24489962599211630820623 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-272342349896843488937 : ℝ) / 525000000000000000 + (5644895562376604072641 : ℝ) /
      15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-414846297328114021 : ℝ) / 6562500000000000 + (44380020168361 : ℝ) / 984375000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1715472407 : ℝ) / 437500000 + (13993002435869 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-164408959 : ℝ) / 1312500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (7181 : ℝ) / 1000) * (s + (434 : ℝ) / 125) * (s + (2763 : ℝ) /
      1000) * ((s + (8561 : ℝ) / 1000) ^ 2 + ((3027 : ℝ) / 250) ^ 2) * ((s - (619 : ℝ) / 250) ^ 2 +
      ((96 : ℝ) / 125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-8077421097780002668128615173 : ℝ) / 1722656250000000000000000 +
      (128242637397630690846616709 : ℝ) / 38452148437500000000000 * Real.sqrt 2) +
      ((-61869680715935525277211937791 : ℝ) / 12304687500000000000000000 +
      (686469933248539938185241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) * s +
      ((-6924068799675897548086654801 : ℝ) / 3076171875000000000000000 + (24489962599211630820623
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-272342349896843488937 : ℝ) /
      525000000000000000 + (5644895562376604072641 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
      s ^ 3 + ((-414846297328114021 : ℝ) / 6562500000000000 + (44380020168361 : ℝ) / 984375000000 *
      Real.sqrt 2) * s ^ 4
      + ((-1715472407 : ℝ) / 437500000 + (13993002435869 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-164408959 : ℝ) / 1312500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_5 s - (3 : ℝ) / 1000 * (s + (7181 : ℝ) / 1000) * (s + (434 : ℝ) / 125)
      * (s + (2763 : ℝ) / 1000) * ((s + (8561 : ℝ) / 1000) ^ 2 + ((3027 : ℝ) / 250) ^ 2) * ((s -
      (619 : ℝ) / 250) ^ 2 + ((96 : ℝ) / 125) ^ 2) = ((-8077421097780002668128615173 : ℝ) /
      1722656250000000000000000 + (128242637397630690846616709 : ℝ) / 38452148437500000000000 *
      Real.sqrt 2) + ((-61869680715935525277211937791 : ℝ) / 12304687500000000000000000 +
      (686469933248539938185241709 : ℝ) / 192260742187500000000000 * Real.sqrt 2) * s +
      ((-6924068799675897548086654801 : ℝ) / 3076171875000000000000000 + (24489962599211630820623
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-272342349896843488937 : ℝ) /
      525000000000000000 + (5644895562376604072641 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
      s ^ 3 + ((-414846297328114021 : ℝ) / 6562500000000000 + (44380020168361 : ℝ) / 984375000000 *
      Real.sqrt 2) * s ^ 4
      + ((-1715472407 : ℝ) / 437500000 + (13993002435869 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-164408959 : ℝ) / 1312500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_5
    ring
  linarith

private def uBeta_spTail2_6 (s : ℝ) : ℝ :=
  ((-205377720152676256843055571763 : ℝ) / 46730041503906250000000000 +
    (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) +
    ((-80102555093005027456278347 : ℝ) / 16021728515625000000000 + (286684002228010515272973388499
    : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s + ((-223542805094606874580499533 : ℝ) /
    96130371093750000000000 + (24538276466361181195619 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
    s ^ 2 + ((-101662094710621441 : ℝ) / 192260742187500 + (5653117406997288609173 : ℝ) /
    15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-35887427901372043 : ℝ) / 615234375000000 +
    (22209053810177 : ℝ) / 492187500000 * Real.sqrt 2) * s ^ 4
    + ((-311443347 : ℝ) / 109375000 + (6998809290433 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
    + ((-159475627 : ℝ) / 3281250000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_6 s := by
  have hc0 : 0 ≤ ((-224919465660643278485900285250937 : ℝ) / 47851562500000000000000000000 +
      (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-165371536554712398471344870281 : ℝ) / 32812500000000000000000000 +
      (286684002228010515272973388499 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-27751851837919752842998862099 : ℝ) / 12304687500000000000000000 +
      (24538276466361181195619 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-818255071095606410447 : ℝ) / 1575000000000000000 + (5653117406997288609173 : ℝ)
      / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-622852870848937063 : ℝ) / 9843750000000000 + (22209053810177 : ℝ) / 492187500000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-13729692087 : ℝ) / 3500000000 + (6998809290433 : ℝ) / 2460937500000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-822124379 : ℝ) / 6562500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (7179 : ℝ) / 1000) * (s + (3469 : ℝ) / 1000) * (s + (69 : ℝ) /
      25) * ((s + (4279 : ℝ) / 500) ^ 2 + ((12093 : ℝ) / 1000) ^ 2) * ((s - (2483 : ℝ) / 1000) ^ 2 +
      ((763 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-224919465660643278485900285250937 : ℝ) / 47851562500000000000000000000 +
      (17853728980899441291043212833 : ℝ) / 5340576171875000000000000 * Real.sqrt 2) +
      ((-165371536554712398471344870281 : ℝ) / 32812500000000000000000000 +
      (286684002228010515272973388499 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s +
      ((-27751851837919752842998862099 : ℝ) / 12304687500000000000000000 + (24538276466361181195619
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-818255071095606410447 : ℝ) /
      1575000000000000000 + (5653117406997288609173 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
      s ^ 3 + ((-622852870848937063 : ℝ) / 9843750000000000 + (22209053810177 : ℝ) / 492187500000 *
      Real.sqrt 2) * s ^ 4 + ((-13729692087 : ℝ) / 3500000000 + (6998809290433 : ℝ) / 2460937500000
      * Real.sqrt 2) * s ^ 5
      + ((-822124379 : ℝ) / 6562500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_6 s - (3 : ℝ) / 1000 * (s + (7179 : ℝ) / 1000) * (s + (3469 : ℝ) /
      1000) * (s + (69 : ℝ) / 25) * ((s + (4279 : ℝ) / 500) ^ 2 + ((12093 : ℝ) / 1000) ^ 2) * ((s -
      (2483 : ℝ) / 1000) ^ 2 + ((763 : ℝ) / 1000) ^ 2) = ((-224919465660643278485900285250937 : ℝ) /
      47851562500000000000000000000 + (17853728980899441291043212833 : ℝ) /
      5340576171875000000000000 * Real.sqrt 2) + ((-165371536554712398471344870281 : ℝ) /
      32812500000000000000000000 + (286684002228010515272973388499 : ℝ) / 80108642578125000000000000
      * Real.sqrt 2) * s + ((-27751851837919752842998862099 : ℝ) / 12304687500000000000000000 +
      (24538276466361181195619 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 +
      ((-818255071095606410447 : ℝ) / 1575000000000000000 + (5653117406997288609173 : ℝ) /
      15380859375000000000 * Real.sqrt 2) * s ^ 3 + ((-622852870848937063 : ℝ) / 9843750000000000 +
      (22209053810177 : ℝ) / 492187500000 * Real.sqrt 2) * s ^ 4 + ((-13729692087 : ℝ) / 3500000000
      + (6998809290433 : ℝ) / 2460937500000 * Real.sqrt 2) * s ^ 5
      + ((-822124379 : ℝ) / 6562500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_6
    ring
  linarith

private def uBeta_spTail2_7 (s : ℝ) : ℝ :=
  ((-1313229477301755856033905346373 : ℝ) / 298023223876953125000000000 +
    (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) +
    ((-716813766066976277786921 : ℝ) / 143051147460937500000 + (35917561929081902665975285171 : ℝ) /
    10013580322265625000000000 * Real.sqrt 2) * s + ((-1999781505517584818619419 : ℝ) /
    858306884765625000000 + (3512386273835513078123 : ℝ) / 2197265625000000000 * Real.sqrt 2) *
    s ^ 2 + ((-116385264479822257 : ℝ) / 219726562500000 + (808765515147046565141 : ℝ) /
    2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-10270240337343709 : ℝ) / 175781250000000 +
    (31754493625979 : ℝ) / 703125000000 * Real.sqrt 2) * s ^ 4
    + ((-5570864 : ℝ) / 1953125 + (10001605875991 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-5706823 : ℝ) / 117187500 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
    + (6133 : ℝ) / 2625000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail2_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail2_7 s := by
  have hc0 : 0 ≤ ((-359493449312391189746208508905863 : ℝ) / 76293945312500000000000000000 +
      (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2960079112698442626937287791 : ℝ) / 585937500000000000000000 +
      (35917561929081902665975285171 : ℝ) / 10013580322265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-1986275334964641059286988181 : ℝ) / 878906250000000000000000 +
      (3512386273835513078123 : ℝ) / 2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-58532868733718593709 : ℝ) / 112500000000000000 + (808765515147046565141 : ℝ) /
      2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-11132114586674959 : ℝ) / 175781250000000 + (31754493625979 : ℝ) / 703125000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-3924175057 : ℝ) / 1000000000 + (10001605875991 : ℝ) / 3515625000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-117446459 : ℝ) / 937500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (3 : ℝ) / 1000 * (s + (897 : ℝ) / 125) * (s + (1733 : ℝ) / 500) * (s + (689 : ℝ) /
      250) * ((s + (1711 : ℝ) / 200) ^ 2 + ((6039 : ℝ) / 500) ^ 2) * ((s - (2491 : ℝ) / 1000) ^ 2 +
      ((759 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-359493449312391189746208508905863 : ℝ) / 76293945312500000000000000000 +
      (319573180975021892370660901 : ℝ) / 95367431640625000000000 * Real.sqrt 2) +
      ((-2960079112698442626937287791 : ℝ) / 585937500000000000000000 +
      (35917561929081902665975285171 : ℝ) / 10013580322265625000000000 * Real.sqrt 2) * s +
      ((-1986275334964641059286988181 : ℝ) / 878906250000000000000000 + (3512386273835513078123 : ℝ)
      / 2197265625000000000 * Real.sqrt 2) * s ^ 2 + ((-58532868733718593709 : ℝ) /
      112500000000000000 + (808765515147046565141 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3
      + ((-11132114586674959 : ℝ) / 175781250000000 + (31754493625979 : ℝ) / 703125000000 *
      Real.sqrt 2) * s ^ 4 + ((-3924175057 : ℝ) / 1000000000 + (10001605875991 : ℝ) / 3515625000000
      * Real.sqrt 2) * s ^ 5
      + ((-117446459 : ℝ) / 937500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail2_7 s - (3 : ℝ) / 1000 * (s + (897 : ℝ) / 125) * (s + (1733 : ℝ) / 500) *
      (s + (689 : ℝ) / 250) * ((s + (1711 : ℝ) / 200) ^ 2 + ((6039 : ℝ) / 500) ^ 2) * ((s - (2491
      : ℝ) / 1000) ^ 2 + ((759 : ℝ) / 1000) ^ 2) = ((-359493449312391189746208508905863 : ℝ) /
      76293945312500000000000000000 + (319573180975021892370660901 : ℝ) / 95367431640625000000000 *
      Real.sqrt 2) + ((-2960079112698442626937287791 : ℝ) / 585937500000000000000000 +
      (35917561929081902665975285171 : ℝ) / 10013580322265625000000000 * Real.sqrt 2) * s +
      ((-1986275334964641059286988181 : ℝ) / 878906250000000000000000 + (3512386273835513078123 : ℝ)
      / 2197265625000000000 * Real.sqrt 2) * s ^ 2 + ((-58532868733718593709 : ℝ) /
      112500000000000000 + (808765515147046565141 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3
      + ((-11132114586674959 : ℝ) / 175781250000000 + (31754493625979 : ℝ) / 703125000000 *
      Real.sqrt 2) * s ^ 4 + ((-3924175057 : ℝ) / 1000000000 + (10001605875991 : ℝ) / 3515625000000
      * Real.sqrt 2) * s ^ 5
      + ((-117446459 : ℝ) / 937500000 + (35441 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6
      + ((-3 : ℝ) / 1000 + (6133 : ℝ) / 2625000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail2_7
    ring
  linarith

private theorem u_spTail2_bern (v s : ℝ) :
    uSpTailB 2 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spTail2_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spTail2_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spTail2_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spTail2_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spTail2_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spTail2_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spTail2_6 s
      + v ^ 7 * uBeta_spTail2_7 s
      := by
  unfold uSpTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spTail2_0 uBeta_spTail2_1
    uBeta_spTail2_2 uBeta_spTail2_3 uBeta_spTail2_4 uBeta_spTail2_5 uBeta_spTail2_6 uBeta_spTail2_7
  ring

private theorem u_spTail2_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpTailB 2 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spTail2_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spTail2_0_nonneg hs) (uBeta_spTail2_1_nonneg hs) (uBeta_spTail2_2_nonneg hs)
    (uBeta_spTail2_3_nonneg hs) (uBeta_spTail2_4_nonneg hs) (uBeta_spTail2_5_nonneg hs)
    (uBeta_spTail2_6_nonneg hs) (uBeta_spTail2_7_nonneg hs)

/-! ### Test polynomial `spTail3` -/

private def uBeta_spTail3_0 (s : ℝ) : ℝ :=
  ((-13845485659 : ℝ) / 9600000 + (8437489159 : ℝ) / 7680000 * Real.sqrt 2)
    + ((-21610890109 : ℝ) / 14400000 + (869006378083 : ℝ) / 806400000 * Real.sqrt 2) * s
    + ((-88686165869 : ℝ) / 144000000 + (30698437279 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2
    + ((-7069013 : ℝ) / 60000 + (6005701621 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3
    + ((-18513077 : ℝ) / 1800000 + (1864979 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
    + ((-6479 : ℝ) / 15000 + (209129 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
    + ((-26959 : ℝ) / 2250000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_0 s := by
  have hc0 : 0 ≤ ((-18006359496522199183972109 : ℝ) / 11718750000000000000000 + (8437489159 : ℝ) /
      7680000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-2131890830300228073435967 : ℝ) / 1406250000000000000000 + (869006378083 : ℝ) /
      806400000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-672696695673668920333 : ℝ) / 1125000000000000000 + (30698437279 : ℝ) / 72000000
      * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-43249621688862983 : ℝ) / 375000000000000 + (6005701621 : ℝ) / 72000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-3856210529701 : ℝ) / 351562500000 + (1864979 : ℝ) / 225000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1032855361 : ℝ) / 1875000000 + (209129 : ℝ) / 450000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-519079 : ℝ) / 22500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (16813 : ℝ) / 1000) * (s + (507 : ℝ) / 125) * (s + (629 : ℝ) /
      250) * ((s + (5367 : ℝ) / 1000) ^ 2 + ((10237 : ℝ) / 1000) ^ 2) * ((s - (3199 : ℝ) / 1000) ^ 2
      + ((227 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-18006359496522199183972109 : ℝ) / 11718750000000000000000 + (8437489159 : ℝ) /
      7680000 * Real.sqrt 2) + ((-2131890830300228073435967 : ℝ) / 1406250000000000000000 +
      (869006378083 : ℝ) / 806400000 * Real.sqrt 2) * s + ((-672696695673668920333 : ℝ) /
      1125000000000000000 + (30698437279 : ℝ) / 72000000 * Real.sqrt 2) * s ^ 2 +
      ((-43249621688862983 : ℝ) / 375000000000000 + (6005701621 : ℝ) / 72000000 * Real.sqrt 2) *
      s ^ 3 + ((-3856210529701 : ℝ) / 351562500000 + (1864979 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-1032855361 : ℝ) / 1875000000 + (209129 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
      + ((-519079 : ℝ) / 22500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_0 s - (1 : ℝ) / 2500 * (s + (16813 : ℝ) / 1000) * (s + (507 : ℝ) / 125)
      * (s + (629 : ℝ) / 250) * ((s + (5367 : ℝ) / 1000) ^ 2 + ((10237 : ℝ) / 1000) ^ 2) * ((s -
      (3199 : ℝ) / 1000) ^ 2 + ((227 : ℝ) / 1000) ^ 2) = ((-18006359496522199183972109 : ℝ) /
      11718750000000000000000 + (8437489159 : ℝ) / 7680000 * Real.sqrt 2) +
      ((-2131890830300228073435967 : ℝ) / 1406250000000000000000 + (869006378083 : ℝ) / 806400000 *
      Real.sqrt 2) * s + ((-672696695673668920333 : ℝ) / 1125000000000000000 + (30698437279 : ℝ) /
      72000000 * Real.sqrt 2) * s ^ 2 + ((-43249621688862983 : ℝ) / 375000000000000 + (6005701621
      : ℝ) / 72000000 * Real.sqrt 2) * s ^ 3
      + ((-3856210529701 : ℝ) / 351562500000 + (1864979 : ℝ) / 225000 * Real.sqrt 2) * s ^ 4
      + ((-1032855361 : ℝ) / 1875000000 + (209129 : ℝ) / 450000 * Real.sqrt 2) * s ^ 5
      + ((-519079 : ℝ) / 22500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_0
    ring
  linarith

private def uBeta_spTail3_1 (s : ℝ) : ℝ :=
  ((-42512566555721 : ℝ) / 29400000000 + (1233379947577 : ℝ) / 1120000000 * Real.sqrt 2)
    + ((-78968342894711 : ℝ) / 52500000000 + (18145549593139 : ℝ) / 16800000000 * Real.sqrt 2) * s
    + ((-2591779737667 : ℝ) / 4200000000 + (26913674943161 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 2
    + ((-464734840553 : ℝ) / 3937500000 + (5262466913911 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3
    + ((-54092804671 : ℝ) / 5250000000 + (65326647769 : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 4
    + ((-71008141 : ℝ) / 164062500 + (18305013073 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
    + ((-29548223 : ℝ) / 2460937500 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_1 s := by
  have hc0 : 0 ≤ ((-11323186164575244369189907331 : ℝ) / 7350000000000000000000000 + (1233379947577
      : ℝ) / 1120000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-15957105639696294143253013 : ℝ) / 10500000000000000000000 + (18145549593139 : ℝ)
      / 16800000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-3932290050008967627097 : ℝ) / 6562500000000000000 + (26913674943161 : ℝ) /
      63000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-18193980933323499317 : ℝ) / 157500000000000000 + (5262466913911 : ℝ) /
      63000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-57650221073701 : ℝ) / 5250000000000 + (65326647769 : ℝ) / 7875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-5788644919 : ℝ) / 10500000000 + (18305013073 : ℝ) / 39375000000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-113599321 : ℝ) / 4921875000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (16797 : ℝ) / 1000) * (s + (4053 : ℝ) / 1000) * (s + (1257
      : ℝ) / 500) * ((s + (537 : ℝ) / 100) ^ 2 + ((409 : ℝ) / 40) ^ 2) * ((s - (321 : ℝ) / 100) ^ 2
      + ((227 : ℝ) / 1000) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-11323186164575244369189907331 : ℝ) / 7350000000000000000000000 + (1233379947577
      : ℝ) / 1120000000 * Real.sqrt 2) + ((-15957105639696294143253013 : ℝ) /
      10500000000000000000000 + (18145549593139 : ℝ) / 16800000000 * Real.sqrt 2) * s +
      ((-3932290050008967627097 : ℝ) / 6562500000000000000 + (26913674943161 : ℝ) / 63000000000 *
      Real.sqrt 2) * s ^ 2 + ((-18193980933323499317 : ℝ) / 157500000000000000 + (5262466913911 : ℝ)
      / 63000000000 * Real.sqrt 2) * s ^ 3 + ((-57650221073701 : ℝ) / 5250000000000 + (65326647769
      : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 4
      + ((-5788644919 : ℝ) / 10500000000 + (18305013073 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-113599321 : ℝ) / 4921875000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_1 s - (1 : ℝ) / 2500 * (s + (16797 : ℝ) / 1000) * (s + (4053 : ℝ) /
      1000) * (s + (1257 : ℝ) / 500) * ((s + (537 : ℝ) / 100) ^ 2 + ((409 : ℝ) / 40) ^ 2) * ((s -
      (321 : ℝ) / 100) ^ 2 + ((227 : ℝ) / 1000) ^ 2) = ((-11323186164575244369189907331 : ℝ) /
      7350000000000000000000000 + (1233379947577 : ℝ) / 1120000000 * Real.sqrt 2) +
      ((-15957105639696294143253013 : ℝ) / 10500000000000000000000 + (18145549593139 : ℝ) /
      16800000000 * Real.sqrt 2) * s + ((-3932290050008967627097 : ℝ) / 6562500000000000000 +
      (26913674943161 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 2 + ((-18193980933323499317 : ℝ) /
      157500000000000000 + (5262466913911 : ℝ) / 63000000000 * Real.sqrt 2) * s ^ 3 +
      ((-57650221073701 : ℝ) / 5250000000000 + (65326647769 : ℝ) / 7875000000 * Real.sqrt 2) * s ^ 4
      + ((-5788644919 : ℝ) / 10500000000 + (18305013073 : ℝ) / 39375000000 * Real.sqrt 2) * s ^ 5
      + ((-113599321 : ℝ) / 4921875000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_1
    ring
  linarith

private def uBeta_spTail3_2 (s : ℝ) : ℝ :=
  ((-11987895128899964011 : ℝ) / 8268750000000000 + (1043128844873163313 : ℝ) / 945000000000000 *
    Real.sqrt 2) + ((-59360538812329991 : ℝ) / 39375000000000 + (5115066878981235713 : ℝ) /
    4725000000000000 * Real.sqrt 2) * s + ((-3246109607222021 : ℝ) / 5250000000000 +
    (16853966623385939 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-290978980547561 : ℝ) /
    2460937500000 + (9881182936908611 : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3
    + ((-25401167273917 : ℝ) / 2460937500000 + (45402215113 : ℝ) / 5468750000 * Real.sqrt 2) * s ^ 4
    + ((-47434813 : ℝ) / 109375000 + (1430567172103 : ℝ) / 3076171875000 * Real.sqrt 2) * s ^ 5
    + ((-39480053 : ℝ) / 3281250000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_2 s := by
  have hc0 : 0 ≤ ((-498896951292845199943244959 : ℝ) / 322998046875000000000000 +
      (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1874514417381095445649579 : ℝ) / 1230468750000000000000 + (5115066878981235713
      : ℝ) / 4725000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-985124213789890311661 : ℝ) / 1640625000000000000 + (16853966623385939 : ℝ) /
      39375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-569485059013620313 : ℝ) / 4921875000000000 + (9881182936908611 : ℝ) /
      118125000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-432879813012103 : ℝ) / 39375000000000 + (45402215113 : ℝ) / 5468750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-2414120137 : ℝ) / 4375000000 + (1430567172103 : ℝ) / 3076171875000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-151543981 : ℝ) / 6562500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (839 : ℝ) / 50) * (s + (4051 : ℝ) / 1000) * (s + (314 : ℝ) /
      125) * ((s + (2687 : ℝ) / 500) ^ 2 + ((5107 : ℝ) / 500) ^ 2) * ((s - (161 : ℝ) / 50) ^ 2 +
      ((113 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-498896951292845199943244959 : ℝ) / 322998046875000000000000 +
      (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) + ((-1874514417381095445649579 : ℝ)
      / 1230468750000000000000 + (5115066878981235713 : ℝ) / 4725000000000000 * Real.sqrt 2) * s +
      ((-985124213789890311661 : ℝ) / 1640625000000000000 + (16853966623385939 : ℝ) / 39375000000000
      * Real.sqrt 2) * s ^ 2 + ((-569485059013620313 : ℝ) / 4921875000000000 + (9881182936908611
      : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3 + ((-432879813012103 : ℝ) / 39375000000000 +
      (45402215113 : ℝ) / 5468750000 * Real.sqrt 2) * s ^ 4
      + ((-2414120137 : ℝ) / 4375000000 + (1430567172103 : ℝ) / 3076171875000 * Real.sqrt 2) * s ^ 5
      + ((-151543981 : ℝ) / 6562500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_2 s - (1 : ℝ) / 2500 * (s + (839 : ℝ) / 50) * (s + (4051 : ℝ) / 1000) *
      (s + (314 : ℝ) / 125) * ((s + (2687 : ℝ) / 500) ^ 2 + ((5107 : ℝ) / 500) ^ 2) * ((s - (161
      : ℝ) / 50) ^ 2 + ((113 : ℝ) / 500) ^ 2) = ((-498896951292845199943244959 : ℝ) /
      322998046875000000000000 + (1043128844873163313 : ℝ) / 945000000000000 * Real.sqrt 2) +
      ((-1874514417381095445649579 : ℝ) / 1230468750000000000000 + (5115066878981235713 : ℝ) /
      4725000000000000 * Real.sqrt 2) * s + ((-985124213789890311661 : ℝ) / 1640625000000000000 +
      (16853966623385939 : ℝ) / 39375000000000 * Real.sqrt 2) * s ^ 2 + ((-569485059013620313 : ℝ) /
      4921875000000000 + (9881182936908611 : ℝ) / 118125000000000 * Real.sqrt 2) * s ^ 3 +
      ((-432879813012103 : ℝ) / 39375000000000 + (45402215113 : ℝ) / 5468750000 * Real.sqrt 2) *
      s ^ 4
      + ((-2414120137 : ℝ) / 4375000000 + (1430567172103 : ℝ) / 3076171875000 * Real.sqrt 2) * s ^ 5
      + ((-151543981 : ℝ) / 6562500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_2
    ring
  linarith

private def uBeta_spTail3_3 (s : ℝ) : ℝ :=
  ((-347778178944511495769 : ℝ) / 239257812500000000 + (7779763628235171673 : ℝ) / 7031250000000000
    * Real.sqrt 2) + ((-46480565405232521293 : ℝ) / 30761718750000000 + (267017055020326632851 : ℝ)
    / 246093750000000000 * Real.sqrt 2) * s + ((-38115288805142929861 : ℝ) / 61523437500000000 +
    (52771772787983352619 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 + ((-910934700026041099
    : ℝ) / 7690429687500000 + (490837135287336281 : ℝ) / 5859375000000000 * Real.sqrt 2) * s ^ 3 +
    ((-318079284809302813 : ℝ) / 30761718750000000 + (1635797274529 : ℝ) / 196875000000 *
    Real.sqrt 2) * s ^ 4
    + ((-35648149 : ℝ) / 82031250 + (11448454806097 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
    + ((-59343713 : ℝ) / 4921875000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_3 s := by
  have hc0 : 0 ≤ ((-370497718128420247171261043 : ℝ) / 239257812500000000000000 +
      (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-7516313732770582730070853 : ℝ) / 4921875000000000000000 + (267017055020326632851
      : ℝ) / 246093750000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-2369278125517589204329 : ℝ) / 3937500000000000000 + (52771772787983352619 : ℝ) /
      123046875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-57040873565384770561 : ℝ) / 492187500000000000 + (490837135287336281 : ℝ) /
      5859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-5417140862250666883 : ℝ) / 492187500000000000 + (1635797274529 : ℝ) /
      196875000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-28993528243 : ℝ) / 52500000000 + (11448454806097 : ℝ) / 24609375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-454842977 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (4191 : ℝ) / 250) * (s + (506 : ℝ) / 125) * (s + (2509 : ℝ) /
      1000) * ((s + (5377 : ℝ) / 1000) ^ 2 + ((5101 : ℝ) / 500) ^ 2) * ((s - (323 : ℝ) / 100) ^ 2 +
      ((113 : ℝ) / 500) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-370497718128420247171261043 : ℝ) / 239257812500000000000000 +
      (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) + ((-7516313732770582730070853
      : ℝ) / 4921875000000000000000 + (267017055020326632851 : ℝ) / 246093750000000000 *
      Real.sqrt 2) * s + ((-2369278125517589204329 : ℝ) / 3937500000000000000 +
      (52771772787983352619 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-57040873565384770561 : ℝ) / 492187500000000000 + (490837135287336281 : ℝ) /
      5859375000000000 * Real.sqrt 2) * s ^ 3 + ((-5417140862250666883 : ℝ) / 492187500000000000 +
      (1635797274529 : ℝ) / 196875000000 * Real.sqrt 2) * s ^ 4 + ((-28993528243 : ℝ) / 52500000000
      + (11448454806097 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-454842977 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_3 s - (1 : ℝ) / 2500 * (s + (4191 : ℝ) / 250) * (s + (506 : ℝ) / 125) *
      (s + (2509 : ℝ) / 1000) * ((s + (5377 : ℝ) / 1000) ^ 2 + ((5101 : ℝ) / 500) ^ 2) * ((s - (323
      : ℝ) / 100) ^ 2 + ((113 : ℝ) / 500) ^ 2) = ((-370497718128420247171261043 : ℝ) /
      239257812500000000000000 + (7779763628235171673 : ℝ) / 7031250000000000 * Real.sqrt 2) +
      ((-7516313732770582730070853 : ℝ) / 4921875000000000000000 + (267017055020326632851 : ℝ) /
      246093750000000000 * Real.sqrt 2) * s + ((-2369278125517589204329 : ℝ) / 3937500000000000000 +
      (52771772787983352619 : ℝ) / 123046875000000000 * Real.sqrt 2) * s ^ 2 +
      ((-57040873565384770561 : ℝ) / 492187500000000000 + (490837135287336281 : ℝ) /
      5859375000000000 * Real.sqrt 2) * s ^ 3 + ((-5417140862250666883 : ℝ) / 492187500000000000 +
      (1635797274529 : ℝ) / 196875000000 * Real.sqrt 2) * s ^ 4 + ((-28993528243 : ℝ) / 52500000000
      + (11448454806097 : ℝ) / 24609375000000 * Real.sqrt 2) * s ^ 5
      + ((-454842977 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_3
    ring
  linarith

private def uBeta_spTail3_4 (s : ℝ) : ℝ :=
  ((-523030202120058670728479 : ℝ) / 358886718750000000000 + (136468555550965885484743 : ℝ) /
    123046875000000000000 * Real.sqrt 2) + ((-116464869225266652720479 : ℝ) / 76904296875000000000 +
    (669064791373029481812503 : ℝ) / 615234375000000000000 * Real.sqrt 2) * s +
    ((-95475873823768073247203 : ℝ) / 153808593750000000000 + (33046970507453965645789 : ℝ) /
    76904296875000000000 * Real.sqrt 2) * s ^ 2 + ((-912561399382317521 : ℝ) / 7690429687500000 +
    (716826287658212516391 : ℝ) / 8544921875000000000 * Real.sqrt 2) * s ^ 3 + ((-22760293564877143
    : ℝ) / 2197265625000000 + (204639848201 : ℝ) / 24609375000 * Real.sqrt 2) * s ^ 4
    + ((-142880753 : ℝ) / 328125000 + (409013766373 : ℝ) / 878906250000 * Real.sqrt 2) * s ^ 5
    + ((-118934693 : ℝ) / 9843750000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_4_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_4 s := by
  have hc0 : 0 ≤ ((-2282226883359601910458814687 : ℝ) / 1470000000000000000000000 +
      (136468555550965885484743 : ℝ) / 123046875000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-30138248293816565891051999 : ℝ) / 19687500000000000000000 +
      (669064791373029481812503 : ℝ) / 615234375000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-11871188016893412274402609 : ℝ) / 19687500000000000000000 +
      (33046970507453965645789 : ℝ) / 76904296875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-457066913239602008977 : ℝ) / 3937500000000000000 + (716826287658212516391 : ℝ) /
      8544921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-387386404674493663 : ℝ) / 35156250000000000 + (204639848201 : ℝ) / 24609375000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-453426371 : ℝ) / 820312500 + (409013766373 : ℝ) / 878906250000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-455069761 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (16747 : ℝ) / 1000) * (s + (809 : ℝ) / 200) * (s + (2507 : ℝ)
      / 1000) * ((s + (5381 : ℝ) / 1000) ^ 2 + ((10191 : ℝ) / 1000) ^ 2) * ((s - (81 : ℝ) / 25) ^ 2
      + ((9 : ℝ) / 40) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-2282226883359601910458814687 : ℝ) / 1470000000000000000000000 +
      (136468555550965885484743 : ℝ) / 123046875000000000000 * Real.sqrt 2) +
      ((-30138248293816565891051999 : ℝ) / 19687500000000000000000 + (669064791373029481812503 : ℝ)
      / 615234375000000000000 * Real.sqrt 2) * s + ((-11871188016893412274402609 : ℝ) /
      19687500000000000000000 + (33046970507453965645789 : ℝ) / 76904296875000000000 * Real.sqrt 2)
      * s ^ 2 + ((-457066913239602008977 : ℝ) / 3937500000000000000 + (716826287658212516391 : ℝ) /
      8544921875000000000 * Real.sqrt 2) * s ^ 3 + ((-387386404674493663 : ℝ) / 35156250000000000 +
      (204639848201 : ℝ) / 24609375000 * Real.sqrt 2) * s ^ 4
      + ((-453426371 : ℝ) / 820312500 + (409013766373 : ℝ) / 878906250000 * Real.sqrt 2) * s ^ 5
      + ((-455069761 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_4 s - (1 : ℝ) / 2500 * (s + (16747 : ℝ) / 1000) * (s + (809 : ℝ) / 200)
      * (s + (2507 : ℝ) / 1000) * ((s + (5381 : ℝ) / 1000) ^ 2 + ((10191 : ℝ) / 1000) ^ 2) * ((s -
      (81 : ℝ) / 25) ^ 2 + ((9 : ℝ) / 40) ^ 2) = ((-2282226883359601910458814687 : ℝ) /
      1470000000000000000000000 + (136468555550965885484743 : ℝ) / 123046875000000000000 *
      Real.sqrt 2) + ((-30138248293816565891051999 : ℝ) / 19687500000000000000000 +
      (669064791373029481812503 : ℝ) / 615234375000000000000 * Real.sqrt 2) * s +
      ((-11871188016893412274402609 : ℝ) / 19687500000000000000000 + (33046970507453965645789 : ℝ) /
      76904296875000000000 * Real.sqrt 2) * s ^ 2 + ((-457066913239602008977 : ℝ) /
      3937500000000000000 + (716826287658212516391 : ℝ) / 8544921875000000000 * Real.sqrt 2) * s ^ 3
      + ((-387386404674493663 : ℝ) / 35156250000000000 + (204639848201 : ℝ) / 24609375000 *
      Real.sqrt 2) * s ^ 4
      + ((-453426371 : ℝ) / 820312500 + (409013766373 : ℝ) / 878906250000 * Real.sqrt 2) * s ^ 5
      + ((-455069761 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_4
    ring
  linarith

private def uBeta_spTail3_5 (s : ℝ) : ℝ :=
  ((-58994635807682522453025391 : ℝ) / 40374755859375000000000 + (128242637397630690846616709 : ℝ) /
    115356445312500000000000 * Real.sqrt 2) + ((-36477788049104028933819059 : ℝ) /
    24032592773437500000000 + (628678875227321037539241709 : ℝ) / 576782226562500000000000 *
    Real.sqrt 2) * s + ((-29894945019318094969680167 : ℝ) / 48065185546875000000000 +
    (6622348242566333465789 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 +
    ((-182837883752491573 : ℝ) / 1538085937500000 + (553770803690416567151 : ℝ) /
    6591796875000000000 * Real.sqrt 2) * s ^ 3 + ((-9120259060114643 : ℝ) / 878906250000000 +
    (36409872829 : ℝ) / 4375000000 * Real.sqrt 2) * s ^ 4
    + ((-4772297 : ℝ) / 10937500 + (2291265866773 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
    + ((-331061 : ℝ) / 27343750 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_5_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_5 s := by
  have hc0 : 0 ≤ ((-32176848185597460736988395817 : ℝ) / 20671875000000000000000000 +
      (128242637397630690846616709 : ℝ) / 115356445312500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-9441070457021045539088538479 : ℝ) / 6152343750000000000000000 +
      (628678875227321037539241709 : ℝ) / 576782226562500000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-3717518006948889019772577001 : ℝ) / 6152343750000000000000000 +
      (6622348242566333465789 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-91561942796259918581 : ℝ) / 787500000000000000 + (553770803690416567151 : ℝ) /
      6591796875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-19391733067233661 : ℝ) / 1757812500000000 + (36409872829 : ℝ) / 4375000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1210182133 : ℝ) / 2187500000 + (2291265866773 : ℝ) / 4921875000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-5058763 : ℝ) / 218750000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (16731 : ℝ) / 1000) * (s + (2021 : ℝ) / 500) * (s + (501 : ℝ)
      / 200) * ((s + (673 : ℝ) / 125) ^ 2 + ((509 : ℝ) / 50) ^ 2) * ((s - (13 : ℝ) / 4) ^ 2 + ((9
      : ℝ) / 40) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-32176848185597460736988395817 : ℝ) / 20671875000000000000000000 +
      (128242637397630690846616709 : ℝ) / 115356445312500000000000 * Real.sqrt 2) +
      ((-9441070457021045539088538479 : ℝ) / 6152343750000000000000000 +
      (628678875227321037539241709 : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s +
      ((-3717518006948889019772577001 : ℝ) / 6152343750000000000000000 + (6622348242566333465789
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-91561942796259918581 : ℝ) /
      787500000000000000 + (553770803690416567151 : ℝ) / 6591796875000000000 * Real.sqrt 2) * s ^ 3
      + ((-19391733067233661 : ℝ) / 1757812500000000 + (36409872829 : ℝ) / 4375000000 * Real.sqrt 2)
      * s ^ 4
      + ((-1210182133 : ℝ) / 2187500000 + (2291265866773 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-5058763 : ℝ) / 218750000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_5 s - (1 : ℝ) / 2500 * (s + (16731 : ℝ) / 1000) * (s + (2021 : ℝ) /
      500) * (s + (501 : ℝ) / 200) * ((s + (673 : ℝ) / 125) ^ 2 + ((509 : ℝ) / 50) ^ 2) * ((s - (13
      : ℝ) / 4) ^ 2 + ((9 : ℝ) / 40) ^ 2) = ((-32176848185597460736988395817 : ℝ) /
      20671875000000000000000000 + (128242637397630690846616709 : ℝ) / 115356445312500000000000 *
      Real.sqrt 2) + ((-9441070457021045539088538479 : ℝ) / 6152343750000000000000000 +
      (628678875227321037539241709 : ℝ) / 576782226562500000000000 * Real.sqrt 2) * s +
      ((-3717518006948889019772577001 : ℝ) / 6152343750000000000000000 + (6622348242566333465789
      : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-91561942796259918581 : ℝ) /
      787500000000000000 + (553770803690416567151 : ℝ) / 6591796875000000000 * Real.sqrt 2) * s ^ 3
      + ((-19391733067233661 : ℝ) / 1757812500000000 + (36409872829 : ℝ) / 4375000000 * Real.sqrt 2)
      * s ^ 4
      + ((-1210182133 : ℝ) / 2187500000 + (2291265866773 : ℝ) / 4921875000000 * Real.sqrt 2) * s ^ 5
      + ((-5058763 : ℝ) / 218750000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_5
    ring
  linarith

private def uBeta_spTail3_6 (s : ℝ) : ℝ :=
  ((-205377720152676256843055571763 : ℝ) / 140190124511718750000000000 +
    (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) +
    ((-24373661117053083593154361 : ℝ) / 16021728515625000000000 + (87515712211255669274949462833
    : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s + ((-6656394024793593030195431 : ℝ) /
    10681152343750000000000 + (6635334043272430717367 : ℝ) / 15380859375000000000 * Real.sqrt 2) *
    s ^ 2 + ((-183163752929792521 : ℝ) / 1538085937500000 + (184854450479112544651 : ℝ) /
    2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-888261547998941 : ℝ) / 85449218750000 +
    (81988687481 : ℝ) / 9843750000 * Real.sqrt 2) * s ^ 4
    + ((-143457067 : ℝ) / 328125000 + (286507160809 : ℝ) / 615234375000 * Real.sqrt 2) * s ^ 5
    + ((-119429227 : ℝ) / 9843750000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_6_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_6 s := by
  have hc0 : 0 ≤ ((-28002611565498685066232294982539 : ℝ) / 17944335937500000000000000000 +
      (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-1577339671151264658130107229 : ℝ) / 1025390625000000000000000 +
      (87515712211255669274949462833 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-206963557441545165219613167 : ℝ) / 341796875000000000000000 +
      (6635334043272430717367 : ℝ) / 15380859375000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-22927589499161921843 : ℝ) / 196875000000000000 + (184854450479112544651 : ℝ) /
      2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-120796966574247573 : ℝ) / 10937500000000000 + (81988687481 : ℝ) / 9843750000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-1162769017 : ℝ) / 2100000000 + (286507160809 : ℝ) / 615234375000 * Real.sqrt 2)
      :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-455507579 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (8357 : ℝ) / 500) * (s + (4039 : ℝ) / 1000) * (s + (1251 : ℝ)
      / 500) * ((s + (1347 : ℝ) / 250) ^ 2 + ((1271 : ℝ) / 125) ^ 2) * ((s - (163 : ℝ) / 50) ^ 2 +
      ((9 : ℝ) / 40) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-28002611565498685066232294982539 : ℝ) / 17944335937500000000000000000 +
      (17853728980899441291043212833 : ℝ) / 16021728515625000000000000 * Real.sqrt 2) +
      ((-1577339671151264658130107229 : ℝ) / 1025390625000000000000000 +
      (87515712211255669274949462833 : ℝ) / 80108642578125000000000000 * Real.sqrt 2) * s +
      ((-206963557441545165219613167 : ℝ) / 341796875000000000000000 + (6635334043272430717367 : ℝ)
      / 15380859375000000000 * Real.sqrt 2) * s ^ 2 + ((-22927589499161921843 : ℝ) /
      196875000000000000 + (184854450479112544651 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3
      + ((-120796966574247573 : ℝ) / 10937500000000000 + (81988687481 : ℝ) / 9843750000 *
      Real.sqrt 2) * s ^ 4
      + ((-1162769017 : ℝ) / 2100000000 + (286507160809 : ℝ) / 615234375000 * Real.sqrt 2) * s ^ 5
      + ((-455507579 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_6 s - (1 : ℝ) / 2500 * (s + (8357 : ℝ) / 500) * (s + (4039 : ℝ) / 1000)
      * (s + (1251 : ℝ) / 500) * ((s + (1347 : ℝ) / 250) ^ 2 + ((1271 : ℝ) / 125) ^ 2) * ((s - (163
      : ℝ) / 50) ^ 2 + ((9 : ℝ) / 40) ^ 2) = ((-28002611565498685066232294982539 : ℝ) /
      17944335937500000000000000000 + (17853728980899441291043212833 : ℝ) /
      16021728515625000000000000 * Real.sqrt 2) + ((-1577339671151264658130107229 : ℝ) /
      1025390625000000000000000 + (87515712211255669274949462833 : ℝ) / 80108642578125000000000000 *
      Real.sqrt 2) * s + ((-206963557441545165219613167 : ℝ) / 341796875000000000000000 +
      (6635334043272430717367 : ℝ) / 15380859375000000000 * Real.sqrt 2) * s ^ 2 +
      ((-22927589499161921843 : ℝ) / 196875000000000000 + (184854450479112544651 : ℝ) /
      2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-120796966574247573 : ℝ) / 10937500000000000 +
      (81988687481 : ℝ) / 9843750000 * Real.sqrt 2) * s ^ 4
      + ((-1162769017 : ℝ) / 2100000000 + (286507160809 : ℝ) / 615234375000 * Real.sqrt 2) * s ^ 5
      + ((-455507579 : ℝ) / 19687500000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_6
    ring
  linarith

private def uBeta_spTail3_7 (s : ℝ) : ℝ :=
  ((-1313229477301755856033905346373 : ℝ) / 894069671630859375000000000 +
    (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) +
    ((-654346128867559655170819 : ℝ) / 429153442382812500000 + (32893281526579038400506535171 : ℝ) /
    30040740966796875000000000 * Real.sqrt 2) * s + ((-267970493134603069324211 : ℝ) /
    429153442382812500000 + (949764503625326750789 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 2
    + ((-2912537915950261 : ℝ) / 24414062500000 + (185119307538675880019 : ℝ) / 2197265625000000000
    * Real.sqrt 2) * s ^ 3 + ((-9152553751949063 : ℝ) / 878906250000000 + (234443886079 : ℝ) /
    28125000000 * Real.sqrt 2) * s ^ 4
    + ((-2566879 : ℝ) / 5859375 + (1637750964847 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
    + ((-8548321 : ℝ) / 703125000 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
    + (4607 : ℝ) / 7875000 * Real.sqrt 2 * s ^ 7

private theorem uBeta_spTail3_7_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ uBeta_spTail3_7 s := by
  have hc0 : 0 ≤ ((-89524629243895673578351338652247 : ℝ) / 57220458984375000000000000000 +
      (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc1 : 0 ≤ ((-84705178224693668502261707 : ℝ) / 54931640625000000000000 +
      (32893281526579038400506535171 : ℝ) / 30040740966796875000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc2 : 0 ≤ ((-66663248464025260263326141 : ℝ) / 109863281250000000000000 +
      (949764503625326750789 : ℝ) / 2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc3 : 0 ≤ ((-182260728463701889 : ℝ) / 1562500000000000 + (185119307538675880019 : ℝ) /
      2197265625000000000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc4 : 0 ≤ ((-38872537437238127 : ℝ) / 3515625000000000 + (234443886079 : ℝ) / 28125000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc5 : 0 ≤ ((-2078167183 : ℝ) / 3750000000 + (1637750964847 : ℝ) / 3515625000000 *
      Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc6 : 0 ≤ ((-8137973 : ℝ) / 351562500 + (26959 : ℝ) / 1125000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hc7 : 0 ≤ ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) :=
    qsqrt2_nonneg_of_nonneg (by norm_num) (by norm_num)
  have hF : 0 ≤ (1 : ℝ) / 2500 * (s + (8349 : ℝ) / 500) * (s + (1009 : ℝ) / 250) * (s + (5 : ℝ) / 2)
      * ((s + (5391 : ℝ) / 1000) ^ 2 + ((10157 : ℝ) / 1000) ^ 2) * ((s - (327 : ℝ) / 100) ^ 2 + ((28
      : ℝ) / 125) ^ 2) := by
    positivity
  have hrem : 0 ≤ ((-89524629243895673578351338652247 : ℝ) / 57220458984375000000000000000 +
      (319573180975021892370660901 : ℝ) / 286102294921875000000000 * Real.sqrt 2) +
      ((-84705178224693668502261707 : ℝ) / 54931640625000000000000 + (32893281526579038400506535171
      : ℝ) / 30040740966796875000000000 * Real.sqrt 2) * s + ((-66663248464025260263326141 : ℝ) /
      109863281250000000000000 + (949764503625326750789 : ℝ) / 2197265625000000000 * Real.sqrt 2) *
      s ^ 2 + ((-182260728463701889 : ℝ) / 1562500000000000 + (185119307538675880019 : ℝ) /
      2197265625000000000 * Real.sqrt 2) * s ^ 3 + ((-38872537437238127 : ℝ) / 3515625000000000 +
      (234443886079 : ℝ) / 28125000000 * Real.sqrt 2) * s ^ 4
      + ((-2078167183 : ℝ) / 3750000000 + (1637750964847 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-8137973 : ℝ) / 351562500 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    positivity
  have hdiff : uBeta_spTail3_7 s - (1 : ℝ) / 2500 * (s + (8349 : ℝ) / 500) * (s + (1009 : ℝ) / 250)
      * (s + (5 : ℝ) / 2) * ((s + (5391 : ℝ) / 1000) ^ 2 + ((10157 : ℝ) / 1000) ^ 2) * ((s - (327
      : ℝ) / 100) ^ 2 + ((28 : ℝ) / 125) ^ 2) = ((-89524629243895673578351338652247 : ℝ) /
      57220458984375000000000000000 + (319573180975021892370660901 : ℝ) / 286102294921875000000000 *
      Real.sqrt 2) + ((-84705178224693668502261707 : ℝ) / 54931640625000000000000 +
      (32893281526579038400506535171 : ℝ) / 30040740966796875000000000 * Real.sqrt 2) * s +
      ((-66663248464025260263326141 : ℝ) / 109863281250000000000000 + (949764503625326750789 : ℝ) /
      2197265625000000000 * Real.sqrt 2) * s ^ 2 + ((-182260728463701889 : ℝ) / 1562500000000000 +
      (185119307538675880019 : ℝ) / 2197265625000000000 * Real.sqrt 2) * s ^ 3 +
      ((-38872537437238127 : ℝ) / 3515625000000000 + (234443886079 : ℝ) / 28125000000 * Real.sqrt 2)
      * s ^ 4
      + ((-2078167183 : ℝ) / 3750000000 + (1637750964847 : ℝ) / 3515625000000 * Real.sqrt 2) * s ^ 5
      + ((-8137973 : ℝ) / 351562500 + (26959 : ℝ) / 1125000 * Real.sqrt 2) * s ^ 6
      + ((-1 : ℝ) / 2500 + (4607 : ℝ) / 7875000 * Real.sqrt 2) * s ^ 7 := by
    unfold uBeta_spTail3_7
    ring
  linarith

private theorem u_spTail3_bern (v s : ℝ) :
    uSpTailB 3 (1 / 2 + 47 / 2500 * v) s = (1 - v) ^ 7 * uBeta_spTail3_0 s
      + 7 * v * (1 - v) ^ 6 * uBeta_spTail3_1 s + 21 * v ^ 2 * (1 - v) ^ 5 * uBeta_spTail3_2 s
      + 35 * v ^ 3 * (1 - v) ^ 4 * uBeta_spTail3_3 s + 35 * v ^ 4 * (1 - v) ^ 3 * uBeta_spTail3_4 s
      + 21 * v ^ 5 * (1 - v) ^ 2 * uBeta_spTail3_5 s + 7 * v ^ 6 * (1 - v) * uBeta_spTail3_6 s
      + v ^ 7 * uBeta_spTail3_7 s
      := by
  unfold uSpTailB bernB0 bernB1 bernB2 bernB3 uTail_c0 uTail_c1 uTail_c2 uTail_c3 uPhiA_c0 uPhiA_c1
    uPhiA_c2 uPhiA_c3 uPhiB_c0 uPhiB_c1 uPhiB_c2 uPhiB_c3 uBeta_spTail3_0 uBeta_spTail3_1
    uBeta_spTail3_2 uBeta_spTail3_3 uBeta_spTail3_4 uBeta_spTail3_5 uBeta_spTail3_6 uBeta_spTail3_7
  ring

private theorem u_spTail3_nonneg {a s : ℝ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hs : 0 ≤ s) : 0 ≤ uSpTailB 3 a s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := uniformStrip_param ha0 ha1
  rw [u_spTail3_bern]
  exact bernstein7_nonneg hv0 hv1
    (uBeta_spTail3_0_nonneg hs) (uBeta_spTail3_1_nonneg hs) (uBeta_spTail3_2_nonneg hs)
    (uBeta_spTail3_3_nonneg hs) (uBeta_spTail3_4_nonneg hs) (uBeta_spTail3_5_nonneg hs)
    (uBeta_spTail3_6_nonneg hs) (uBeta_spTail3_7_nonneg hs)

end UniformCases

/-! ## G. Uniform scalar and spinning positivity, and the headline theorem -/

section UniformLambda7Theorem

/-- **Uniform scalar positivity:** for every `Δ_σ` in the strip, every unitary scalar block with
`Δ ≥ 38 / 25` has nonnegative `ising3dDualAlpha7` pairing. -/
theorem uniform_scalar_nonneg {a Δ : ℝ} (ha0 : uniformStripLo ≤ a) (ha1 : a ≤ uniformStripHi)
    (hΔ : (38 : ℝ) / 25 ≤ Δ) (B : Unitary3DBlockData7 a Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7 j * B.crossingVec j := by
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7
    (b2_lo := (21 : ℝ) / 20)
  · exact casimir3d_b2_scalar_ge_21_div_20 (by linarith)
  · rw [uRadialBasisVec3D7_pair_eq]
    set s : ℝ := Δ - (38 : ℝ) / 25 with hs_def
    have hs : 0 ≤ s := by linarith
    have hDs : Δ = (38 : ℝ) / 25 + s := by linarith
    have hC2 : casimir3d Δ 0 = ((38 : ℝ) / 25 + s) * ((38 : ℝ) / 25 + s - 3) := by
      unfold casimir3d; rw [hDs]; norm_num
    rw [hC2, hDs]
    exact u_scPair_nonneg ha0 ha1 hs
  · intro t ht
    rw [uRadialBasisVec3D7_tail_eq]
    set s : ℝ := Δ - (38 : ℝ) / 25 with hs_def
    set q : ℝ := s + t with hq_def
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (88 : ℝ) / 25 + q := by linarith
    have hC2 : casimir3d Δ 0 = ((38 : ℝ) / 25 + s) * ((38 : ℝ) / 25 + s - 3) := by
      unfold casimir3d; have hDs : Δ = (38 : ℝ) / 25 + s := by linarith
      rw [hDs]; norm_num
    rw [hC2, hp]
    refine cubic_bernstein_nonneg
      (L := ((38 : ℝ) / 25) * ((38 : ℝ) / 25 - 3))
      (U := ((38 : ℝ) / 25 + q) * ((38 : ℝ) / 25 + q - 3))
      (by nlinarith) (by nlinarith) ?_ ?_ ?_ ?_
    · exact u_scTail0_nonneg ha0 ha1 hq
    · exact u_scTail1_nonneg ha0 ha1 hq
    · exact u_scTail2_nonneg ha0 ha1 hq
    · exact u_scTail3_nonneg ha0 ha1 hq

/-- **Uniform spinning positivity:** for every `Δ_σ` in the strip, every unitary spinning block
(`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) has nonnegative `ising3dDualAlpha7` pairing. -/
theorem uniform_spinning_nonneg {a Δ : ℝ} {ℓ : ℕ} (ha0 : uniformStripLo ≤ a)
    (ha1 : a ≤ uniformStripHi) (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 a Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7 j * B.crossingVec j := by
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [uRadialBasisVec3D7_pair_eq]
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
    · exact u_spPair0_nonneg ha0 ha1 hx
    · exact u_spPair1_nonneg ha0 ha1 hx
    · exact u_spPair2_nonneg ha0 ha1 hx
    · exact u_spPair3_nonneg ha0 ha1 hx
  · intro t ht
    rw [uRadialBasisVec3D7_tail_eq]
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
    · exact u_spTail0_nonneg ha0 ha1 hq
    · exact u_spTail1_nonneg ha0 ha1 hq
    · exact u_spTail2_nonneg ha0 ha1 hq
    · exact u_spTail3_nonneg ha0 ha1 hq

/-- **Headline: uniform `Δ_σ` strip for the `Λ = 7` 3D bootstrap (`Δ_ε < 1.52`, `ν < 0.6757`).**
For every external dimension `1 / 2 ≤ Δ_σ ≤ 5188 / 10000`, every unitary 3D `SO(4, 1)`
crossing-equation solution at derivative order `Λ = 7` (all even spins, infinite radial
expansions) contains a scalar primary `ε` with `Δ_ε < 38 / 25` and
`ν = 1 / (3 - Δ_ε) < 25 / 37`. -/
theorem bootstrap3d_lambda7_uniform_strip_gap_and_nu_bound {a : ℝ}
    (ha0 : uniformStripLo ≤ a) (ha1 : a ≤ uniformStripHi) (S : Unitary3DCrossingSolution7 a) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧
      1 / (3 - S.dim i) < (25 : ℝ) / 37 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt ising3dDualAlpha7
    (uniform_identity_pos ha0 ha1)
    (fun Δ B hΔ => uniform_scalar_nonneg ha0 ha1 hΔ B)
    (fun Δ ℓ B hℓ _ hΔ => uniform_spinning_nonneg ha0 ha1 hℓ hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

/-- **3D Ising error band:** the bound holds for every `Δ_σ` within `10⁻⁵` of the 3D Ising
estimate `0.5181489`, so it does not depend on the last digits of that estimate. -/
theorem bootstrap3d_lambda7_ising_band_gap_and_nu_bound {a : ℝ}
    (ha : |a - 5181489 / 10000000| ≤ 1 / 100000) (S : Unitary3DCrossingSolution7 a) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧
      1 / (3 - S.dim i) < (25 : ℝ) / 37 := by
  have h := abs_le.mp ha
  refine bootstrap3d_lambda7_uniform_strip_gap_and_nu_bound ?_ ?_ S
  · unfold uniformStripLo; linarith [h.1]
  · unfold uniformStripHi; linarith [h.2]

/-- The single-point theorem `bootstrap3d_ising_lambda7_gap_and_nu_bound` is the special case
`Δ_σ = 51815 / 100000` of the strip theorem. -/
theorem ising3dDeltaSigma_mem_uniformStrip :
    uniformStripLo ≤ ising3dDeltaSigma ∧ ising3dDeltaSigma ≤ uniformStripHi := by
  unfold uniformStripLo uniformStripHi ising3dDeltaSigma
  constructor <;> norm_num

/-- **Free-field endpoint:** the strip includes the free value `Δ_σ = 1 / 2`. -/
theorem bootstrap3d_lambda7_free_endpoint_gap_and_nu_bound
    (S : Unitary3DCrossingSolution7 (1 / 2)) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧
      1 / (3 - S.dim i) < (25 : ℝ) / 37 :=
  bootstrap3d_lambda7_uniform_strip_gap_and_nu_bound (by unfold uniformStripLo; norm_num)
    (by unfold uniformStripHi; norm_num) S

end UniformLambda7Theorem

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
