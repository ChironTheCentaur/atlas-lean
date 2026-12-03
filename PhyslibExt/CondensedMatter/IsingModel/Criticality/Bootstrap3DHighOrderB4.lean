/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder

/-!
# `Λ = 7` 3D Bootstrap with the Exact Level-4 Coefficient `b_4`: `Δ_ε < 73 / 50`

`Bootstrap3DHighOrder` proves, for every unitary `Λ = 7` (10-component) 3D `SO(4, 1)` crossing
solution at `Δ_σ = 51815 / 100000`, that some scalar has `Δ_ε < 38 / 25 = 1.52`. Its blocks
(`Unitary3DBlockData7`) fix the first radial ratio `c_1 = b_2(Δ, ℓ) c_0` and only ask `c_k ≥ 0`
for `k ≥ 2`. This module adds the next ratio:

* `casimir3d_b4 Δ ℓ`, the closed-form level-4 radial ratio `c_2 / c_0` of a 3D block;
* `Unitary3DBlockData7B4` and `Unitary3DCrossingSolution7B4`, the same objects with the extra
  hypothesis `c_2 = b_4(Δ, ℓ) c_0`;
* `Unitary3DBlockData7B4.functional_nonneg_of_triple_and_tail`: a functional is nonnegative on such
  a block once the exact `(k = 0, 1, 2)` combination is nonnegative and the radial tail from
  `Δ + 6` is nonnegative. No sign is needed at `Δ + 2` or `Δ + 4`.

With a new rational functional `ising3dDualAlpha7B4` it proves, for every
`Unitary3DCrossingSolution7B4` at `Δ_σ = 51815 / 100000`:

* **`Δ_ε < 73 / 50` (`1.46`)**
* **`ν = 1 / (3 - Δ_ε) < 50 / 77` (`≈ 0.64935`)**

## Method

Scalars use the exact triple: after multiplying by the positive denominator
`2 (Δ + 1)(Δ + 3)(2Δ - 1)(2Δ + 1)` of `b_2(Δ, 0)` and `b_4(Δ, 0)` it is a polynomial of degree
`11` in `s = Δ - 73 / 50`. The scalar tail uses the cubic Bernstein reduction in `C_2` on
`[-9/4, C_2(73/50) + q²]`, which contains `C_2(Δ)` for every `Δ ∈ [73/50, 73/50 + q]`. Spinning
blocks keep the paired `(k = 0, 1)` reduction of `Bootstrap3DHighOrder` with `b_2 ≥ 1`; spins `2`
and `4` use their exact Casimir, spins `ℓ ≥ 6` the bracket in `Δ - 7`. This leaves `23`
univariate test polynomials with coefficients in `ℚ(√2)`. Each is certified as in the earlier
`Λ = 7` modules: replace `√2` coefficientwise by a twelve-digit rational bound, then show the
resulting rational polynomial is nonnegative on a few explicit subintervals (all Bernstein
coefficients nonnegative, `42` subintervals in total) and on a final ray (all coefficients of the
expansion about its left end nonnegative). No grid in `Δ` or in the spin is used.

The functional was found by a floating-point linear program over exactly these families (the
program is not part of the proof). The program becomes infeasible near `Δ_gap ≈ 1.4575`, so
`73 / 50` is close to the limit of these reductions.

## Scope note

As in `Bootstrap3DHighOrder`, every theorem is an exact consequence of the unitary 3D `SO(4, 1)`
radial-block crossing-equation hypotheses, here packaged in `Unitary3DCrossingSolution7B4`. The
formula `casimir3d_b4` enters only through the hypothesis `hc2_eq`, just as `casimir3d_b2` enters
through `hc1_eq`; its derivation from the Casimir equation is recorded in its docstring and is not
formalised here. Nothing here derives conformal invariance or the scaling limit of the lattice
`ℤ³` Ising model.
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

section B4SqrtTwo

/-- Twelve-digit rational lower bound `141421356237 / 10¹¹ < √2`. -/
theorem hb_sqrt_two_gt : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Twelve-digit rational upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem hb_sqrt_two_lt : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Sign certificate for `A + B √2` with `B ≥ 0`, checked against the lower bound of `√2`. -/
theorem hb_qsqrt2_nonneg_of_nonneg {A B : ℝ} (hB : 0 ≤ B)
    (h : 0 ≤ A + B * ((141421356237 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonneg_left hb_sqrt_two_gt.le hB
  linarith

/-- Sign certificate for `A + B √2` with `B ≤ 0`, checked against the upper bound of `√2`. -/
theorem hb_qsqrt2_nonneg_of_nonpos {A B : ℝ} (hB : B ≤ 0)
    (h : 0 ≤ A + B * ((141421356238 : ℝ) / 100000000000)) : 0 ≤ A + B * Real.sqrt 2 := by
  have := mul_le_mul_of_nonpos_left hb_sqrt_two_lt.le hB
  linarith

end B4SqrtTwo

/-! ## B. `Δ_σ`-independent transverse radial derivatives

The transverse slices `G₂, G₄, G₆` of the radial basis function do not depend on the external
dimension. The private helpers of `Bootstrap3DHighOrder` are restated here verbatim. -/

section B4Radial

private def hbG2R_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def hbG2R_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def hbG2R_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def hbG2R_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def hbG2R_4 (C2 p : ℝ) : ℝ :=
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

private def hbG2R_5 (C2 p : ℝ) : ℝ :=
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

private lemma hbCas3d_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff hbG2R_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff hbG2R_0 hbG2R_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff hbG2R_0 hbG2R_1 hbG2R_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff hbG2R_0 hbG2R_1 hbG2R_2 hbG2R_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff hbG2R_1 hbG2R_2 hbG2R_3 hbG2R_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = hbG2R_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff hbG2R_2 hbG2R_3 hbG2R_4 hbG2R_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def hbG4R_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def hbG4R_1 (C2 p : ℝ) : ℝ :=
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

private def hbG4R_2 (C2 p : ℝ) : ℝ :=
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

private def hbG4R_3 (C2 p : ℝ) : ℝ :=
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

private lemma hbCas3d_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := hbCas3d_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff hbG2R_0 hbG2R_1 hbG2R_2 hbG4R_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff hbG2R_0 hbG2R_1 hbG2R_2 hbG2R_3 hbG4R_0 hbG4R_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff hbG2R_1 hbG2R_2 hbG2R_3 hbG2R_4 hbG4R_0 hbG4R_1 hbG4R_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = hbG4R_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff hbG2R_2 hbG2R_3 hbG2R_4 hbG2R_5 hbG4R_0 hbG4R_1 hbG4R_2 hbG4R_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def hbG6R_0 (C2 p : ℝ) : ℝ :=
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

private def hbG6R_1 (C2 p : ℝ) : ℝ :=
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

private lemma hbCas3d_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = hbG6R_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = hbG6R_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := hbCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := hbCas3d_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = hbG6R_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold hbG2R_1 hbG2R_2 hbG4R_0 hbG4R_1 hbG4R_2 hbG6R_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = hbG6R_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold hbG2R_2 hbG2R_3 hbG4R_0 hbG4R_1 hbG4R_2 hbG4R_3 hbG6R_0 hbG6R_1; ring
  exact ⟨h0, h1⟩

end B4Radial

/-! ## C. Exact `ℚ(√2)[Δ_σ, C_2, p]` form of the `Λ = 7` radial basis vector -/

section B4Basis

/-- `A`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_0 (a _C2 _p : ℝ) : ℝ :=
  (-4 : ℝ) * a

/-- `B`-part of component `0` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_0 (_a _C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

/-- `A`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_1 (a _C2 p : ℝ) : ℝ :=
  (-4 : ℝ) * p ^ 2 - (16 : ℝ) / 3 * a - (16 : ℝ) * a * p ^ 2 + (16 : ℝ) * a ^ 2
    - (32 : ℝ) / 3 * a ^ 3

/-- `B`-part of component `1` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_1 (a _C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 3 * p + (8 : ℝ) / 3 * p ^ 3 - (4 : ℝ) * a * p + (16 : ℝ) * a ^ 2 * p

/-- `A`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_2 (a _C2 p : ℝ) : ℝ :=
  (-41 : ℝ) / 3 * p ^ 2 - (16 : ℝ) / 3 * p ^ 4 - (64 : ℝ) / 5 * a - (140 : ℝ) / 3 * a * p ^ 2
    - (32 : ℝ) / 3 * a * p ^ 4 + (160 : ℝ) / 3 * a ^ 2 + (32 : ℝ) * a ^ 2 * p ^ 2
    - (224 : ℝ) / 3 * a ^ 3 - (128 : ℝ) / 3 * a ^ 3 * p ^ 2 + (128 : ℝ) / 3 * a ^ 4
    - (128 : ℝ) / 15 * a ^ 5

/-- `B`-part of component `2` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_2 (a _C2 p : ℝ) : ℝ :=
  (107 : ℝ) / 20 * p + (34 : ℝ) / 3 * p ^ 3 + (16 : ℝ) / 15 * p ^ 5 - (11 : ℝ) * a * p
    + (16 : ℝ) / 3 * a * p ^ 3 + (184 : ℝ) / 3 * a ^ 2 * p + (64 : ℝ) / 3 * a ^ 2 * p ^ 3
    - (160 : ℝ) / 3 * a ^ 3 * p + (64 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_3 (a _C2 p : ℝ) : ℝ :=
  (-1391 : ℝ) / 30 * p ^ 2 - (32 : ℝ) * p ^ 4 - (32 : ℝ) / 15 * p ^ 6 - (256 : ℝ) / 7 * a
    - (6526 : ℝ) / 45 * a * p ^ 2 - (176 : ℝ) / 3 * a * p ^ 4 - (128 : ℝ) / 45 * a * p ^ 6
    + (896 : ℝ) / 5 * a ^ 2 + (152 : ℝ) * a ^ 2 * p ^ 2 - (14848 : ℝ) / 45 * a ^ 3
    - (2528 : ℝ) / 9 * a ^ 3 * p ^ 2 - (256 : ℝ) / 9 * a ^ 3 * p ^ 4 + (896 : ℝ) / 3 * a ^ 4
    + (128 : ℝ) * a ^ 4 * p ^ 2 - (1280 : ℝ) / 9 * a ^ 5 - (512 : ℝ) / 15 * a ^ 5 * p ^ 2
    + (512 : ℝ) / 15 * a ^ 6 - (1024 : ℝ) / 315 * a ^ 7

/-- `B`-part of component `3` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_3 (a _C2 p : ℝ) : ℝ :=
  (835 : ℝ) / 56 * p + (1963 : ℝ) / 45 * p ^ 3 + (80 : ℝ) / 9 * p ^ 5 + (64 : ℝ) / 315 * p ^ 7
    - (983 : ℝ) / 30 * a * p + (88 : ℝ) / 3 * a * p ^ 3 + (32 : ℝ) / 5 * a * p ^ 5
    + (9754 : ℝ) / 45 * a ^ 2 * p + (944 : ℝ) / 9 * a ^ 2 * p ^ 3 + (128 : ℝ) / 15 * a ^ 2 * p ^ 5
    - (296 : ℝ) * a ^ 3 * p - (128 : ℝ) / 3 * a ^ 3 * p ^ 3 + (224 : ℝ) * a ^ 4 * p
    + (256 : ℝ) / 9 * a ^ 4 * p ^ 3 - (384 : ℝ) / 5 * a ^ 5 * p + (512 : ℝ) / 45 * a ^ 6 * p

/-- `A`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_4 (a C2 p : ℝ) : ℝ :=
  (18 : ℝ) * p ^ 2 - (4 : ℝ) * C2 - (16 : ℝ) * a + (8 : ℝ) * a * p ^ 2 - (8 : ℝ) * a * C2
    + (16 : ℝ) * a ^ 2

/-- `B`-part of component `4` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_4 (a C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * p - (4 : ℝ) * p ^ 3 + (4 : ℝ) * C2 * p - (22 : ℝ) * a * p

/-- `A`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_5 (a C2 p : ℝ) : ℝ :=
  (427 : ℝ) / 3 * p ^ 2 + (128 : ℝ) / 3 * p ^ 4 - (32 : ℝ) * C2 - (24 : ℝ) * C2 * p ^ 2
    - (128 : ℝ) * a - (28 : ℝ) / 3 * a * p ^ 2 + (32 : ℝ) * a * p ^ 4 - (176 : ℝ) / 3 * a * C2
    - (32 : ℝ) * a * C2 * p ^ 2 + (832 : ℝ) / 3 * a ^ 2 + (176 : ℝ) * a ^ 2 * p ^ 2
    - (192 : ℝ) * a ^ 3 + (64 : ℝ) / 3 * a ^ 3 * p ^ 2 - (64 : ℝ) / 3 * a ^ 3 * C2
    + (128 : ℝ) / 3 * a ^ 4

/-- `B`-part of component `5` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_5 (a C2 p : ℝ) : ℝ :=
  (-29 : ℝ) / 4 * p - (170 : ℝ) / 3 * p ^ 3 - (16 : ℝ) / 3 * p ^ 5 + (122 : ℝ) / 3 * C2 * p
    + (16 : ℝ) / 3 * C2 * p ^ 3 - (199 : ℝ) * a * p - (272 : ℝ) / 3 * a * p ^ 3
    + (24 : ℝ) * a * C2 * p + (196 : ℝ) * a ^ 2 * p - (32 : ℝ) * a ^ 2 * p ^ 3
    + (32 : ℝ) * a ^ 2 * C2 * p - (304 : ℝ) / 3 * a ^ 3 * p

/-- `A`-part of component `6` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_6 (a C2 p : ℝ) : ℝ :=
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
def hbBasisB_6 (a C2 p : ℝ) : ℝ :=
  (-879 : ℝ) / 16 * p - (13681 : ℝ) / 30 * p ^ 3 - (304 : ℝ) / 3 * p ^ 5 - (32 : ℝ) / 15 * p ^ 7
    + (8431 : ℝ) / 30 * C2 * p + (244 : ℝ) / 3 * C2 * p ^ 3 + (32 : ℝ) / 15 * C2 * p ^ 5
    - (25009 : ℝ) / 20 * a * p - (2636 : ℝ) / 3 * a * p ^ 3 - (1424 : ℝ) / 15 * a * p ^ 5
    + (234 : ℝ) * a * C2 * p + (160 : ℝ) / 3 * a * C2 * p ^ 3 + (2002 : ℝ) * a ^ 2 * p
    - (112 : ℝ) / 3 * a ^ 2 * p ^ 3 - (128 : ℝ) / 3 * a ^ 2 * p ^ 5 + (848 : ℝ) / 3 * a ^ 2 * C2 * p
    + (128 : ℝ) / 3 * a ^ 2 * C2 * p ^ 3 - (5672 : ℝ) / 3 * a ^ 3 * p
    - (640 : ℝ) / 3 * a ^ 3 * p ^ 3 - (64 : ℝ) / 3 * a ^ 3 * C2 * p + (2096 : ℝ) / 3 * a ^ 4 * p
    - (128 : ℝ) / 3 * a ^ 4 * p ^ 3 + (128 : ℝ) / 3 * a ^ 4 * C2 * p - (576 : ℝ) / 5 * a ^ 5 * p

/-- `A`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_7 (a C2 p : ℝ) : ℝ :=
  (643 : ℝ) / 8 * p ^ 2 - (14 : ℝ) * p ^ 4 - (19 : ℝ) * C2 + (18 : ℝ) * C2 * p ^ 2
    - (4 : ℝ) * C2 ^ 2 - (64 : ℝ) * a - (55 : ℝ) / 2 * a * p ^ 2 - (4 : ℝ) * a * p ^ 4
    - (34 : ℝ) * a * C2 + (8 : ℝ) * a * C2 * p ^ 2 - (4 : ℝ) * a * C2 ^ 2 + (96 : ℝ) * a ^ 2
    - (32 : ℝ) * a ^ 2 * p ^ 2 + (32 : ℝ) * a ^ 2 * C2 - (32 : ℝ) * a ^ 3

/-- `B`-part of component `7` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisB_7 (a C2 p : ℝ) : ℝ :=
  (-255 : ℝ) / 32 * p - (31 : ℝ) / 4 * p ^ 3 + (2 : ℝ) * p ^ 5 + (21 : ℝ) / 2 * C2 * p
    - (4 : ℝ) * C2 * p ^ 3 + (2 : ℝ) * C2 ^ 2 * p - (821 : ℝ) / 8 * a * p + (26 : ℝ) * a * p ^ 3
    - (26 : ℝ) * a * C2 * p + (72 : ℝ) * a ^ 2 * p

/-- `A`-part of component `8` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_8 (a C2 p : ℝ) : ℝ :=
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
def hbBasisB_8 (a C2 p : ℝ) : ℝ :=
  (-12819 : ℝ) / 64 * p - (12127 : ℝ) / 24 * p ^ 3 + (42 : ℝ) * p ^ 5 + (8 : ℝ) / 3 * p ^ 7
    + (1345 : ℝ) / 4 * C2 * p - (254 : ℝ) / 3 * C2 * p ^ 3 - (16 : ℝ) / 3 * C2 * p ^ 5
    + (139 : ℝ) / 3 * C2 ^ 2 * p + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3 - (107603 : ℝ) / 48 * a * p
    - (1201 : ℝ) / 3 * a * p ^ 3 + (268 : ℝ) / 3 * a * p ^ 5 - (147 : ℝ) * a * C2 * p
    - (352 : ℝ) / 3 * a * C2 * p ^ 3 + (28 : ℝ) * a * C2 ^ 2 * p + (30097 : ℝ) / 12 * a ^ 2 * p
    - (50 : ℝ) / 3 * a ^ 2 * p ^ 3 + (16 : ℝ) * a ^ 2 * p ^ 5 + (284 : ℝ) * a ^ 2 * C2 * p
    - (32 : ℝ) * a ^ 2 * C2 * p ^ 3 + (16 : ℝ) * a ^ 2 * C2 ^ 2 * p - (1415 : ℝ) * a ^ 3 * p
    + (464 : ℝ) / 3 * a ^ 3 * p ^ 3 - (464 : ℝ) / 3 * a ^ 3 * C2 * p + (832 : ℝ) / 3 * a ^ 4 * p

/-- `A`-part of component `9` of `radialBasisVec3D7 a C2 p` (`= A + B √2`). -/
def hbBasisA_9 (a C2 p : ℝ) : ℝ :=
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
def hbBasisB_9 (a C2 p : ℝ) : ℝ :=
  (-16075 : ℝ) / 384 * p + (107 : ℝ) / 16 * p ^ 3 + (118 : ℝ) / 9 * p ^ 5 - (4 : ℝ) / 9 * p ^ 7
    + (2549 : ℝ) / 144 * C2 * p - (445 : ℝ) / 18 * C2 * p ^ 3 + (4 : ℝ) / 3 * C2 * p ^ 5
    + (209 : ℝ) / 18 * C2 ^ 2 * p - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3 + (4 : ℝ) / 9 * C2 ^ 3 * p
    - (14603 : ℝ) / 32 * a * p + (911 : ℝ) / 6 * a * p ^ 3 - (10 : ℝ) * a * p ^ 5
    - (639 : ℝ) / 4 * a * C2 * p + (20 : ℝ) * a * C2 * p ^ 3 - (10 : ℝ) * a * C2 ^ 2 * p
    + (1053 : ℝ) / 2 * a ^ 2 * p - (72 : ℝ) * a ^ 2 * p ^ 3 + (72 : ℝ) * a ^ 2 * C2 * p
    - (400 : ℝ) / 3 * a ^ 3 * p

theorem hbRadialBasisVec3D7_eq_0 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 0 =
      hbBasisA_0 a C2 p + hbBasisB_0 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    hbBasisA_0,
    hbBasisB_0]
  ring

theorem hbRadialBasisVec3D7_eq_1 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 1 =
      hbBasisA_1 a C2 p + hbBasisB_1 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    hbBasisA_1,
    hbBasisB_1]
  ring

theorem hbRadialBasisVec3D7_eq_2 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 2 =
      hbBasisA_2 a C2 p + hbBasisB_2 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    hbBasisA_2,
    hbBasisB_2]
  ring

theorem hbRadialBasisVec3D7_eq_3 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 3 =
      hbBasisA_3 a C2 p + hbBasisB_3 a C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    hbBasisA_3,
    hbBasisB_3]
  ring

theorem hbRadialBasisVec3D7_eq_4 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 4 =
      hbBasisA_4 a C2 p + hbBasisB_4 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := hbCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff hbBasisA_4 hbBasisB_4 hbG2R_0 hbG2R_1
  ring

theorem hbRadialBasisVec3D7_eq_5 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 5 =
      hbBasisA_5 a C2 p + hbBasisB_5 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := hbCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff hbBasisA_5 hbBasisB_5 hbG2R_0 hbG2R_1 hbG2R_2 hbG2R_3
  ring

theorem hbRadialBasisVec3D7_eq_6 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 6 =
      hbBasisA_6 a C2 p + hbBasisB_6 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := hbCas3d_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff hbBasisA_6 hbBasisB_6 hbG2R_0 hbG2R_1 hbG2R_2 hbG2R_3 hbG2R_4 hbG2R_5
  ring

theorem hbRadialBasisVec3D7_eq_7 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 7 =
      hbBasisA_7 a C2 p + hbBasisB_7 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := hbCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := hbCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff hbBasisA_7 hbBasisB_7 hbG2R_0 hbG2R_1 hbG4R_0 hbG4R_1
  ring

theorem hbRadialBasisVec3D7_eq_8 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 8 =
      hbBasisA_8 a C2 p + hbBasisB_8 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := hbCas3d_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := hbCas3d_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff hbBasisA_8 hbBasisB_8 hbG2R_0 hbG2R_1 hbG2R_2 hbG2R_3
    hbG4R_0 hbG4R_1 hbG4R_2 hbG4R_3
  ring

theorem hbRadialBasisVec3D7_eq_9 (a C2 p : ℝ) :
    radialBasisVec3D7 a C2 p 9 =
      hbBasisA_9 a C2 p + hbBasisB_9 a C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := hbCas3d_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := hbCas3d_G4_radial C2 p
  obtain ⟨g60, g61⟩ := hbCas3d_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff hbBasisA_9 hbBasisB_9 hbG2R_0 hbG2R_1 hbG4R_0 hbG4R_1 hbG6R_0 hbG6R_1
  ring

end B4Basis


/-! ## D. The level-4 radial coefficient `b_4(Δ, ℓ)` and blocks carrying it -/

section Casimir3DLevel4

/-- **Closed-form level-4 radial ratio `b_4(Δ, ℓ) = c_2 / c_0` of a 3D (`SO(4, 1)`) block** along
the diagonal `z = z̄`, for equal external dimensions:
`b_4 = 1 + (Δ - 1)(Δ + ℓ)(Δ - ℓ - 1)((Δ + 2)²(7Δ + 3) - (7Δ + 2) ℓ (ℓ + 1)) /`
`(2 (Δ + ℓ + 1)(Δ + ℓ + 3)(2Δ - 1)(2Δ + 1)(Δ - ℓ)(Δ - ℓ + 2))`.

It is the `ρ⁴` analogue of `casimir3d_b2`. The formula was derived outside Lean by solving the
quadratic Casimir equation level by level in the radial variables `(ρ, ρ̄)` (an eight-term
recursion), up to level `4`, in exact rational arithmetic, and fitting the result. The fit is
exact at every one of the `243` sampled points `(Δ, ℓ)`, `0 ≤ ℓ ≤ 30`; the same solver reproduces
`casimir3d_b2` exactly and, with `d = 2`, the exact two-dimensional scalar blocks. Its poles are
the expected ones: type I at `Δ = -ℓ - 1, -ℓ - 3`, type II at `Δ = ±1/2` and type III at
`Δ = ℓ, ℓ - 2`. Lean only uses it through the structure hypothesis
`Unitary3DBlockData7B4.hc2_eq`, exactly as `casimir3d_b2` enters through `hc1_eq`. -/
noncomputable def casimir3d_b4 (Δ : ℝ) (ℓ : ℕ) : ℝ :=
  1 + (Δ - 1) * (Δ + (ℓ : ℝ)) * (Δ - (ℓ : ℝ) - 1) *
      ((Δ + 2) ^ 2 * (7 * Δ + 3) - (7 * Δ + 2) * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
    (2 * (Δ + (ℓ : ℝ) + 1) * (Δ + (ℓ : ℝ) + 3) * (2 * Δ - 1) * (2 * Δ + 1) *
      (Δ - (ℓ : ℝ)) * (Δ - (ℓ : ℝ) + 2))

/-- Scalar form `b_4(Δ, 0) = 1 + (Δ - 1)² (Δ + 2)(7Δ + 3) / (2 (Δ + 1)(Δ + 3)(2Δ - 1)(2Δ + 1))`. -/
theorem casimir3d_b4_scalar_exact {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    casimir3d_b4 Δ 0 = 1 + (Δ - 1) ^ 2 * (Δ + 2) * (7 * Δ + 3) /
      (2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) := by
  unfold casimir3d_b4
  have h0 : 0 < Δ := by linarith
  have h1 : 0 < Δ + 1 := by linarith
  have h2 : 0 < Δ + 2 := by linarith
  have h3 : 0 < Δ + 3 := by linarith
  have h4 : 0 < 2 * Δ - 1 := by linarith
  have h5 : 0 < 2 * Δ + 1 := by linarith
  push_cast
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `b_4(ℓ + 1, ℓ) = 1` at the 3D unitarity bound, as for `b_2`
(`casimir3d_b2_unitarity_eq_one`). -/
theorem casimir3d_b4_unitarity_eq_one (ℓ : ℕ) : casimir3d_b4 ((ℓ : ℝ) + 1) ℓ = 1 := by
  unfold casimir3d_b4
  simp

/-- Polynomial form of `b_4(Δ, 0)` after clearing the positive scalar denominator. -/
theorem casimir3d_b4_scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    casimir3d_b4 Δ 0 * (2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) =
      2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1) +
        (Δ - 1) ^ 2 * (Δ + 2) * (7 * Δ + 3) := by
  rw [casimir3d_b4_scalar_exact hΔ]
  have h1 : 0 < Δ + 1 := by linarith
  have h3 : 0 < Δ + 3 := by linarith
  have h4 : 0 < 2 * Δ - 1 := by linarith
  have h5 : 0 < 2 * Δ + 1 := by linarith
  have hQ : 2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1) ≠ 0 := by positivity
  rw [add_mul, one_mul, div_mul_cancel₀ _ hQ]

/-- Polynomial form of `b_2(Δ, 0)` after clearing the same scalar denominator. -/
theorem casimir3d_b2_scalar_mul {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    casimir3d_b2 Δ 0 * (2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) =
      2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1) +
        2 * (Δ + 3) * (2 * Δ + 1) * (Δ - 1) ^ 2 := by
  rw [casimir3d_b2_scalar_exact hΔ]
  have h1 : 0 < Δ + 1 := by linarith
  have h4 : 0 < 2 * Δ - 1 := by linarith
  rw [add_mul, one_mul]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-- A `Λ = 7` unitary 3D block that also carries the exact level-4 radial coefficient
`c_2 = b_4(Δ, ℓ) · c_0`, in addition to `c_1 = b_2(Δ, ℓ) · c_0`. -/
structure Unitary3DBlockData7B4 (a Δ : ℝ) (ℓ : ℕ) extends Unitary3DBlockData7 a Δ ℓ where
  /-- Exact level-4 Casimir recursion ratio `c_2 = b_4(Δ, ℓ) · c_0`. -/
  hc2_eq : c 2 = casimir3d_b4 Δ ℓ * c 0

/-- `ρ(1/2)⁴ = 577 - 408 √2`. -/
theorem rhoCoord_half_pow_four_eq : rhoCoord (1 / 2) ^ 4 = 577 - 408 * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show rhoCoord (1 / 2) ^ 4 = (rhoCoord (1 / 2) ^ 2) ^ 2 by ring, rhoCoord_half_sq_eq]
  linear_combination 144 * hs2

/-- **Triple-leading + tail nonnegativity criterion:** for a block carrying `b_2` and `b_4`
exactly, if the `(k = 0, 1, 2)` combination
`Φ(Δ) + b_2 ρ(1/2)² Φ(Δ + 2) + b_4 ρ(1/2)⁴ Φ(Δ + 4)` is nonnegative and every shifted radial term
`Φ(Δ + 6 + t)`, `t ≥ 0`, is nonnegative, then `α · B.crossingVec ≥ 0`. Unlike
`Unitary3DBlockData7.functional_nonneg_of_pair_and_tail`, no sign is needed at `Δ + 2` or
`Δ + 4`. -/
theorem Unitary3DBlockData7B4.functional_nonneg_of_triple_and_tail {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7B4 a Δ ℓ) (α : Fin 10 → ℝ)
    (htriple : 0 ≤ (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
      casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j) +
      casimir3d_b4 Δ ℓ * rhoCoord (1 / 2) ^ 4 *
        (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 4) j))
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 6 + t) j) :
    0 ≤ ∑ j : Fin 10, α j * B.crossingVec j := by
  let f : ℕ → ℝ := fun k =>
    B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)
  have hsumm_j : ∀ j : Fin 10, Summable (fun k : ℕ =>
      α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)) :=
    fun j => (B.crossingVec_eq_tsum j).1.mul_left (α j)
  have hdot_eq : (∑ j : Fin 10, α j * B.crossingVec j) = ∑' k : ℕ, f k := by
    calc (∑ j : Fin 10, α j * B.crossingVec j)
        = ∑ j : Fin 10, ∑' k : ℕ, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(B.crossingVec_eq_tsum j).2, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ j : Fin 10, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) :=
          (Summable.tsum_finsetSum fun j _ => hsumm_j j).symm
      _ = ∑' k : ℕ, f k := by
          congr 1; ext k; simp only [f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsumm_f : Summable f := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 10))) fun j _ => hsumm_j j
    refine hsum.congr fun k => ?_
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hdot_eq]
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    have h1 := hsumm_f.sum_add_tsum_nat_add 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    linarith
  rw [hsplit]
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have hr0_pos : 0 < radialPow Δ 0 := by
    unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos hrho_pos Δ
  have hr_shift : ∀ n : ℕ, radialPow (Δ + 2 * (n : ℝ)) 0 =
      radialPow Δ 0 * rhoCoord (1 / 2) ^ (2 * n) := by
    intro n
    unfold radialPow
    simp only [add_zero]
    rw [Real.rpow_add hrho_pos,
      show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hf0 : f 0 = B.c 0 * radialPow Δ 0 *
      (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) := by
    simp only [f, Nat.cast_zero, mul_zero, add_zero]
  have hf1 : f 1 = B.c 0 * radialPow Δ 0 * (casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 *
      (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j)) := by
    have e1 := hr_shift 1
    simp only [Nat.cast_one, mul_one] at e1
    simp only [f, Nat.cast_one, mul_one, e1, B.hc1_eq]
    ring
  have hf2 : f 2 = B.c 0 * radialPow Δ 0 * (casimir3d_b4 Δ ℓ * rhoCoord (1 / 2) ^ 4 *
      (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 4) j)) := by
    have e2 := hr_shift 2
    have h4 : Δ + 2 * ((2 : ℕ) : ℝ) = Δ + 4 := by push_cast; ring
    rw [h4] at e2
    simp only [f]
    rw [h4, e2, B.hc2_eq]
    ring
  have hf012 : f 0 + f 1 + f 2 = B.c 0 * radialPow Δ 0 *
      ((∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
        casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 *
          (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j) +
        casimir3d_b4 Δ ℓ * rhoCoord (1 / 2) ^ 4 *
          (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 4) j)) := by
    rw [hf0, hf1, hf2]
    ring
  have hf012_nn : 0 ≤ f 0 + f 1 + f 2 := by
    rw [hf012]
    exact mul_nonneg (mul_nonneg B.hc0_pos.le hr0_pos.le) htriple
  have htail_nn : 0 ≤ ∑' k : ℕ, f (k + 3) := by
    refine tsum_nonneg fun k => ?_
    simp only [f]
    have hck : 0 ≤ B.c (k + 3) := B.hck_nonneg (k + 3) (by omega)
    have hrk : 0 ≤ radialPow (Δ + 2 * ((k + 3 : ℕ) : ℝ)) 0 := by
      unfold radialPow; rw [add_zero]; exact (Real.rpow_pos_of_pos hrho_pos _).le
    have hphik : 0 ≤ ∑ j : Fin 10, α j *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * ((k + 3 : ℕ) : ℝ)) j := by
      have hrew : Δ + 2 * ((k + 3 : ℕ) : ℝ) = Δ + 6 + 2 * (k : ℝ) := by push_cast; ring
      rw [hrew]
      exact htail (2 * (k : ℝ)) (by positivity)
    exact mul_nonneg (mul_nonneg hck hrk) hphik
  linarith

/-- A unitary `Λ = 7` 3D crossing solution whose blocks also carry the exact level-4 coefficient
`c_2 = b_4(Δ, ℓ) · c_0`. Every field of `Unitary3DCrossingSolution7` is kept; the only new
hypothesis is `hc2_eq`. -/
structure Unitary3DCrossingSolution7B4 (a : ℝ) extends Unitary3DCrossingSolution7 a where
  /-- Exact level-4 Casimir recursion ratio for every exchanged primary. -/
  hc2_eq : ∀ i, (block i).c 2 = casimir3d_b4 (dim i) (spin i) * (block i).c 0

/-- The block of primary `i`, packaged with its level-4 coefficient. -/
def Unitary3DCrossingSolution7B4.blockB4 {a : ℝ} (S : Unitary3DCrossingSolution7B4 a)
    (i : S.ι) : Unitary3DBlockData7B4 a (S.dim i) (S.spin i) :=
  { S.block i with hc2_eq := S.hc2_eq i }

/-- **`Λ = 7` exclusion principle with exact `b_4` on scalars:** as
`Unitary3DCrossingSolution7.exists_scalar_lt`, but the scalar hypothesis only has to hold for
blocks that carry `c_2 = b_4 · c_0`. -/
theorem Unitary3DCrossingSolution7B4.exists_scalar_lt {a Δ_gap : ℝ}
    (S : Unitary3DCrossingSolution7B4 a) (α : Fin 10 → ℝ)
    (hid : 0 < ∑ j : Fin 10, α j * identity3dCrossingVec7 a j)
    (hscalar : ∀ (Δ : ℝ) (B : Unitary3DBlockData7B4 a Δ 0), Δ_gap ≤ Δ →
      0 ≤ ∑ j : Fin 10, α j * B.crossingVec j)
    (hspin : ∀ (Δ : ℝ) (ℓ : ℕ) (B : Unitary3DBlockData7 a Δ ℓ), 2 ≤ ℓ → Even ℓ →
      (ℓ : ℝ) + 1 ≤ Δ → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < Δ_gap := by
  by_contra hnone
  push Not at hnone
  have hblock_nn : ∀ i : S.ι, 0 ≤ ∑ j : Fin 10, α j * (S.block i).crossingVec j := by
    intro i
    suffices ∀ (ℓ : ℕ) (B : Unitary3DBlockData7B4 a (S.dim i) ℓ),
        (ℓ = 0 → Δ_gap ≤ S.dim i) → 0 ≤ ∑ j : Fin 10, α j * B.crossingVec j from
      this (S.spin i) (S.blockB4 i) (hnone i)
    intro ℓ B hni
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
    · exact hscalar (S.dim i) B (hni rfl)
    · exact hspin (S.dim i) ℓ B.toUnitary3DBlockData7 hl2 hev hΔ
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

end Casimir3DLevel4


/-! ## E. The functional as an exact element of `ℚ(√2)[C_2, p]` -/

section B4Phi


/-- The `Λ = 7` dual functional of this module (`α₀ = 1`, six-decimal rational entries). -/
def ising3dDualAlpha7B4 : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (196657 : ℝ) / 250000
  | ⟨2, _⟩ => (-112877 : ℝ) / 500000
  | ⟨3, _⟩ => (1853 : ℝ) / 62500
  | ⟨4, _⟩ => (-701743 : ℝ) / 1000000
  | ⟨5, _⟩ => (17623 : ℝ) / 500000
  | ⟨6, _⟩ => (-73 : ℝ) / 100000
  | ⟨7, _⟩ => (10433 : ℝ) / 250000
  | ⟨8, _⟩ => (-617 : ℝ) / 500000
  | ⟨9, _⟩ => (-577 : ℝ) / 500000

/-- Exact `C_2^0` coefficient of `hbPhiA` at `Δ_σ = 51815 / 100000`. -/
def hbPhiA_c0 (p : ℝ) : ℝ :=
  (48470637636676148723993702073 : ℝ) / 390625000000000000000000000000000
    - (4212251723548975928297988677 : ℝ) / 281250000000000000000000000 * p ^ 2
    + (1598264559422559353 : ℝ) / 1125000000000000000 * p ^ 4 - (556584673 : ℝ) / 6250000000 * p ^ 6

/-- Exact `C_2^0` coefficient of `hbPhiB` at `Δ_σ = 51815 / 100000`. -/
def hbPhiB_c0 (p : ℝ) : ℝ :=
  (15941342416079823535778151219101 : ℝ) / 1640625000000000000000000000000 * p
    + (3681623818005840742723 : ℝ) / 5625000000000000000000 * p ^ 3 + (44609401556159 : ℝ)
    / 562500000000000 * p ^ 5 + (63043 : ℝ) / 13125000 * p ^ 7

/-- Exact `C_2^1` coefficient of `hbPhiA` at `Δ_σ = 51815 / 100000`. -/
def hbPhiA_c1 (p : ℝ) : ℝ :=
  (194987415431564683105771417 : ℝ) / 56250000000000000000000000 - (291158248306525237 : ℝ)
    / 562500000000000000 * p ^ 2 - (194268241 : ℝ) / 3750000000 * p ^ 4

/-- Exact `C_2^1` coefficient of `hbPhiB` at `Δ_σ = 51815 / 100000`. -/
def hbPhiB_c1 (p : ℝ) : ℝ :=
  (-1621551603632091073559 : ℝ) / 1125000000000000000000 * p + (7864610917537 : ℝ) / 56250000000000
    * p ^ 3 + (1307 : ℝ) / 375000 * p ^ 5

/-- Exact `C_2^2` coefficient of `hbPhiA` at `Δ_σ = 51815 / 100000`. -/
def hbPhiA_c2 (p : ℝ) : ℝ :=
  (-93592022811725903 : ℝ) / 1125000000000000000 + (158351 : ℝ) / 6000000 * p ^ 2

/-- Exact `C_2^2` coefficient of `hbPhiB` at `Δ_σ = 51815 / 100000`. -/
def hbPhiB_c2 (p : ℝ) : ℝ :=
  (-487696620757 : ℝ) / 112500000000000 * p - (219 : ℝ) / 125000 * p ^ 3

/-- Exact `C_2^3` coefficient of `hbPhiA` at `Δ_σ = 51815 / 100000`. -/
def hbPhiA_c3 (_p : ℝ) : ℝ :=
  (23289451 : ℝ) / 11250000000

/-- Exact `C_2^3` coefficient of `hbPhiB` at `Δ_σ = 51815 / 100000`. -/
def hbPhiB_c3 (p : ℝ) : ℝ :=
  (-577 : ℝ) / 1125000 * p

/-- Rational part `A(C_2, p)` of `ising3dDualAlpha7B4 · radialBasisVec3D7 = A + B √2`. -/
def hbPhiA (C2 p : ℝ) : ℝ :=
  hbPhiA_c0 p + hbPhiA_c1 p * C2 + hbPhiA_c2 p * C2 ^ 2 + hbPhiA_c3 p * C2 ^ 3

/-- `√2` part `B(C_2, p)` of `ising3dDualAlpha7B4 · radialBasisVec3D7 = A + B √2`. -/
def hbPhiB (C2 p : ℝ) : ℝ :=
  hbPhiB_c0 p + hbPhiB_c1 p * C2 + hbPhiB_c2 p * C2 ^ 2 + hbPhiB_c3 p * C2 ^ 3

private lemma hbSum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Exact `ℚ(√2)` decomposition of `ising3dDualAlpha7B4 · radialBasisVec3D7` at
`Δ_σ = 51815 / 100000`. -/
theorem hbRadialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      hbPhiA C2 p + hbPhiB C2 p * Real.sqrt 2 := by
  rw [hbSum_fin10]
  rw [hbRadialBasisVec3D7_eq_0, hbRadialBasisVec3D7_eq_1, hbRadialBasisVec3D7_eq_2,
    hbRadialBasisVec3D7_eq_3, hbRadialBasisVec3D7_eq_4, hbRadialBasisVec3D7_eq_5,
    hbRadialBasisVec3D7_eq_6, hbRadialBasisVec3D7_eq_7, hbRadialBasisVec3D7_eq_8,
    hbRadialBasisVec3D7_eq_9]
  simp only [ising3dDualAlpha7B4, ising3dDeltaSigma, hbPhiA, hbPhiB,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3,
    hbBasisA_0, hbBasisA_1, hbBasisA_2, hbBasisA_3, hbBasisA_4,
    hbBasisA_5, hbBasisA_6, hbBasisA_7, hbBasisA_8, hbBasisA_9,
    hbBasisB_0, hbBasisB_1, hbBasisB_2, hbBasisB_3, hbBasisB_4,
    hbBasisB_5, hbBasisB_6, hbBasisB_7, hbBasisB_8, hbBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def hbPair_c0 (D b2_lo : ℝ) : ℝ :=
  (hbPhiA_c0 D + b2_lo * (17 * hbPhiA_c0 (D + 2) - 24 * hbPhiB_c0 (D + 2))) +
  (hbPhiB_c0 D + b2_lo * (17 * hbPhiB_c0 (D + 2) - 12 * hbPhiA_c0 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def hbPair_c1 (D b2_lo : ℝ) : ℝ :=
  (hbPhiA_c1 D + b2_lo * (17 * hbPhiA_c1 (D + 2) - 24 * hbPhiB_c1 (D + 2))) +
  (hbPhiB_c1 D + b2_lo * (17 * hbPhiB_c1 (D + 2) - 12 * hbPhiA_c1 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def hbPair_c2 (D b2_lo : ℝ) : ℝ :=
  (hbPhiA_c2 D + b2_lo * (17 * hbPhiA_c2 (D + 2) - 24 * hbPhiB_c2 (D + 2))) +
  (hbPhiB_c2 D + b2_lo * (17 * hbPhiB_c2 (D + 2) - 12 * hbPhiA_c2 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def hbPair_c3 (D b2_lo : ℝ) : ℝ :=
  (hbPhiA_c3 D + b2_lo * (17 * hbPhiA_c3 (D + 2) - 24 * hbPhiB_c3 (D + 2))) +
  (hbPhiB_c3 D + b2_lo * (17 * hbPhiB_c3 (D + 2) - 12 * hbPhiA_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem hbRadialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    hbPair_c0 D b2_lo + hbPair_c1 D b2_lo * C2 +
      hbPair_c2 D b2_lo * C2 ^ 2 + hbPair_c3 D b2_lo * C2 ^ 3 := by
  rw [hbRadialBasisVec3D7_dot_eq, hbRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold hbPhiA hbPhiB hbPair_c0 hbPair_c1 hbPair_c2 hbPair_c3
  linear_combination
    -12 * b2_lo * (hbPhiB_c0 (D + 2) + hbPhiB_c1 (D + 2) * C2 +
      hbPhiB_c2 (D + 2) * C2 ^ 2 + hbPhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def hbTail_c0 (p : ℝ) : ℝ := hbPhiA_c0 p + hbPhiB_c0 p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def hbTail_c1 (p : ℝ) : ℝ := hbPhiA_c1 p + hbPhiB_c1 p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def hbTail_c2 (p : ℝ) : ℝ := hbPhiA_c2 p + hbPhiB_c2 p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def hbTail_c3 (p : ℝ) : ℝ := hbPhiA_c3 p + hbPhiB_c3 p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem hbRadialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      hbTail_c0 p + hbTail_c1 p * C2 + hbTail_c2 p * C2 ^ 2 + hbTail_c3 p * C2 ^ 3 := by
  rw [hbRadialBasisVec3D7_dot_eq]
  unfold hbPhiA hbPhiB hbTail_c0 hbTail_c1 hbTail_c2 hbTail_c3
  ring


/-- Exact `ρ(1/2)⁴ = 577 - 408 √2` weighted `C_2^0` coefficient of
`q0 Φ(C_2, D) + q2 ρ(1/2)² Φ(C_2, D + 2) + q4 ρ(1/2)⁴ Φ(C_2, D + 4)`. -/
def hbTriple_c0 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * hbPhiA_c0 D + q2 * (17 * hbPhiA_c0 (D + 2) - 24 * hbPhiB_c0 (D + 2)) +
    q4 * (577 * hbPhiA_c0 (D + 4) - 816 * hbPhiB_c0 (D + 4))) +
  (q0 * hbPhiB_c0 D + q2 * (17 * hbPhiB_c0 (D + 2) - 12 * hbPhiA_c0 (D + 2)) +
    q4 * (577 * hbPhiB_c0 (D + 4) - 408 * hbPhiA_c0 (D + 4))) * Real.sqrt 2

/-- `C_2^1` coefficient of the weighted triple (see `hbTriple_c0`). -/
def hbTriple_c1 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * hbPhiA_c1 D + q2 * (17 * hbPhiA_c1 (D + 2) - 24 * hbPhiB_c1 (D + 2)) +
    q4 * (577 * hbPhiA_c1 (D + 4) - 816 * hbPhiB_c1 (D + 4))) +
  (q0 * hbPhiB_c1 D + q2 * (17 * hbPhiB_c1 (D + 2) - 12 * hbPhiA_c1 (D + 2)) +
    q4 * (577 * hbPhiB_c1 (D + 4) - 408 * hbPhiA_c1 (D + 4))) * Real.sqrt 2

/-- `C_2^2` coefficient of the weighted triple (see `hbTriple_c0`). -/
def hbTriple_c2 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * hbPhiA_c2 D + q2 * (17 * hbPhiA_c2 (D + 2) - 24 * hbPhiB_c2 (D + 2)) +
    q4 * (577 * hbPhiA_c2 (D + 4) - 816 * hbPhiB_c2 (D + 4))) +
  (q0 * hbPhiB_c2 D + q2 * (17 * hbPhiB_c2 (D + 2) - 12 * hbPhiA_c2 (D + 2)) +
    q4 * (577 * hbPhiB_c2 (D + 4) - 408 * hbPhiA_c2 (D + 4))) * Real.sqrt 2

/-- `C_2^3` coefficient of the weighted triple (see `hbTriple_c0`). -/
def hbTriple_c3 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * hbPhiA_c3 D + q2 * (17 * hbPhiA_c3 (D + 2) - 24 * hbPhiB_c3 (D + 2)) +
    q4 * (577 * hbPhiA_c3 (D + 4) - 816 * hbPhiB_c3 (D + 4))) +
  (q0 * hbPhiB_c3 D + q2 * (17 * hbPhiB_c3 (D + 2) - 12 * hbPhiA_c3 (D + 2)) +
    q4 * (577 * hbPhiB_c3 (D + 4) - 408 * hbPhiA_c3 (D + 4))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the weighted `(k = 0, 1, 2)` radial functional. -/
theorem hbRadialBasisVec3D7_triple_eq (C2 D q0 q2 q4 : ℝ) :
    q0 * (∑ j : Fin 10, ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      q2 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) +
      q4 * rhoCoord (1 / 2) ^ 4 *
        (∑ j : Fin 10,
          ising3dDualAlpha7B4 j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 4) j) =
    hbTriple_c0 D q0 q2 q4 + hbTriple_c1 D q0 q2 q4 * C2 +
      hbTriple_c2 D q0 q2 q4 * C2 ^ 2 + hbTriple_c3 D q0 q2 q4 * C2 ^ 3 := by
  simp only [hbRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq, rhoCoord_half_pow_four_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold hbPhiA hbPhiB hbTriple_c0 hbTriple_c1 hbTriple_c2 hbTriple_c3
  linear_combination
    (-12 * q2 * (hbPhiB_c0 (D + 2) + hbPhiB_c1 (D + 2) * C2 +
      hbPhiB_c2 (D + 2) * C2 ^ 2 + hbPhiB_c3 (D + 2) * C2 ^ 3) -
     408 * q4 * (hbPhiB_c0 (D + 4) + hbPhiB_c1 (D + 4) * C2 +
      hbPhiB_c2 (D + 4) * C2 ^ 2 + hbPhiB_c3 (D + 4) * C2 ^ 3)) * hs2

/-- Positive scalar denominator `Q(D) = 2 (D + 1)(D + 3)(2D - 1)(2D + 1)` of `b_2` and `b_4`. -/
def hbQ (D : ℝ) : ℝ := 2 * (D + 1) * (D + 3) * (2 * D - 1) * (2 * D + 1)

/-- `Q(D) · b_2(D, 0)` as a polynomial. -/
def hbQb2 (D : ℝ) : ℝ := hbQ D + 2 * (D + 3) * (2 * D + 1) * (D - 1) ^ 2

/-- `Q(D) · b_4(D, 0)` as a polynomial. -/
def hbQb4 (D : ℝ) : ℝ := hbQ D + (D - 1) ^ 2 * (D + 2) * (7 * D + 3)

theorem hbQ_pos {D : ℝ} (hD : 1 / 2 < D) : 0 < hbQ D := by
  unfold hbQ
  have h1 : 0 < D + 1 := by linarith
  have h3 : 0 < D + 3 := by linarith
  have h4 : 0 < 2 * D - 1 := by linarith
  have h5 : 0 < 2 * D + 1 := by linarith
  positivity

theorem casimir3d_b2_mul_hbQ {D : ℝ} (hD : 1 / 2 < D) : casimir3d_b2 D 0 * hbQ D = hbQb2 D := by
  unfold hbQb2 hbQ
  exact casimir3d_b2_scalar_mul hD

theorem casimir3d_b4_mul_hbQ {D : ℝ} (hD : 1 / 2 < D) : casimir3d_b4 D 0 * hbQ D = hbQb4 D := by
  unfold hbQb4 hbQ
  exact casimir3d_b4_scalar_mul hD

end B4Phi


/-! ## F. The identity block -/

section B4Identity

/-- **Identity positivity:** the identity pairing is an explicit positive rational
at `Δ_σ = 51815 / 100000`. -/
theorem ising3dDualAlpha7B4_identity_eq :
    (∑ j : Fin 10, ising3dDualAlpha7B4 j * identity3dCrossingVec7 ising3dDeltaSigma j) =
      (48470637636676148723993702073 : ℝ) / 390625000000000000000000000000000 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, hbRadialBasisVec3D7_dot_eq]
  unfold hbPhiA hbPhiB hbPhiA_c0 hbPhiA_c1 hbPhiA_c2 hbPhiA_c3
    hbPhiB_c0 hbPhiB_c1 hbPhiB_c2 hbPhiB_c3
  norm_num

theorem ising3dDualAlpha7B4_identity_pos :
    0 < ∑ j : Fin 10, ising3dDualAlpha7B4 j * identity3dCrossingVec7 ising3dDeltaSigma j := by
  rw [ising3dDualAlpha7B4_identity_eq]
  norm_num

end B4Identity

/-! ## G. The `23` test polynomials and their certificates -/

section B4Cases

/-- Gap between `√2` and its twelve-digit lower bound. -/
def hbGapLo : ℝ := Real.sqrt 2 - (141421356237 : ℝ) / 100000000000

/-- Gap between the twelve-digit upper bound of `√2` and `√2`. -/
def hbGapHi : ℝ := (141421356238 : ℝ) / 100000000000 - Real.sqrt 2

theorem hbGapLo_nonneg : 0 ≤ hbGapLo := by
  unfold hbGapLo; linarith [hb_sqrt_two_gt]

theorem hbGapHi_nonneg : 0 ≤ hbGapHi := by
  unfold hbGapHi; linarith [hb_sqrt_two_lt]

private def hbScTripleVal (s : ℝ) : ℝ :=
  let D := (73 : ℝ) / 50 + s
  let C2 := D * (D - 3)
  hbTriple_c0 D (hbQ D) (hbQb2 D) (hbQb4 D) +
    hbTriple_c1 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 +
    hbTriple_c2 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 ^ 2 +
    hbTriple_c3 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 ^ 3

private def hbScTripleExact (s : ℝ) : ℝ :=
  ((-6797685718689077062720962826255889474774213150071 : ℝ)
    / 21972656250000000000000000000000000000000
    + (1201672418407129920999471697681059926728203291683 : ℝ)
    / 5493164062500000000000000000000000000000 * Real.sqrt 2) + (
    (-553925765083226876436337760468713243403893972651 : ℝ)
    / 512695312500000000000000000000000000000
    + (587527234008210701894516979947427140825740340213 : ℝ)
    / 769042968750000000000000000000000000000 * Real.sqrt 2) * s + (
    (-8384142178791015188620602987186982020953951959 : ℝ) / 5126953125000000000000000000000000000
    + (1270391028868934369346544601734720447071069281 : ℝ) / 1098632812500000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((-292436084540847577961348626623436507597100069 : ℝ)
    / 205078125000000000000000000000000000 + (155088073239545557969971762570138434558281511 : ℝ)
    / 153808593750000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (-19719375871738236095118132041501183104464667 : ℝ) / 24609375000000000000000000000000000
    + (3485940780290684153133747126505711905357341 : ℝ) / 6152343750000000000000000000000000
    * Real.sqrt 2) * s ^ 4 + ((-41722650045977742550690830042192952519 : ℝ)
    / 136718750000000000000000000000 + (1062090229421784363388084480715787276101 : ℝ)
    / 4921875000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-2807637842761718921387491663906283 : ℝ) / 35156250000000000000000000
    + (992652048305029855709890206898643 : ℝ) / 17578125000000000000000000 * Real.sqrt 2) * s ^ 6
    + ((-2909265924623018844149308439 : ℝ) / 205078125000000000000
    + (24685814238173161809655751177 : ℝ) / 2460937500000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-67809999475386770743903 : ℝ) / 41015625000000000 + (10274604932265827590967 : ℝ)
    / 8789062500000000 * Real.sqrt 2) * s ^ 8 + ((-1218944328491848661 : ℝ) / 10253906250000
    + (10342987136104254323 : ℝ) / 123046875000000 * Real.sqrt 2) * s ^ 9 + (
    (-28840199094107 : ℝ) / 6152343750 + (10197834638597 : ℝ) / 3076171875 * Real.sqrt 2) * s ^ 10
    + ((-41270016 : ℝ) / 546875 + (262888816 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 11

private theorem hbScTriple_eq (s : ℝ) : hbScTripleVal s = hbScTripleExact s := by
  simp only [hbScTripleVal, hbScTripleExact, hbTriple_c0, hbTriple_c1, hbTriple_c2, hbTriple_c3,
    hbQ, hbQb2, hbQb4, hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2,
    hbPhiB_c3]
  ring

private def hbScTripleLow (s : ℝ) : ℝ :=
  (196505110090383883390155105836219026836282562276871 : ℝ)
    / 549316406250000000000000000000000000000000000000000
    + (3721903377287792181394209276967081699454986027717609 : ℝ)
    / 8544921875000000000000000000000000000000000000000 * s
    + (180995453928012935985678944335163869594495962132131 : ℝ)
    / 85449218750000000000000000000000000000000000000 * s ^ 2
    + (6590350683404729018242944954686921081792295737123 : ℝ)
    / 1708984375000000000000000000000000000000000000 * s ^ 3
    + (2076117118689654825011246709810771215875344085817 : ℝ)
    / 615234375000000000000000000000000000000000000 * s ^ 4
    + (233508458450600138522492154626684997132463979 : ℝ)
    / 164062500000000000000000000000000000000000 * s ^ 5
    + (306804647413193894508278656476654886391 : ℝ) / 1757812500000000000000000000000000000 * s ^ 6
    - (1975574503236955911172584627884339 : ℝ) / 27343750000000000000000000000000 * s ^ 7
    - (17774562799510702119620869083 : ℝ) / 683593750000000000000000000 * s ^ 8
    - (1547317834470912863304161 : ℝ) / 1367187500000000000000000 * s ^ 9
    + (181650565694486879489 : ℝ) / 307617187500000000000 * s ^ 10 + (730802047065529 : ℝ)
    / 10253906250000000 * s ^ 11

private theorem hbScTriple_low_le {s : ℝ} (hs : 0 ≤ s) : hbScTripleLow s ≤ hbScTripleExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbScTripleExact s - hbScTripleLow s =
      (1201672418407129920999471697681059926728203291683 : ℝ)
      / 5493164062500000000000000000000000000000 * hbGapLo
      + (587527234008210701894516979947427140825740340213 : ℝ)
      / 769042968750000000000000000000000000000 * hbGapLo * s
      + (1270391028868934369346544601734720447071069281 : ℝ) / 1098632812500000000000000000000000000
      * hbGapLo * s ^ 2 + (155088073239545557969971762570138434558281511 : ℝ)
      / 153808593750000000000000000000000000 * hbGapLo * s ^ 3
      + (3485940780290684153133747126505711905357341 : ℝ) / 6152343750000000000000000000000000
      * hbGapLo * s ^ 4 + (1062090229421784363388084480715787276101 : ℝ)
      / 4921875000000000000000000000000 * hbGapLo * s ^ 5 + (992652048305029855709890206898643 : ℝ)
      / 17578125000000000000000000 * hbGapLo * s ^ 6 + (24685814238173161809655751177 : ℝ)
      / 2460937500000000000000 * hbGapLo * s ^ 7 + (10274604932265827590967 : ℝ) / 8789062500000000
      * hbGapLo * s ^ 8 + (10342987136104254323 : ℝ) / 123046875000000 * hbGapLo * s ^ 9
      + (10197834638597 : ℝ) / 3076171875 * hbGapLo * s ^ 10 + (262888816 : ℝ) / 4921875 * hbGapLo
      * s ^ 11 := by
    unfold hbScTripleExact hbScTripleLow hbGapLo
    ring
  have hrem : 0 ≤
      (1201672418407129920999471697681059926728203291683 : ℝ)
      / 5493164062500000000000000000000000000000 * hbGapLo
      + (587527234008210701894516979947427140825740340213 : ℝ)
      / 769042968750000000000000000000000000000 * hbGapLo * s
      + (1270391028868934369346544601734720447071069281 : ℝ) / 1098632812500000000000000000000000000
      * hbGapLo * s ^ 2 + (155088073239545557969971762570138434558281511 : ℝ)
      / 153808593750000000000000000000000000 * hbGapLo * s ^ 3
      + (3485940780290684153133747126505711905357341 : ℝ) / 6152343750000000000000000000000000
      * hbGapLo * s ^ 4 + (1062090229421784363388084480715787276101 : ℝ)
      / 4921875000000000000000000000000 * hbGapLo * s ^ 5 + (992652048305029855709890206898643 : ℝ)
      / 17578125000000000000000000 * hbGapLo * s ^ 6 + (24685814238173161809655751177 : ℝ)
      / 2460937500000000000000 * hbGapLo * s ^ 7 + (10274604932265827590967 : ℝ) / 8789062500000000
      * hbGapLo * s ^ 8 + (10342987136104254323 : ℝ) / 123046875000000 * hbGapLo * s ^ 9
      + (10197834638597 : ℝ) / 3076171875 * hbGapLo * s ^ 10 + (262888816 : ℝ) / 4921875 * hbGapLo
      * s ^ 11 := by
    positivity
  linarith

private theorem hbScTriple_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbScTripleLow s := by
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (4194304 : ℝ) * hbScTripleLow s =
      (196505110090383883390155105836219026836282562276871 : ℝ)
      / 549316406250000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 11
      + (6714556972594985485530618641690135924085368607187015267 : ℝ)
      / 3845214843750000000000000000000000000000000000000000 * s * ((4 : ℝ) - s) ^ 10
      + (5639618345335267741996851903499211457815966000586510781 : ℝ)
      / 109863281250000000000000000000000000000000000000000 * s ^ 2 * ((4 : ℝ) - s) ^ 9
      + (23081544541202574894213621079508123441735944717775971381 : ℝ)
      / 36621093750000000000000000000000000000000000000000 * s ^ 3 * ((4 : ℝ) - s) ^ 8
      + (1640965859929826274773444602278338584454887935964359463601 : ℝ)
      / 384521484375000000000000000000000000000000000000000 * s ^ 4 * ((4 : ℝ) - s) ^ 7
      + (33891564357666722440340543169957642699285707357632639241407 : ℝ)
      / 1922607421875000000000000000000000000000000000000000 * s ^ 5 * ((4 : ℝ) - s) ^ 6
      + (88692554603234941276551067756120660333470525484108553581607 : ℝ)
      / 1922607421875000000000000000000000000000000000000000 * s ^ 6 * ((4 : ℝ) - s) ^ 5
      + (9792556803665931880373452052694555940448269749725829336467 : ℝ)
      / 128173828125000000000000000000000000000000000000000 * s ^ 7 * ((4 : ℝ) - s) ^ 4
      + (59194471343265154681743135196427849845188408045601917642001 : ℝ)
      / 769042968750000000000000000000000000000000000000000 * s ^ 8 * ((4 : ℝ) - s) ^ 3
      + (3661491770461311439181586843043278248208650029133946098763 : ℝ)
      / 85449218750000000000000000000000000000000000000000 * s ^ 9 * ((4 : ℝ) - s) ^ 2
      + (661741270894424716253804632877519677965837800050611383509 : ℝ)
      / 61035156250000000000000000000000000000000000000000 * s ^ 10 * ((4 : ℝ) - s)
      + (64228977891294851393984226134386997224148897476442443719 : ℝ)
      / 61035156250000000000000000000000000000000000000000 * s ^ 11 := by
    unfold hbScTripleLow
    ring
  have hprod : 0 ≤ (4194304 : ℝ) * hbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTriple_iv1 {s : ℝ} (hl : (4 : ℝ) ≤ s) (hh : s ≤ (8 : ℝ)) :
    0 ≤ hbScTripleLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have hz : 0 ≤ (8 : ℝ) - s := by linarith
  have key : (4194304 : ℝ) * hbScTripleLow s =
      (64228977891294851393984226134386997224148897476442443719 : ℝ)
      / 61035156250000000000000000000000000000000000000000 * ((8 : ℝ) - s) ^ 11
      + (751296242714062014413848342078994260965437944431122378309 : ℝ)
      / 61035156250000000000000000000000000000000000000000 * (s - (4 : ℝ)) * ((8 : ℝ) - s) ^ 10
      + (4915261375936233613422198771863922410203052050461100025963 : ℝ)
      / 85449218750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2 * ((8 : ℝ) - s) ^ 9
      + (101394353370928010386790675077493134570137228987501456493601 : ℝ)
      / 769042968750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 * ((8 : ℝ) - s) ^ 8
      + (62770081130357623643324427369715237225744674713443019278201 : ℝ)
      / 384521484375000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4 * ((8 : ℝ) - s) ^ 7
      + (69725549336214616623287211694123287423963612391963902242623 : ℝ)
      / 213623046875000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5 * ((8 : ℝ) - s) ^ 6
      + (941715598005580246578687939892831772073347632455700529321269 : ℝ)
      / 640869140625000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 6 * ((8 : ℝ) - s) ^ 5
      + (1573926829153041153049335033173907067570547633174623573584001 : ℝ)
      / 384521484375000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 7 * ((8 : ℝ) - s) ^ 4
      + (4937731754371715056171109507159128889572376425486794988336601 : ℝ)
      / 769042968750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 8 * ((8 : ℝ) - s) ^ 3
      + (498558934441494334241314838005765900154316540087772041558563 : ℝ)
      / 85449218750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 9 * ((8 : ℝ) - s) ^ 2
      + (1239478976994274295536616555386894294323933920600702367304363 : ℝ)
      / 427246093750000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 10 * ((8 : ℝ) - s)
      + (37532745147685615740057630553666370209309591798931732581119 : ℝ)
      / 61035156250000000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 11 := by
    unfold hbScTripleLow
    ring
  have hprod : 0 ≤ (4194304 : ℝ) * hbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTriple_tail {s : ℝ} (hS : (8 : ℝ) ≤ s) : 0 ≤ hbScTripleLow s := by
  have hy : 0 ≤ s - (8 : ℝ) := by linarith
  have key : hbScTripleLow s =
      (37532745147685615740057630553666370209309591798931732581119 : ℝ)
      / 61035156250000000000000000000000000000000000000000
      + (8252711996887590582239104986227081058964523239585205207209 : ℝ)
      / 8544921875000000000000000000000000000000000000000 * (s - (8 : ℝ))
      + (56851397301546134697032454991517988601455454212756919731 : ℝ)
      / 85449218750000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 2
      + (4086975612778594750777895408138079639951017844670287707 : ℝ)
      / 15380859375000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 3
      + (42227467736531464256769541879745420077813120940935817 : ℝ)
      / 615234375000000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 4
      + (1983655199118624498671174439838196549192164143979 : ℝ)
      / 164062500000000000000000000000000000000000 * (s - (8 : ℝ)) ^ 5
      + (2615174105659118887964539922605629034486391 : ℝ) / 1757812500000000000000000000000000000
      * (s - (8 : ℝ)) ^ 6 + (10522310372911534889072402754918906983 : ℝ)
      / 82031250000000000000000000000000 * (s - (8 : ℝ)) ^ 7 + (5204962744677311791531029334917 : ℝ)
      / 683593750000000000000000000 * (s - (8 : ℝ)) ^ 8 + (3654263796516914294595062551 : ℝ)
      / 12304687500000000000000000 * (s - (8 : ℝ)) ^ 9 + (2110967969947483439489 : ℝ)
      / 307617187500000000000 * (s - (8 : ℝ)) ^ 10 + (730802047065529 : ℝ) / 10253906250000000
      * (s - (8 : ℝ)) ^ 11 := by
    unfold hbScTripleLow
    ring
  rw [key]
  positivity

private theorem hbScTriple_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTripleLow s := by
  rcases le_or_gt s ((4 : ℝ)) with h0 | h0
  · exact hbScTriple_iv0 hs h0
  rcases le_or_gt s ((8 : ℝ)) with h1 | h1
  · exact hbScTriple_iv1 h0.le h1
  exact hbScTriple_tail h1.le

private theorem hbScTriple_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTripleVal s := by
  rw [hbScTriple_eq]
  exact le_trans (hbScTriple_low_nonneg hs) (hbScTriple_low_le hs)

private def hbScTailB0 (q : ℝ) : ℝ :=
  let p := (373 : ℝ) / 50 + q
  let L := (-9 : ℝ) / 4
  bernB0 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L

private def hbScTail0Exact (s : ℝ) : ℝ :=
  ((-4436577930297809472662549872087107927 : ℝ) / 390625000000000000000000000000000
    + (31488876083990220013689848917496413 : ℝ) / 3906250000000000000000000000000 * Real.sqrt 2) + (
    (-70287422893670900164025564576521 : ℝ) / 7031250000000000000000000000
    + (34305797607607305366759012540257303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-1023045803775327315846550788677 : ℝ) / 281250000000000000000000000
    + (740983536155122371200227037 : ℝ) / 281250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-9753185054224637121331 : ℝ) / 14062500000000000000 + (350481079619809448464747 : ℝ)
    / 625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-81902638865304800647 : ℝ)
    / 1125000000000000000 + (407588820479167307 : ℝ) / 5625000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-622818249087 : ℝ) / 156250000000 + (3197797713476159 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-556584673 : ℝ) / 6250000000 + (23515039 : ℝ) / 93750000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (63043 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbScTail0_eq (s : ℝ) : hbScTailB0 s = hbScTail0Exact s := by
  simp only [hbScTailB0, hbScTail0Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB0,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbScTail0Low (s : ℝ) : ℝ :=
  (16621631878920964317489268504861118042677881 : ℝ) / 390625000000000000000000000000000000000000
    - (9792454013872562572245895681484521256593027 : ℝ) / 70312500000000000000000000000000000000000
    * s + (2486316254812798565180378187155979769 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
    + (55962184368187407947283304007693351 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (16690444346550560436870943759 : ℝ) / 562500000000000000000000000 * s ^ 4
    + (76007439980018645848484561 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (830217232615316081 : ℝ) / 3125000000000000000 * s ^ 6 + (424553645773771 : ℝ)
    / 62500000000000000 * s ^ 7

private theorem hbScTail0_low_le {s : ℝ} (hs : 0 ≤ s) : hbScTail0Low s ≤ hbScTail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbScTail0Exact s - hbScTail0Low s =
      (31488876083990220013689848917496413 : ℝ) / 3906250000000000000000000000000 * hbGapLo
      + (34305797607607305366759012540257303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (740983536155122371200227037 : ℝ) / 281250000000000000000000 * hbGapLo * s ^ 2
      + (350481079619809448464747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (407588820479167307 : ℝ) / 5625000000000000 * hbGapLo * s ^ 4 + (3197797713476159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (23515039 : ℝ) / 93750000 * hbGapLo * s ^ 6
      + (63043 : ℝ) / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbScTail0Exact hbScTail0Low hbGapLo
    ring
  have hrem : 0 ≤
      (31488876083990220013689848917496413 : ℝ) / 3906250000000000000000000000000 * hbGapLo
      + (34305797607607305366759012540257303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (740983536155122371200227037 : ℝ) / 281250000000000000000000 * hbGapLo * s ^ 2
      + (350481079619809448464747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (407588820479167307 : ℝ) / 5625000000000000 * hbGapLo * s ^ 4 + (3197797713476159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (23515039 : ℝ) / 93750000 * hbGapLo * s ^ 6
      + (63043 : ℝ) / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbScTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ hbScTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail0Low s =
      (16621631878920964317489268504861118042677881 : ℝ)
      / 390625000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 7
      + (200587864506301671923919130942284351318470207 : ℝ)
      / 878906250000000000000000000000000000000000 * s * ((1 : ℝ) / 2 - s) ^ 6
      + (1750317705998077825330474213544697489358415459 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 2 - s) ^ 5
      + (199585115801003898368515787147368898159614739 : ℝ)
      / 351562500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 2 - s) ^ 4
      + (259592479105255797602190591841027265966903803 : ℝ)
      / 703125000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 2 - s) ^ 3
      + (33038700583186011096874758707909349966795899 : ℝ)
      / 219726562500000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 2 - s) ^ 2
      + (162127867574393639430615374142532683981002453 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 2 - s)
      + (5530169535707274687554068873623429869879209 : ℝ)
      / 585937500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail0_iv1 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbScTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail0Low s =
      (5530169535707274687554068873623429869879209 : ℝ) / 585937500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (302406373425017434323926411241835425088851103 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((1 : ℝ) - s) ^ 6
      + (342572561108679736727465590480591511528956571 : ℝ)
      / 878906250000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2 * ((1 : ℝ) - s) ^ 5
      + (78916499184624131038731593182128017941994417 : ℝ)
      / 78125000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3 * ((1 : ℝ) - s) ^ 4
      + (539783119511231482288059132346407724750312039 : ℝ)
      / 351562500000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4 * ((1 : ℝ) - s) ^ 3
      + (4750183846026812645387609044739957521601145209 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5 * ((1 : ℝ) - s) ^ 2
      + (31146941076223685662667442718996177717652399 : ℝ)
      / 48828125000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6 * ((1 : ℝ) - s)
      + (48894413117877019400009534399261657158827731 : ℝ)
      / 390625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7 := by
    unfold hbScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbScTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbScTail0Low s =
      (48894413117877019400009534399261657158827731 : ℝ)
      / 390625000000000000000000000000000000000000
      + (3723414528613986019949087961714487134822997 : ℝ) / 7812500000000000000000000000000000000000
      * (s - (1 : ℝ)) + (17143980172061987382946425331009982419 : ℝ)
      / 28125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (49549570061409706401970815781231117 : ℝ) / 187500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 3 + (30466881270033448597843627909 : ℝ) / 562500000000000000000000000
      * (s - (1 : ℝ)) ^ 4 + (108569948322544782064484561 : ℝ) / 18750000000000000000000000
      * (s - (1 : ℝ)) ^ 5 + (978811008636135931 : ℝ) / 3125000000000000000 * (s - (1 : ℝ)) ^ 6
      + (424553645773771 : ℝ) / 62500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbScTail0Low
    ring
  rw [key]
  positivity

private theorem hbScTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTail0Low s := by
  rcases le_or_gt s ((1 : ℝ) / 2) with h0 | h0
  · exact hbScTail0_iv0 hs h0
  rcases le_or_gt s ((1 : ℝ)) with h1 | h1
  · exact hbScTail0_iv1 h0.le h1
  exact hbScTail0_tail h1.le

private theorem hbScTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTailB0 s := by
  rw [hbScTail0_eq]
  exact le_trans (hbScTail0_low_nonneg hs) (hbScTail0_low_le hs)

private def hbScTailB1 (q : ℝ) : ℝ :=
  let p := (373 : ℝ) / 50 + q
  let L := (-9 : ℝ) / 4
  let U := (73 : ℝ) / 50 * ((73 : ℝ) / 50 - 3) + q ^ 2
  bernB1 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbScTail1Exact (s : ℝ) : ℝ :=
  ((-39929561350316425728917317587070071343 : ℝ) / 1171875000000000000000000000000000
    + (94467448127870981534457235029489239 : ℝ) / 3906250000000000000000000000000 * Real.sqrt 2) + (
    (-210863343328062731262119414529563 : ℝ) / 7031250000000000000000000000
    + (102918000785316445664580386707771909 : ℝ) / 4921875000000000000000000000000 * Real.sqrt
    2) * s + ((-1561571063640395868773576354473 : ℝ) / 140625000000000000000000000
    + (94160542618485717327963899 : ℝ) / 11718750000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-15301449378499121278697 : ℝ) / 7031250000000000000 + (1649544476747744069476729 : ℝ)
    / 937500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-53176868838207442483 : ℝ)
    / 225000000000000000 + (440917809750049909 : ℝ) / 1875000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-6329984780713 : ℝ) / 468750000000 + (10767526754403847 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-2990301631 : ℝ) / 9375000000 + (20683223 : ℝ) / 23437500 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (117437 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem hbScTail1_eq (s : ℝ) : hbScTailB1 s = hbScTail1Exact s := by
  simp only [hbScTailB1, hbScTail1Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB1,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbScTail1Low (s : ℝ) : ℝ :=
  (149582553159456694960658989572227263331100929 : ℝ) / 1171875000000000000000000000000000000000000
    - (29375825814901195320440276478054177252779081 : ℝ) / 70312500000000000000000000000000000000000
    * s + (909658332344371515863990105238464189 : ℝ) / 3515625000000000000000000000000000 * s ^ 2
    + (87784476084790580558837710271526319 : ℝ) / 281250000000000000000000000000000 * s ^ 3
    + (54123411836180194120155297299 : ℝ) / 562500000000000000000000000 * s ^ 4
    + (84795562582268317238915971 : ℝ) / 6250000000000000000000000 * s ^ 5
    + (2177474040262311851 : ℝ) / 2343750000000000000 * s ^ 6 + (790861895828789 : ℝ)
    / 31250000000000000 * s ^ 7

private theorem hbScTail1_low_le {s : ℝ} (hs : 0 ≤ s) : hbScTail1Low s ≤ hbScTail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbScTail1Exact s - hbScTail1Low s =
      (94467448127870981534457235029489239 : ℝ) / 3906250000000000000000000000000 * hbGapLo
      + (102918000785316445664580386707771909 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (94160542618485717327963899 : ℝ) / 11718750000000000000000 * hbGapLo * s ^ 2
      + (1649544476747744069476729 : ℝ) / 937500000000000000000 * hbGapLo * s ^ 3
      + (440917809750049909 : ℝ) / 1875000000000000 * hbGapLo * s ^ 4 + (10767526754403847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (20683223 : ℝ) / 23437500 * hbGapLo * s ^ 6
      + (117437 : ℝ) / 6562500 * hbGapLo * s ^ 7 := by
    unfold hbScTail1Exact hbScTail1Low hbGapLo
    ring
  have hrem : 0 ≤
      (94467448127870981534457235029489239 : ℝ) / 3906250000000000000000000000000 * hbGapLo
      + (102918000785316445664580386707771909 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (94160542618485717327963899 : ℝ) / 11718750000000000000000 * hbGapLo * s ^ 2
      + (1649544476747744069476729 : ℝ) / 937500000000000000000 * hbGapLo * s ^ 3
      + (440917809750049909 : ℝ) / 1875000000000000 * hbGapLo * s ^ 4 + (10767526754403847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (20683223 : ℝ) / 23437500 * hbGapLo * s ^ 6
      + (117437 : ℝ) / 6562500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbScTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ hbScTail1Low s := by
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail1Low s =
      (149582553159456694960658989572227263331100929 : ℝ)
      / 1171875000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 7
      + (601709492744015177790707967266354524658410621 : ℝ)
      / 878906250000000000000000000000000000000000 * s * ((1 : ℝ) / 2 - s) ^ 6
      + (5244741559896685363421472397651807049192496377 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 2 - s) ^ 5
      + (596446956046795440265726177966088628966094217 : ℝ)
      / 351562500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 2 - s) ^ 4
      + (772439187686346623425990456271479172925211409 : ℝ)
      / 703125000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 2 - s) ^ 3
      + (98112992678606507500250860593545052074512697 : ℝ)
      / 219726562500000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 2 - s) ^ 2
      + (487043636864192002877016071181500047036257359 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 2 - s)
      + (5645226414595803625438462885242196075629209 : ℝ)
      / 195312500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail1_iv1 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbScTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail1Low s =
      (5645226414595803625438462885242196075629209 : ℝ) / 195312500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (935553419613950510733476575899533364022303309 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((1 : ℝ) - s) ^ 6
      + (1065216644839063791785694199451230183777119713 : ℝ)
      / 878906250000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2213041161571327636499814816868095573258349259 : ℝ)
      / 703125000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3 * ((1 : ℝ) - s) ^ 4
      + (561203924272574478329177626762396053896062039 : ℝ)
      / 117187500000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4 * ((1 : ℝ) - s) ^ 3
      + (14828189772710535804544135063803269035233185627 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5 * ((1 : ℝ) - s) ^ 2
      + (875824323147667228084423903804360561006239773 : ℝ)
      / 439453125000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6 * ((1 : ℝ) - s)
      + (1376244663089890439946285470252766103854348737 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7 := by
    unfold hbScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbScTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbScTail1Low s =
      (1376244663089890439946285470252766103854348737 : ℝ)
      / 3515625000000000000000000000000000000000000
      + (105084722257915810197944282453379129557220919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (13518081492081664762910260452016402303 : ℝ) / 7031250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (239664362112987328534060491819526319 : ℝ)
      / 281250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (100618564537517396611267484249 : ℝ)
      / 562500000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (122956767188946220654915971 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (648169133893106519 : ℝ)
      / 585937500000000000 * (s - (1 : ℝ)) ^ 6 + (790861895828789 : ℝ) / 31250000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbScTail1Low
    ring
  rw [key]
  positivity

private theorem hbScTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTail1Low s := by
  rcases le_or_gt s ((1 : ℝ) / 2) with h0 | h0
  · exact hbScTail1_iv0 hs h0
  rcases le_or_gt s ((1 : ℝ)) with h1 | h1
  · exact hbScTail1_iv1 h0.le h1
  exact hbScTail1_tail h1.le

private theorem hbScTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTailB1 s := by
  rw [hbScTail1_eq]
  exact le_trans (hbScTail1_low_nonneg hs) (hbScTail1_low_le hs)

private def hbScTailB2 (q : ℝ) : ℝ :=
  let p := (373 : ℝ) / 50 + q
  let L := (-9 : ℝ) / 4
  let U := (73 : ℝ) / 50 * ((73 : ℝ) / 50 - 3) + q ^ 2
  bernB2 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbScTail2Exact (s : ℝ) : ℝ :=
  ((-119789763971513468062108866200068514029 : ℝ) / 3515625000000000000000000000000000
    + (850214411967892964229446533758403151 : ℝ) / 35156250000000000000000000000000 * Real.sqrt 2)
    + ((-210864417968024971272162135329563 : ℝ) / 7031250000000000000000000000
    + (102918608744114413806398951794771909 : ℝ) / 4921875000000000000000000000000 * Real.sqrt
    2) * s + ((-3177145608793544456935375451861 : ℝ) / 281250000000000000000000000
    + (2296754776706086079363826041 : ℝ) / 281250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-6389244926369134750159 : ℝ) / 2812500000000000000 + (10331539290410812804052579 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-3951633999400996511 : ℝ)
    / 15625000000000000 + (354652910899573793 : ℝ) / 1406250000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1717506858817 : ℝ) / 117187500000 + (163564335434381 : ℝ) / 7812500000000 * Real.sqrt
    2) * s ^ 5 + ((-269045733 : ℝ) / 781250000 + (5702797 : ℝ) / 5859375 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (32203 : ℝ) / 1640625 * Real.sqrt 2) * s ^ 7

private theorem hbScTail2_eq (s : ℝ) : hbScTailB2 s = hbScTail2Exact s := by
  simp only [hbScTailB2, hbScTail2Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB2,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbScTail2Low (s : ℝ) : ℝ :=
  (448711261229399038469590255923464480834302787 : ℝ) / 3515625000000000000000000000000000000000000
    - (29374289591988613864310308736797334735779081 : ℝ) / 70312500000000000000000000000000000000000
    * s + (7095614586228343182160751689458367717 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
    + (183251313191922805606840652037585223 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (4863596552736225637440765647 : ℝ) / 46875000000000000000000000 * s ^ 4
    + (35044333271061272615752891 : ℝ) / 2343750000000000000000000 * s ^ 5
    + (201570995444764963 : ℝ) / 195312500000000000 * s ^ 6 + (216866282614291 : ℝ)
    / 7812500000000000 * s ^ 7

private theorem hbScTail2_low_le {s : ℝ} (hs : 0 ≤ s) : hbScTail2Low s ≤ hbScTail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbScTail2Exact s - hbScTail2Low s =
      (850214411967892964229446533758403151 : ℝ) / 35156250000000000000000000000000 * hbGapLo
      + (102918608744114413806398951794771909 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (2296754776706086079363826041 : ℝ) / 281250000000000000000000 * hbGapLo * s ^ 2
      + (10331539290410812804052579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (354652910899573793 : ℝ) / 1406250000000000 * hbGapLo * s ^ 4 + (163564335434381 : ℝ)
      / 7812500000000 * hbGapLo * s ^ 5 + (5702797 : ℝ) / 5859375 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    unfold hbScTail2Exact hbScTail2Low hbGapLo
    ring
  have hrem : 0 ≤
      (850214411967892964229446533758403151 : ℝ) / 35156250000000000000000000000000 * hbGapLo
      + (102918608744114413806398951794771909 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (2296754776706086079363826041 : ℝ) / 281250000000000000000000 * hbGapLo * s ^ 2
      + (10331539290410812804052579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (354652910899573793 : ℝ) / 1406250000000000 * hbGapLo * s ^ 4 + (163564335434381 : ℝ)
      / 7812500000000 * hbGapLo * s ^ 5 + (5702797 : ℝ) / 5859375 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbScTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ hbScTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail2Low s =
      (448711261229399038469590255923464480834302787 : ℝ)
      / 3515625000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 7
      + (601655397201519480669843518261079499361410621 : ℝ)
      / 878906250000000000000000000000000000000000 * s * ((1 : ℝ) / 2 - s) ^ 6
      + (5238531002838723452657372554168727878309746377 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 2 - s) ^ 5
      + (594139041356260446141225489190448971453344217 : ℝ)
      / 351562500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 2 - s) ^ 4
      + (85124163728816144086724891521468793216634601 : ℝ)
      / 78125000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 2 - s) ^ 3
      + (97124062953129948414544015072014794748637697 : ℝ)
      / 219726562500000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 2 - s) ^ 2
      + (487921947239922586854661320482162433129507359 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 2 - s)
      + (51877665953267409513353958969703029532412881 : ℝ)
      / 1757812500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail2_iv1 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbScTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail2Low s =
      (51877665953267409513353958969703029532412881 : ℝ)
      / 1757812500000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (964652699451564879519249530669522393778053309 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((1 : ℝ) - s) ^ 6
      + (1103592380129983232655058375569099119967369713 : ℝ)
      / 878906250000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2297087760827691875724592017432044403082849259 : ℝ)
      / 703125000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1749156607046384433371008635918659657125436117 : ℝ)
      / 351562500000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4 * ((1 : ℝ) - s) ^ 3
      + (15416830935031779213598617185812738753662935627 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5 * ((1 : ℝ) - s) ^ 2
      + (911320271846998297824951470595735675635864773 : ℝ)
      / 439453125000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6 * ((1 : ℝ) - s)
      + (477777140488339936694203205175267117473449579 : ℝ)
      / 1171875000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7 := by
    unfold hbScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbScTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbScTail2Low s =
      (477777140488339936694203205175267117473449579 : ℝ)
      / 1171875000000000000000000000000000000000000
      + (109710311019166091519146221756588962474220919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (56749367588520861751543952744296151167 : ℝ) / 28125000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (512967339943615165670604341493585223 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (3046409127597502625272018249 : ℝ)
      / 15625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (50923702523554383251752891 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (7485081090695809 : ℝ) / 6103515625000000
      * (s - (1 : ℝ)) ^ 6 + (216866282614291 : ℝ) / 7812500000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbScTail2Low
    ring
  rw [key]
  positivity

private theorem hbScTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTail2Low s := by
  rcases le_or_gt s ((1 : ℝ) / 2) with h0 | h0
  · exact hbScTail2_iv0 hs h0
  rcases le_or_gt s ((1 : ℝ)) with h1 | h1
  · exact hbScTail2_iv1 h0.le h1
  exact hbScTail2_tail h1.le

private theorem hbScTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTailB2 s := by
  rw [hbScTail2_eq]
  exact le_trans (hbScTail2_low_nonneg hs) (hbScTail2_low_le hs)

private def hbScTailB3 (q : ℝ) : ℝ :=
  let p := (373 : ℝ) / 50 + q
  let L := (-9 : ℝ) / 4
  let U := (73 : ℝ) / 50 * ((73 : ℝ) / 50 - 3) + q ^ 2
  bernB3 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbScTail3Exact (s : ℝ) : ℝ :=
  ((-39930281293244446318822582287642271343 : ℝ) / 3515625000000000000000000000000000
    + (283407263572965559576780058750467717 : ℝ) / 35156250000000000000000000000000 * Real.sqrt 2)
    + ((-23429499177877713391356095125507 : ℝ) / 2343750000000000000000000000
    + (34306405566405263168737577627257303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-134631160660451057580346691449 : ℝ) / 35156250000000000000000000
    + (388942645004643374146459751 : ℝ) / 140625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-2774127732268017078683 : ℝ) / 3515625000000000000 + (224287634155029788960933 : ℝ)
    / 351562500000000000000 * Real.sqrt 2) * s ^ 3 + ((-1570873928940669641 : ℝ) / 17578125000000000
    + (31465433220077047 : ℝ) / 351562500000000 * Real.sqrt 2) * s ^ 4 + (
    (-100354058409 : ℝ) / 19531250000 + (131465678923367 : ℝ) / 17578125000000 * Real.sqrt
    2) * s ^ 5 + ((-98785903 : ℝ) / 878906250 + (5937787 : ℝ) / 17578125 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (29648 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem hbScTail3_eq (s : ℝ) : hbScTailB3 s = hbScTail3Exact s := by
  simp only [hbScTailB3, hbScTail3Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB3,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbScTail3Low (s : ℝ) : ℝ :=
  (149558288661269524617277354305412753225100929 : ℝ) / 3515625000000000000000000000000000000000000
    - (1087879754551132223603294748629742082177003 : ℝ) / 7812500000000000000000000000000000000000
    * s + (1152332090782276102169483678953316987 : ℝ) / 14062500000000000000000000000000000 * s ^ 2
    + (3977784086712225483161035868889121 : ℝ) / 35156250000000000000000000000000 * s ^ 3
    + (1308136382686710802373992139 : ℝ) / 35156250000000000000000000 * s ^ 4
    + (3186729785050182376829993 : ℝ) / 585937500000000000000000 * s ^ 5 + (642158084586427519 : ℝ)
    / 1757812500000000000 * s ^ 6 + (12478751100341 : ℝ) / 1464843750000000 * s ^ 7

private theorem hbScTail3_low_le {s : ℝ} (hs : 0 ≤ s) : hbScTail3Low s ≤ hbScTail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbScTail3Exact s - hbScTail3Low s =
      (283407263572965559576780058750467717 : ℝ) / 35156250000000000000000000000000 * hbGapLo
      + (34306405566405263168737577627257303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (388942645004643374146459751 : ℝ) / 140625000000000000000000 * hbGapLo * s ^ 2
      + (224287634155029788960933 : ℝ) / 351562500000000000000 * hbGapLo * s ^ 3
      + (31465433220077047 : ℝ) / 351562500000000 * hbGapLo * s ^ 4 + (131465678923367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (5937787 : ℝ) / 17578125 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold hbScTail3Exact hbScTail3Low hbGapLo
    ring
  have hrem : 0 ≤
      (283407263572965559576780058750467717 : ℝ) / 35156250000000000000000000000000 * hbGapLo
      + (34306405566405263168737577627257303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (388942645004643374146459751 : ℝ) / 140625000000000000000000 * hbGapLo * s ^ 2
      + (224287634155029788960933 : ℝ) / 351562500000000000000 * hbGapLo * s ^ 3
      + (31465433220077047 : ℝ) / 351562500000000 * hbGapLo * s ^ 4 + (131465678923367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (5937787 : ℝ) / 17578125 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbScTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ hbScTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail3Low s =
      (149558288661269524617277354305412753225100929 : ℝ)
      / 3515625000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 7
      + (200533768963720480502550040424049326021470207 : ℝ)
      / 878906250000000000000000000000000000000000 * s * ((1 : ℝ) / 2 - s) ^ 6
      + (1744107148916523771483969259698098318475665459 : ℝ)
      / 3515625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 2 - s) ^ 5
      + (197277201098772620741106422209809240646864739 : ℝ)
      / 351562500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 2 - s) ^ 4
      + (253270764226132827183739515102927231991403803 : ℝ)
      / 703125000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 2 - s) ^ 3
      + (32049770158062560883429851849659092640920899 : ℝ)
      / 219726562500000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 2 - s) ^ 2
      + (54335327658281232779433787528785023358084151 : ℝ)
      / 1171875000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 2 - s)
      + (5887011048045859699308923119277851487129209 : ℝ)
      / 585937500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail3_iv1 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbScTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbScTail3Low s =
      (5887011048045859699308923119277851487129209 : ℝ) / 585937500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (36833660562334279600405353270331606093844567 : ℝ)
      / 390625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((1 : ℝ) - s) ^ 6
      + (380944523761497470631739632668580447719206571 : ℝ)
      / 878906250000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2 * ((1 : ℝ) - s) ^ 5
      + (264761932425717866664732520375753663767483251 : ℝ)
      / 234375000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3 * ((1 : ℝ) - s) ^ 4
      + (67257713206239432677848360763551024465284671 : ℝ)
      / 39062500000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4 * ((1 : ℝ) - s) ^ 3
      + (5338731643952390848145135624305907240030895209 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5 * ((1 : ℝ) - s) ^ 2
      + (315811388019700962148438183401860714088496591 : ℝ)
      / 439453125000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6 * ((1 : ℝ) - s)
      + (497122112630837445790648395949270162995449579 : ℝ)
      / 3515625000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7 := by
    unfold hbScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbScTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbScTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbScTail3Low s =
      (497122112630837445790648395949270162995449579 : ℝ)
      / 3515625000000000000000000000000000000000000
      + (12711515790110058977960444059066739043468991 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (9909590148069296425979506175220262187 : ℝ) / 14062500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (11389712873248035566355000224889121 : ℝ)
      / 35156250000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (2467284894501980211122990039 : ℝ)
      / 35156250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (4575867463465901814829993 : ℝ)
      / 585937500000000000000000 * (s - (1 : ℝ)) ^ 5 + (746979593829291919 : ℝ)
      / 1757812500000000000 * (s - (1 : ℝ)) ^ 6 + (12478751100341 : ℝ) / 1464843750000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbScTail3Low
    ring
  rw [key]
  positivity

private theorem hbScTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTail3Low s := by
  rcases le_or_gt s ((1 : ℝ) / 2) with h0 | h0
  · exact hbScTail3_iv0 hs h0
  rcases le_or_gt s ((1 : ℝ)) with h1 | h1
  · exact hbScTail3_iv1 h0.le h1
  exact hbScTail3_tail h1.le

private theorem hbScTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbScTailB3 s := by
  rw [hbScTail3_eq]
  exact le_trans (hbScTail3_low_nonneg hs) (hbScTail3_low_le hs)

private def hbSp2PairVal (s : ℝ) : ℝ :=
  let D := (3 : ℝ) + s
  let C2 := D * (D - 3) + (6 : ℝ)
  hbPair_c0 D 1 + hbPair_c1 D 1 * C2 + hbPair_c2 D 1 * C2 ^ 2 + hbPair_c3 D 1 * C2 ^ 3

private def hbSp2PairExact (s : ℝ) : ℝ :=
  ((-7784047473716644475296093767788481343 : ℝ) / 195312500000000000000000000000000
    + (8256230389323672792008538361972911343 : ℝ) / 292968750000000000000000000000000 * Real.sqrt 2)
    + ((-7347743353943990990064927877112821 : ℝ) / 153808593750000000000000000000
    + (83170809536661245649949760836990727 : ℝ) / 2460937500000000000000000000000 * Real.sqrt 2) * s
    + ((-464621237382881427993345398041 : ℝ) / 17578125000000000000000000
    + (82176038200139732572294198111 : ℝ) / 4394531250000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-180078464246520801642337 : ℝ) / 21972656250000000000 + (1018307097677162572123397 : ℝ)
    / 175781250000000000000 * Real.sqrt 2) * s ^ 3 + ((-1422718111599784641 : ℝ) / 976562500000000
    + (1130255027759666137 : ℝ) / 1098632812500000 * Real.sqrt 2) * s ^ 4 + (
    (-52975070490121 : ℝ) / 366210937500 + (299628046065101 : ℝ) / 2929687500000 * Real.sqrt
    2) * s ^ 5 + ((-1075882709 : ℝ) / 146484375 + (2306849168 : ℝ) / 439453125 * Real.sqrt
    2) * s ^ 6 + ((-237184 : ℝ) / 1640625 + (59296 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem hbSp2Pair_eq (s : ℝ) : hbSp2PairVal s = hbSp2PairExact s := by
  simp only [hbSp2PairVal, hbSp2PairExact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, hbPhiA_c0,
    hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp2PairLow (s : ℝ) : ℝ :=
  (59335263886707149948421993115910807032097 : ℝ) / 9765625000000000000000000000000000000000000
    + (5739317693461348549827125100503290132614299 : ℝ) / 246093750000000000000000000000000000000000
    * s + (5915837875245723450695196398983468307 : ℝ) / 439453125000000000000000000000000000 * s ^ 2
    - (52400577949077982243467340422911 : ℝ) / 17578125000000000000000000000000 * s ^ 3
    - (71196211838567777212451177 : ℝ) / 36621093750000000000000000 * s ^ 4
    - (6251750927905385615063 : ℝ) / 292968750000000000000000 * s ^ 5 + (24117536616354589 : ℝ)
    / 305175781250000000 * s ^ 6 + (44961319321483 : ℝ) / 5126953125000000 * s ^ 7

private theorem hbSp2Pair_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp2PairLow s ≤ hbSp2PairExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp2PairExact s - hbSp2PairLow s =
      (8256230389323672792008538361972911343 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (83170809536661245649949760836990727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (82176038200139732572294198111 : ℝ) / 4394531250000000000000000 * hbGapLo * s ^ 2
      + (1018307097677162572123397 : ℝ) / 175781250000000000000 * hbGapLo * s ^ 3
      + (1130255027759666137 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (299628046065101 : ℝ)
      / 2929687500000 * hbGapLo * s ^ 5 + (2306849168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold hbSp2PairExact hbSp2PairLow hbGapLo
    ring
  have hrem : 0 ≤
      (8256230389323672792008538361972911343 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (83170809536661245649949760836990727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (82176038200139732572294198111 : ℝ) / 4394531250000000000000000 * hbGapLo * s ^ 2
      + (1018307097677162572123397 : ℝ) / 175781250000000000000 * hbGapLo * s ^ 3
      + (1130255027759666137 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (299628046065101 : ℝ)
      / 2929687500000 * hbGapLo * s ^ 5 + (2306849168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp2Pair_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ hbSp2PairLow s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2PairLow s =
      (59335263886707149948421993115910807032097 : ℝ) / 9765625000000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (28722755318680780602262879601480567328972649777 : ℝ)
      / 615234375000000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (205386723459338621378088615146298476495332434331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (12923354665502438935421451041904208352701737753 : ℝ)
      / 13671875000000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (165504667114318239771977896247392700356587134777 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (615948534734056460408869148534422855135775889331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (74673130450728135325024662893046537746776708259 : ℝ)
      / 205078125000000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1495311636627146406590548125065480741100691291 : ℝ)
      / 29296875000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSp2PairLow
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2PairLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Pair_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbSp2PairLow s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2PairLow s =
      (1495311636627146406590548125065480741100691291 : ℝ)
      / 29296875000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 7
      + (23955803312910737506949684454456858293697012753 : ℝ)
      / 68359375000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (565445565518129849933708177000255523553433829331 : ℝ)
      / 615234375000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (45548730267035327831785710582927667521805368259 : ℝ)
      / 41015625000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (68213579024575072612524630094922192786087599777 : ℝ)
      / 123046875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3
      + (36425652790680607045945357165099187539477284331 : ℝ)
      / 615234375000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (12364053018343078466743799678930865248876863259 : ℝ)
      / 205078125000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (5776990473939334247098008734129750540540858873 : ℝ)
      / 87890625000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold hbSp2PairLow
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2PairLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Pair_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ hbSp2PairLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : hbSp2PairLow s =
      (5776990473939334247098008734129750540540858873 : ℝ)
      / 87890625000000000000000000000000000000000000
      + (49196074833599628541514205787113036147974299 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (4 : ℝ))
      + (118408981808854880172850758368110168307 : ℝ) / 439453125000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (2500145175429378684652302820217089 : ℝ)
      / 17578125000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (442380191512136307316630441 : ℝ)
      / 12207031250000000000000000 * (s - (4 : ℝ)) ^ 4 + (1412673623685377944944937 : ℝ)
      / 292968750000000000000000 * (s - (4 : ℝ)) ^ 5 + (297159206456478767 : ℝ) / 915527343750000000
      * (s - (4 : ℝ)) ^ 6 + (44961319321483 : ℝ) / 5126953125000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold hbSp2PairLow
    ring
  rw [key]
  positivity

private theorem hbSp2Pair_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2PairLow s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact hbSp2Pair_iv0 hs h0
  rcases le_or_gt s ((4 : ℝ)) with h1 | h1
  · exact hbSp2Pair_iv1 h0.le h1
  exact hbSp2Pair_tail h1.le

private theorem hbSp2Pair_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2PairVal s := by
  rw [hbSp2Pair_eq]
  exact le_trans (hbSp2Pair_low_nonneg hs) (hbSp2Pair_low_le hs)

private def hbSp2TailB0 (q : ℝ) : ℝ :=
  let p := (5 : ℝ) + q
  let L := (6 : ℝ)
  bernB0 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L

private def hbSp2Tail0Exact (s : ℝ) : ℝ :=
  ((-1298280584507972442929997888081393781 : ℝ) / 1171875000000000000000000000000000
    + (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2) + (
    (-36173069370061559726797988677 : ℝ) / 28125000000000000000000000
    + (4659118992836080134917607578657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-192805853366997575901797988677 : ℝ) / 281250000000000000000000000
    + (519684709995981622228169 : ℝ) / 1125000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-11274573416877440647 : ℝ) / 56250000000000000 + (82222748806547282304747 : ℝ)
    / 625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-36320883701877440647 : ℝ)
    / 1125000000000000000 + (529194901556159 : ℝ) / 22500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-1669754019 : ℝ) / 625000000 + (1474839901556159 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((-556584673 : ℝ) / 6250000000 + (63043 : ℝ) / 375000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (63043 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbSp2Tail0_eq (s : ℝ) : hbSp2TailB0 s = hbSp2Tail0Exact s := by
  simp only [hbSp2TailB0, hbSp2Tail0Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB0,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp2Tail0Low (s : ℝ) : ℝ :=
  (582403194072778027163363806340202945268991 : ℝ) / 4687500000000000000000000000000000000000
    + (3695744694338092069699600311080777957806973 : ℝ) / 70312500000000000000000000000000000000000
    * s - (3627824843535278525084149625559947 : ℝ) / 112500000000000000000000000000000 * s ^ 2
    - (8093260320969598190765513051586649 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (2197693288022826306413683 : ℝ) / 2250000000000000000000000 * s ^ 4
    + (19431999133505190866804561 : ℝ) / 18750000000000000000000000 * s ^ 5 + (1858706174416397 : ℝ)
    / 12500000000000000 * s ^ 6 + (424553645773771 : ℝ) / 62500000000000000 * s ^ 7

private theorem hbSp2Tail0_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp2Tail0Low s ≤ hbSp2Tail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp2Tail0Exact s - hbSp2Tail0Low s =
      (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * hbGapLo
      + (4659118992836080134917607578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (519684709995981622228169 : ℝ) / 1125000000000000000000 * hbGapLo * s ^ 2
      + (82222748806547282304747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (529194901556159 : ℝ) / 22500000000000 * hbGapLo * s ^ 4 + (1474839901556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (63043 : ℝ) / 375000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbSp2Tail0Exact hbSp2Tail0Low hbGapLo
    ring
  have hrem : 0 ≤
      (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * hbGapLo
      + (4659118992836080134917607578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (519684709995981622228169 : ℝ) / 1125000000000000000000 * hbGapLo * s ^ 2
      + (82222748806547282304747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (529194901556159 : ℝ) / 22500000000000 * hbGapLo * s ^ 4 + (1474839901556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (63043 : ℝ) / 375000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp2Tail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ hbSp2Tail0Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2Tail0Low s =
      (582403194072778027163363806340202945268991 : ℝ) / 4687500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (68543824766317876991552400287882865168858001 : ℝ)
      / 70312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (218736380356143987080144428666233395753415841 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (72638589370638129319487324857988779700085893 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (66324329786696640862358211885298478715699839 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (32140508755384630147877572240213739498788271 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (36409773828494811549588100012844711246927731 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (1041890452591140681532386473926027864882937 : ℝ)
      / 23437500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSp2Tail0Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail0_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ hbSp2Tail0Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp2Tail0Low s =
      (1041890452591140681532386473926027864882937 : ℝ) / 23437500000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (292293246847470513869522478444950442406973 : ℝ)
      / 1406250000000000000000000000000000000000 * (s - (2 : ℝ)) * ((3 : ℝ) - s) ^ 6
      + (24019625370798327318916297921480423609466869 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (733477962309052060805931315223694046490649 : ℝ) / 3515625000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 * ((3 : ℝ) - s) ^ 4 + (587031643436612763202804663411760843769569 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (3820994621567283748821148733257143427364813 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (2176806091486340158437433634676822856876703 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((3 : ℝ) - s)
      + (56093780477067709122952793617579663922997 : ℝ) / 976562500000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold hbSp2Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp2Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail0_iv2 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbSp2Tail0Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp2Tail0Low s =
      (56093780477067709122952793617579663922997 : ℝ) / 976562500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (45658500263452550003749247793136186949997461 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (108144404039629831383507387592513361424206651 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (36752901412396371969860478685029548796870469 : ℝ)
      / 4687500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (8171242188803971356812080693479286852420919 : ℝ) / 703125000000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3 + (706787237163495636284870302397881540093676059 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (55272013925944923680033086784028884852338721 : ℝ)
      / 11718750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (21781693906544315080374078637044498003420919 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold hbSp2Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp2Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail0_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ hbSp2Tail0Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : hbSp2Tail0Low s =
      (21781693906544315080374078637044498003420919 : ℝ) / 23437500000000000000000000000000000000000
      + (13975943164640119400850792297084572106422997 : ℝ)
      / 7812500000000000000000000000000000000000 * (s - (4 : ℝ))
      + (713931615534161870937969058453160477 : ℝ) / 562500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (78422863437842661278517037249471117 : ℝ)
      / 187500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (816833019692102641133723147 : ℝ)
      / 11250000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (129140428906491599666804561 : ℝ)
      / 18750000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (21181032953747573 : ℝ) / 62500000000000000
      * (s - (4 : ℝ)) ^ 6 + (424553645773771 : ℝ) / 62500000000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold hbSp2Tail0Low
    ring
  rw [key]
  positivity

private theorem hbSp2Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2Tail0Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact hbSp2Tail0_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ)) with h1 | h1
  · exact hbSp2Tail0_iv1 h0.le h1
  rcases le_or_gt s ((4 : ℝ)) with h2 | h2
  · exact hbSp2Tail0_iv2 h1.le h2
  exact hbSp2Tail0_tail h2.le

private theorem hbSp2Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2TailB0 s := by
  rw [hbSp2Tail0_eq]
  exact le_trans (hbSp2Tail0_low_nonneg hs) (hbSp2Tail0_low_le hs)

private def hbSp2TailB1 (q : ℝ) : ℝ :=
  let p := (5 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB1 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp2Tail1Exact (s : ℝ) : ℝ :=
  ((-1298280584507972442929997888081393781 : ℝ) / 390625000000000000000000000000000
    + (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * Real.sqrt 2) + (
    (-74298528427479903404790205937 : ℝ) / 18750000000000000000000000
    + (4747696101662701955183504453657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt 2) * s
    + ((-33984993680548584778686950497 : ℝ) / 15625000000000000000000000
    + (36464479485016009291023 : ℝ) / 25000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-367389600701808047491 : ℝ) / 562500000000000000 + (1213135383898302983430187 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-24285515407049074483 : ℝ)
    / 225000000000000000 + (2987558638791239 : ℝ) / 37500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-6904748377 : ℝ) / 750000000 + (5128502313843847 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((-2990301631 : ℝ) / 9375000000 + (9029 : ℝ) / 15000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (117437 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem hbSp2Tail1_eq (s : ℝ) : hbSp2TailB1 s = hbSp2Tail1Exact s := by
  simp only [hbSp2TailB1, hbSp2Tail1Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB1,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp2Tail1Low (s : ℝ) : ℝ :=
  (582403194072778027163363806340202945268991 : ℝ) / 1562500000000000000000000000000000000000
    + (3044785422543998061149784299713643582806973 : ℝ) / 23437500000000000000000000000000000000000
    * s - (280742845640546210996046590359549 : ℝ) / 2500000000000000000000000000000 * s ^ 2
    - (12131549060912363746059616053473681 : ℝ) / 281250000000000000000000000000000 * s ^ 3
    + (53238013253814128930822929 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (23047069379265495930835971 : ℝ) / 6250000000000000000000000 * s ^ 5 + (798445164503873 : ℝ)
    / 1500000000000000 * s ^ 6 + (790861895828789 : ℝ) / 31250000000000000 * s ^ 7

private theorem hbSp2Tail1_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp2Tail1Low s ≤ hbSp2Tail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp2Tail1Exact s - hbSp2Tail1Low s =
      (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * hbGapLo
      + (4747696101662701955183504453657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (36464479485016009291023 : ℝ) / 25000000000000000000 * hbGapLo * s ^ 2
      + (1213135383898302983430187 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (2987558638791239 : ℝ) / 37500000000000 * hbGapLo * s ^ 4 + (5128502313843847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (9029 : ℝ) / 15000 * hbGapLo * s ^ 6 + (117437 : ℝ)
      / 6562500 * hbGapLo * s ^ 7 := by
    unfold hbSp2Tail1Exact hbSp2Tail1Low hbGapLo
    ring
  have hrem : 0 ≤
      (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * hbGapLo
      + (4747696101662701955183504453657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (36464479485016009291023 : ℝ) / 25000000000000000000 * hbGapLo * s ^ 2
      + (1213135383898302983430187 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (2987558638791239 : ℝ) / 37500000000000 * hbGapLo * s ^ 4 + (5128502313843847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (9029 : ℝ) / 15000 * hbGapLo * s ^ 6 + (117437 : ℝ)
      / 6562500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp2Tail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ hbSp2Tail1Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2Tail1Low s =
      (582403194072778027163363806340202945268991 : ℝ) / 1562500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (67241906222729688974452768265148596418858001 : ℝ)
      / 23437500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (69822191497310857459301754485081521084471947 : ℝ)
      / 7812500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (201826953979790649421676628555170777350257679 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (58339665924158211711621670751278319715699839 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (25817051020256801737595960361969527248788271 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (73059667607129869853547476101819336240783193 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (541559781508902780028760669021596614882937 : ℝ) / 7812500000000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp2Tail1Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail1_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ hbSp2Tail1Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 128 * hbSp2Tail1Low s =
      (541559781508902780028760669021596614882937 : ℝ) / 7812500000000000000000000000000000000000
      * ((5 : ℝ) / 2 - s) ^ 7 + (48765831784087252927756067319991798723670981 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((5 : ℝ) / 2 - s) ^ 6
      + (104768847877711328624084622708612059281973 : ℝ) / 156250000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (1897805686092550864219658249314245516168091 : ℝ) / 3125000000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4 + (372533792131515315442734351897272405218541 : ℝ)
      / 1562500000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (1457319181198393096189264735773902717354657 : ℝ)
      / 46875000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (37019522154566876750753811991936276434383 : ℝ) / 1953125000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 6 * ((5 : ℝ) / 2 - s) + (338893729191388688549803423571793138262757 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold hbSp2Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbSp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail1_iv2 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ hbSp2Tail1Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbSp2Tail1Low s =
      (338893729191388688549803423571793138262757 : ℝ) / 28125000000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (10528577724134196536215982593303053887558707 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (12746939629159182996314882060715764820346111 : ℝ)
      / 15625000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (16235920965216533545115008779890412221114813 : ℝ)
      / 7031250000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (102898554759711768216918665599977625032880171 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (5135386354341557362011805948280997563126703 : ℝ) / 1562500000000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (73545470395710776439718151714854211151574003 : ℝ)
      / 46875000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (302679107322778190891662110618385241768991 : ℝ) / 976562500000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold hbSp2Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbSp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail1_iv3 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbSp2Tail1Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp2Tail1Low s =
      (302679107322778190891662110618385241768991 : ℝ) / 976562500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (79004799694969431769679552036811950699997461 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (59542857492303556615060159965746584953902217 : ℝ)
      / 3906250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (523188602701386632655268262063623450671834221 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (37345504981110767522118422643009699544762757 : ℝ) / 703125000000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3 + (347712429729328414986238099900089148781225353 : ℝ)
      / 7812500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (714849020137763681919334541282460066483548489 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (275445368258776586179521032684496909530788271 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold hbSp2Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail1_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ hbSp2Tail1Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : hbSp2Tail1Low s =
      (275445368258776586179521032684496909530788271 : ℝ)
      / 70312500000000000000000000000000000000000
      + (498419537535908739417978146226558233748420919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (4 : ℝ))
      + (298290097195644321434728968965081459 : ℝ) / 62500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (430504498531887923488288546746526319 : ℝ)
      / 281250000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (591576967962135766408183577 : ℝ)
      / 2250000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (156037505229347416730835971 : ℝ)
      / 6250000000000000000000000 * (s - (4 : ℝ)) ^ 5 + (232670444062220677 : ℝ)
      / 187500000000000000 * (s - (4 : ℝ)) ^ 6 + (790861895828789 : ℝ) / 31250000000000000
      * (s - (4 : ℝ)) ^ 7 := by
    unfold hbSp2Tail1Low
    ring
  rw [key]
  positivity

private theorem hbSp2Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2Tail1Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact hbSp2Tail1_iv0 hs h0
  rcases le_or_gt s ((5 : ℝ) / 2) with h1 | h1
  · exact hbSp2Tail1_iv1 h0.le h1
  rcases le_or_gt s ((3 : ℝ)) with h2 | h2
  · exact hbSp2Tail1_iv2 h1.le h2
  rcases le_or_gt s ((4 : ℝ)) with h3 | h3
  · exact hbSp2Tail1_iv3 h2.le h3
  exact hbSp2Tail1_tail h3.le

private theorem hbSp2Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2TailB1 s := by
  rw [hbSp2Tail1_eq]
  exact le_trans (hbSp2Tail1_low_nonneg hs) (hbSp2Tail1_low_le hs)

private def hbSp2TailB2 (q : ℝ) : ℝ :=
  let p := (5 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB2 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp2Tail2Exact (s : ℝ) : ℝ :=
  ((-1298280584507972442929997888081393781 : ℝ) / 390625000000000000000000000000000
    + (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * Real.sqrt 2) + (
    (-1906272952870917183899610863 : ℝ) / 468750000000000000000000
    + (4836273210489323775449401328657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt 2) * s
    + ((-214496121323469235869695417287 : ℝ) / 93750000000000000000000000
    + (573281605061385106502521 : ℝ) / 375000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-393134114430328053281 : ℝ) / 562500000000000000 + (2615507664405959161492579 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-5464718233369589533 : ℝ)
    / 46875000000000000 + (4915349023288361 : ℝ) / 56250000000000 * Real.sqrt 2) * s ^ 4 + (
    (-9352100357 : ℝ) / 937500000 + (235557351663143 : ℝ) / 23437500000000 * Real.sqrt 2) * s ^ 5
    + ((-269045733 : ℝ) / 781250000 + (62131 : ℝ) / 93750 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (32203 : ℝ) / 1640625 * Real.sqrt 2) * s ^ 7

private theorem hbSp2Tail2_eq (s : ℝ) : hbSp2TailB2 s = hbSp2Tail2Exact s := by
  simp only [hbSp2TailB2, hbSp2Tail2Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB2,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp2Tail2Low (s : ℝ) : ℝ :=
  (582403194072778027163363806340202945268991 : ℝ) / 1562500000000000000000000000000000000000
    + (2393826150749904052599968288346509207806973 : ℝ) / 23437500000000000000000000000000000000000
    * s - (4724186435882408948538959435226523 : ℝ) / 37500000000000000000000000000000 * s ^ 2
    - (23245473281769057717884172609134777 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (13123045749100855398952519 : ℝ) / 1875000000000000000000000 * s ^ 4
    + (9932589251297630626072891 : ℝ) / 2343750000000000000000000 * s ^ 5 + (1852700496120349 : ℝ)
    / 3125000000000000 * s ^ 6 + (216866282614291 : ℝ) / 7812500000000000 * s ^ 7

private theorem hbSp2Tail2_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp2Tail2Low s ≤ hbSp2Tail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp2Tail2Exact s - hbSp2Tail2Low s =
      (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * hbGapLo
      + (4836273210489323775449401328657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (573281605061385106502521 : ℝ) / 375000000000000000000 * hbGapLo * s ^ 2
      + (2615507664405959161492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (4915349023288361 : ℝ) / 56250000000000 * hbGapLo * s ^ 4 + (235557351663143 : ℝ)
      / 23437500000000 * hbGapLo * s ^ 5 + (62131 : ℝ) / 93750 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    unfold hbSp2Tail2Exact hbSp2Tail2Low hbGapLo
    ring
  have hrem : 0 ≤
      (40839132686761915591594110888443 : ℝ) / 15625000000000000000000000000 * hbGapLo
      + (4836273210489323775449401328657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (573281605061385106502521 : ℝ) / 375000000000000000000 * hbGapLo * s ^ 2
      + (2615507664405959161492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (4915349023288361 : ℝ) / 56250000000000 * hbGapLo * s ^ 4 + (235557351663143 : ℝ)
      / 23437500000000 * hbGapLo * s ^ 5 + (62131 : ℝ) / 93750 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp2Tail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ hbSp2Tail2Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2Tail2Low s =
      (582403194072778027163363806340202945268991 : ℝ) / 1562500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (65939987679141500957353136242414327668858001 : ℝ)
      / 23437500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (200372453852217904816311819869255730753415841 : ℝ)
      / 23437500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (186465383920951472845639997901375215600257679 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (153024424077163498064341410581774482147099517 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (6781895946979974401662076871241771666262757 : ℝ) / 1562500000000000000000000000000000000000
      * s ^ 5 * ((2 : ℝ) - s) ^ 2 + (44855805512541351088485273040104538740783193 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (2221060889578515138426299402054488283946433 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail2_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (9 : ℝ) / 4) :
    0 ≤ hbSp2Tail2Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (9 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 16384 * hbSp2Tail2Low s =
      (2221060889578515138426299402054488283946433 : ℝ) / 70312500000000000000000000000000000000000
      * ((9 : ℝ) / 4 - s) ^ 7 + (47535515265452551316185794644664111573921043 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((9 : ℝ) / 4 - s) ^ 6
      + (5767348587187222707499041659496247236015327 : ℝ)
      / 15625000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((9 : ℝ) / 4 - s) ^ 5
      + (23654346987666723214814720486014014387950381 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((9 : ℝ) / 4 - s) ^ 4
      + (74827842635395331636364678034773719502169 : ℝ) / 281250000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 4 * ((9 : ℝ) / 4 - s) ^ 3
      + (8838669380429873799762151250918211364479719 : ℝ)
      / 93750000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((9 : ℝ) / 4 - s) ^ 2
      + (932918226810676090710502672252523948504273 : ℝ) / 46875000000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 6 * ((9 : ℝ) / 4 - s) + (88734695042277409965170974091716552238239 : ℝ)
      / 31250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * hbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail2_iv2 {s : ℝ} (hl : (9 : ℝ) / 4 ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ hbSp2Tail2Low s := by
  have hy : 0 ≤ s - (9 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 16384 * hbSp2Tail2Low s =
      (88734695042277409965170974091716552238239 : ℝ) / 31250000000000000000000000000000000000000
      * ((5 : ℝ) / 2 - s) ^ 7 + (465255184538574759279043891836761824249373 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (9 : ℝ) / 4) * ((5 : ℝ) / 2 - s) ^ 6
      + (1761955017525510986786634517594041552882679 : ℝ)
      / 18750000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (7809310863219656281294975219298971161104657 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (26382136956316983619398694464378822475317733 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (5187323005109735217743878973264860954334519 : ℝ)
      / 11718750000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (61393416343058669325454916532280427211222071 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 6 * ((5 : ℝ) / 2 - s)
      + (1236011615012647177369981917839809544512757 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * hbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail2_iv3 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ hbSp2Tail2Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbSp2Tail2Low s =
      (1236011615012647177369981917839809544512757 : ℝ) / 28125000000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (34193901616634642149196592420449787481308707 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (103980328752387608402716868498095218523538333 : ℝ)
      / 46875000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (37963674958725361926218490069918293096114813 : ℝ)
      / 7031250000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (214057439833628975595061453709013844189130171 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (29288945031442183296034546420606014158130109 : ℝ)
      / 4687500000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (130310984245751774436397716548064157401574003 : ℝ)
      / 46875000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (507024815162536342433148815384031491768991 : ℝ) / 976562500000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail2_iv4 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbSp2Tail2Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp2Tail2Low s =
      (507024815162536342433148815384031491768991 : ℝ) / 976562500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (125229522596166542149909286405487714449997461 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (270022872891288287671147528564466148299206651 : ℝ)
      / 11718750000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (760184307150977909388046580225730962171834221 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (52508163959719371944567955806206538532262757 : ℝ) / 703125000000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3 + (1427000853829075564755208785433903352593676059 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (955614732358603806875465935333660169296048489 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (361078171494504811853212220735593337030788271 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail2_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ hbSp2Tail2Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : hbSp2Tail2Low s =
      (361078171494504811853212220735593337030788271 : ℝ)
      / 70312500000000000000000000000000000000000
      + (68479748416036229913505963831314780069268991 : ℝ)
      / 7812500000000000000000000000000000000000 * (s - (4 : ℝ))
      + (1056712998849552161806644713987328277 : ℝ) / 187500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (987923544110003883758286932990865223 : ℝ)
      / 562500000000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (22216826349785441720644751 : ℝ)
      / 75000000000000000000000 * (s - (4 : ℝ)) ^ 4 + (65141319468984445426072891 : ℝ)
      / 2343750000000000000000000 * (s - (4 : ℝ)) ^ 5 + (21408014307002041 : ℝ) / 15625000000000000
      * (s - (4 : ℝ)) ^ 6 + (216866282614291 : ℝ) / 7812500000000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold hbSp2Tail2Low
    ring
  rw [key]
  positivity

private theorem hbSp2Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2Tail2Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact hbSp2Tail2_iv0 hs h0
  rcases le_or_gt s ((9 : ℝ) / 4) with h1 | h1
  · exact hbSp2Tail2_iv1 h0.le h1
  rcases le_or_gt s ((5 : ℝ) / 2) with h2 | h2
  · exact hbSp2Tail2_iv2 h1.le h2
  rcases le_or_gt s ((3 : ℝ)) with h3 | h3
  · exact hbSp2Tail2_iv3 h2.le h3
  rcases le_or_gt s ((4 : ℝ)) with h4 | h4
  · exact hbSp2Tail2_iv4 h3.le h4
  exact hbSp2Tail2_tail h4.le

private theorem hbSp2Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2TailB2 s := by
  rw [hbSp2Tail2_eq]
  exact le_trans (hbSp2Tail2_low_nonneg hs) (hbSp2Tail2_low_le hs)

private def hbSp2TailB3 (q : ℝ) : ℝ :=
  let p := (5 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB3 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp2Tail3Exact (s : ℝ) : ℝ :=
  ((-1298280584507972442929997888081393781 : ℝ) / 1171875000000000000000000000000000
    + (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * Real.sqrt 2) + (
    (-78203307802193471307178663103 : ℝ) / 56250000000000000000000000
    + (4924850319315945595715298203657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-28070541385941344686814891449 : ℝ) / 35156250000000000000000000
    + (598627948354416523639697 : ℝ) / 1125000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-6922940356922220613 : ℝ) / 28125000000000000 + (58053260054267420960933 : ℝ)
    / 351562500000000000000 * Real.sqrt 2) * s ^ 3 + ((-718494730465659641 : ℝ) / 17578125000000000
    + (17523246189919 : ℝ) / 562500000000 * Real.sqrt 2) * s ^ 4 + ((-534721471 : ℝ) / 156250000
    + (61841938363367 : ℝ) / 17578125000000 * Real.sqrt 2) * s ^ 5 + ((-98785903 : ℝ) / 878906250
    + (31181 : ℝ) / 140625 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (29648 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem hbSp2Tail3_eq (s : ℝ) : hbSp2TailB3 s = hbSp2Tail3Exact s := by
  simp only [hbSp2TailB3, hbSp2Tail3Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB3,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp2Tail3Low (s : ℝ) : ℝ :=
  (582403194072778027163363806340202945268991 : ℝ) / 4687500000000000000000000000000000000000
    + (1742866878955810044050152276979374832806973 : ℝ) / 70312500000000000000000000000000000000000
    * s - (5166956097357925875878931365059811 : ℝ) / 112500000000000000000000000000000 * s ^ 2
    - (443704675299020874470653347110879 : ℝ) / 35156250000000000000000000000000 * s ^ 3
    + (178978104363077005974803 : ℝ) / 56250000000000000000000 * s ^ 4
    + (910051415640773752589993 : ℝ) / 585937500000000000000000 * s ^ 5 + (2829084860825897 : ℝ)
    / 14062500000000000 * s ^ 6 + (12478751100341 : ℝ) / 1464843750000000 * s ^ 7

private theorem hbSp2Tail3_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp2Tail3Low s ≤ hbSp2Tail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp2Tail3Exact s - hbSp2Tail3Low s =
      (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * hbGapLo
      + (4924850319315945595715298203657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (598627948354416523639697 : ℝ) / 1125000000000000000000 * hbGapLo * s ^ 2
      + (58053260054267420960933 : ℝ) / 351562500000000000000 * hbGapLo * s ^ 3
      + (17523246189919 : ℝ) / 562500000000 * hbGapLo * s ^ 4 + (61841938363367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (31181 : ℝ) / 140625 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold hbSp2Tail3Exact hbSp2Tail3Low hbGapLo
    ring
  have hrem : 0 ≤
      (40839132686761915591594110888443 : ℝ) / 46875000000000000000000000000 * hbGapLo
      + (4924850319315945595715298203657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (598627948354416523639697 : ℝ) / 1125000000000000000000 * hbGapLo * s ^ 2
      + (58053260054267420960933 : ℝ) / 351562500000000000000 * hbGapLo * s ^ 3
      + (17523246189919 : ℝ) / 562500000000 * hbGapLo * s ^ 4 + (61841938363367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (31181 : ℝ) / 140625 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp2Tail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ hbSp2Tail3Low s := by
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (128 : ℝ) * hbSp2Tail3Low s =
      (582403194072778027163363806340202945268991 : ℝ) / 4687500000000000000000000000000000000000
      * ((2 : ℝ) - s) ^ 7 + (64638069135553312940253504219680058918858001 : ℝ)
      / 70312500000000000000000000000000000000000 * s * ((2 : ℝ) - s) ^ 6
      + (191454018436999984395364097908266898253415841 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((2 : ℝ) - s) ^ 5
      + (19090763815674957209483564734731072650028631 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 3 * ((2 : ℝ) - s) ^ 4
      + (44296982496123384655834610213238001715699839 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((2 : ℝ) - s) ^ 3
      + (15641348987358084120048382995481102748788271 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 5 * ((2 : ℝ) - s) ^ 2
      + (7715875778370053784525896951129913746927731 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((2 : ℝ) - s)
      + (261252746371035287764612802638202344648811 : ℝ) / 70312500000000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  have hprod : 0 ≤ (128 : ℝ) * hbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail3_iv1 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (9 : ℝ) / 4) :
    0 ≤ hbSp2Tail3Low s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (9 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 16384 * hbSp2Tail3Low s =
      (261252746371035287764612802638202344648811 : ℝ) / 70312500000000000000000000000000000000000
      * ((9 : ℝ) / 4 - s) ^ 7 + (4371523621502584672322354807538416982973681 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((9 : ℝ) / 4 - s) ^ 6
      + (3310636702560579397607808028249136239295981 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((9 : ℝ) / 4 - s) ^ 5
      + (920145879081721910698193729074915204837627 : ℝ) / 56250000000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 3 * ((9 : ℝ) / 4 - s) ^ 4 + (1027237490563300759676841845926446906491 : ℝ)
      / 93750000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((9 : ℝ) / 4 - s) ^ 3
      + (4227157660152999608749980173824783005104719 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((9 : ℝ) / 4 - s) ^ 2
      + (1709907647481394097525296858589660901629273 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((9 : ℝ) / 4 - s)
      + (322800542143053680970992215090656122550739 : ℝ) / 93750000000000000000000000000000000000000
      * (s - (2 : ℝ)) ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * hbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail3_iv2 {s : ℝ} (hl : (9 : ℝ) / 4 ≤ s) (hh : s ≤ (5 : ℝ) / 2) :
    0 ≤ hbSp2Tail3Low s := by
  have hy : 0 ≤ s - (9 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (5 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 16384 * hbSp2Tail3Low s =
      (322800542143053680970992215090656122550739 : ℝ) / 93750000000000000000000000000000000000000
      * ((5 : ℝ) / 2 - s) ^ 7 + (2534451868761366601432769829157058835968123 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (9 : ℝ) / 4) * ((5 : ℝ) / 2 - s) ^ 6
      + (8907022148129813774566578754103652849757679 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 2 * ((5 : ℝ) / 2 - s) ^ 5
      + (10515340183223789412106711384586032407868219 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 3 * ((5 : ℝ) / 2 - s) ^ 4
      + (28833559926858689698883579579948393567293411 : ℝ)
      / 56250000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 4 * ((5 : ℝ) / 2 - s) ^ 3
      + (1800075603567810414912090786168018079496893 : ℝ) / 4394531250000000000000000000000000000000
      * (s - (9 : ℝ) / 4) ^ 5 * ((5 : ℝ) / 2 - s) ^ 2
      + (49892388471493173679672654406496019226657357 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (9 : ℝ) / 4) ^ 6 * ((5 : ℝ) / 2 - s)
      + (906765268347698946578551299478650316920919 : ℝ) / 28125000000000000000000000000000000000000
      * (s - (9 : ℝ) / 4) ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 16384 * hbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail3_iv3 {s : ℝ} (hl : (5 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ)) :
    0 ≤ hbSp2Tail3Low s := by
  have hy : 0 ≤ s - (5 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 128 * hbSp2Tail3Low s =
      (906765268347698946578551299478650316920919 : ℝ) / 28125000000000000000000000000000000000000
      * ((3 : ℝ) - s) ^ 7 + (22658982352507607855537616019381132025019569 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (5 : ℝ) / 2) * ((3 : ℝ) - s) ^ 6
      + (189239863358378111391370819319902517586038333 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 2 * ((3 : ℝ) - s) ^ 5
      + (21423370480216063924069463150164349657038271 : ℝ)
      / 7031250000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 3 * ((3 : ℝ) - s) ^ 4
      + (113910337907062477150298991767370854448460057 : ℝ)
      / 28125000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 4 * ((3 : ℝ) - s) ^ 3
      + (44571512739421894046855882250119035626880109 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 5 * ((3 : ℝ) - s) ^ 2
      + (190617281257542999785194070656274103651574003 : ℝ)
      / 140625000000000000000000000000000000000000 * (s - (5 : ℝ) / 2) ^ 6 * ((3 : ℝ) - s)
      + (239181723253332515664439498383225913922997 : ℝ) / 976562500000000000000000000000000000000
      * (s - (5 : ℝ) / 2) ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) / 128 * hbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail3_iv4 {s : ℝ} (hl : (3 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ hbSp2Tail3Low s := by
  have hy : 0 ≤ s - (3 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp2Tail3Low s =
      (239181723253332515664439498383225913922997 : ℝ) / 976562500000000000000000000000000000000
      * ((4 : ℝ) - s) ^ 7 + (171025484301495763899438450899163478199997461 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) * ((4 : ℝ) - s) ^ 6
      + (357552041092006378982658533594192541736706651 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 5
      + (326767708814751613171609754217196157890611407 : ℝ)
      / 14062500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 4
      + (22064225814959982095405363856676125839920919 : ℝ) / 703125000000000000000000000000000000000
      * (s - (3 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 3 + (1764014833959509635451853759598789258843676059 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 2
      + (387113865050350692301230654403286757369516163 : ℝ)
      / 35156250000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 6 * ((4 : ℝ) - s)
      + (144097214500241644394813423962229921510262757 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (3 : ℝ)) ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp2Tail3_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ hbSp2Tail3Low s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : hbSp2Tail3Low s =
      (144097214500241644394813423962229921510262757 : ℝ)
      / 70312500000000000000000000000000000000000
      + (234452771400990126161232658929035935832806973 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (4 : ℝ))
      + (1157519662883006881025342479729412177 : ℝ) / 562500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 2 + (21819072149743376250141309452889121 : ℝ)
      / 35156250000000000000000000000000 * (s - (4 : ℝ)) ^ 3 + (142889263585828879673689739 : ℝ)
      / 1406250000000000000000000 * (s - (4 : ℝ)) ^ 4 + (5416280424352501152589993 : ℝ)
      / 585937500000000000000000 * (s - (4 : ℝ)) ^ 5 + (30916865782987789 : ℝ) / 70312500000000000
      * (s - (4 : ℝ)) ^ 6 + (12478751100341 : ℝ) / 1464843750000000 * (s - (4 : ℝ)) ^ 7 := by
    unfold hbSp2Tail3Low
    ring
  rw [key]
  positivity

private theorem hbSp2Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2Tail3Low s := by
  rcases le_or_gt s ((2 : ℝ)) with h0 | h0
  · exact hbSp2Tail3_iv0 hs h0
  rcases le_or_gt s ((9 : ℝ) / 4) with h1 | h1
  · exact hbSp2Tail3_iv1 h0.le h1
  rcases le_or_gt s ((5 : ℝ) / 2) with h2 | h2
  · exact hbSp2Tail3_iv2 h1.le h2
  rcases le_or_gt s ((3 : ℝ)) with h3 | h3
  · exact hbSp2Tail3_iv3 h2.le h3
  rcases le_or_gt s ((4 : ℝ)) with h4 | h4
  · exact hbSp2Tail3_iv4 h3.le h4
  exact hbSp2Tail3_tail h4.le

private theorem hbSp2Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp2TailB3 s := by
  rw [hbSp2Tail3_eq]
  exact le_trans (hbSp2Tail3_low_nonneg hs) (hbSp2Tail3_low_le hs)

private def hbSp4PairVal (s : ℝ) : ℝ :=
  let D := (5 : ℝ) + s
  let C2 := D * (D - 3) + (20 : ℝ)
  hbPair_c0 D 1 + hbPair_c1 D 1 * C2 + hbPair_c2 D 1 * C2 ^ 2 + hbPair_c3 D 1 * C2 ^ 3

private def hbSp4PairExact (s : ℝ) : ℝ :=
  ((-220734946942137891733761586564828604029 : ℝ) / 585937500000000000000000000000000
    + (26013896870260206545663213859850948781 : ℝ) / 97656250000000000000000000000000 * Real.sqrt 2)
    + ((-51332246897364751033888739496047821 : ℝ) / 153808593750000000000000000000
    + (193594469472666359778048353951876909 : ℝ) / 820312500000000000000000000000 * Real.sqrt 2) * s
    + ((-2246576089193696653516062998041 : ℝ) / 17578125000000000000000000
    + (44121014665740654650172638679 : ℝ) / 488281250000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-595441786032381062022337 : ℝ) / 21972656250000000000 + (1122706471429330625827799 : ℝ)
    / 58593750000000000000 * Real.sqrt 2) * s ^ 3 + ((-9902197982684033923 : ℝ) / 2929687500000000
    + (2629413343297544887 : ℝ) / 1098632812500000 * Real.sqrt 2) * s ^ 4 + (
    (-89507126760121 : ℝ) / 366210937500 + (169903143168367 : ℝ) / 976562500000 * Real.sqrt
    2) * s ^ 5 + ((-1372362709 : ℝ) / 146484375 + (2973929168 : ℝ) / 439453125 * Real.sqrt
    2) * s ^ 6 + ((-237184 : ℝ) / 1640625 + (59296 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem hbSp4Pair_eq (s : ℝ) : hbSp4PairVal s = hbSp4PairExact s := by
  simp only [hbSp4PairVal, hbSp4PairExact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, hbPhiA_c0,
    hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp4PairLow (s : ℝ) : ℝ :=
  (14382098049535650230395859460256390725691291 : ℝ) / 29296875000000000000000000000000000000000000
    + (3582262637310747030170356843039707390294299 : ℝ) / 246093750000000000000000000000000000000000
    * s - (7518636607920931280676817466703181693 : ℝ) / 439453125000000000000000000000000000 * s ^ 2
    - (29413289126962600927653810102911 : ℝ) / 17578125000000000000000000000000 * s ^ 3
    + (174258922050666546474970073 : ℝ) / 36621093750000000000000000 * s ^ 4
    + (478097399302127129664937 : ℝ) / 292968750000000000000000 * s ^ 5 + (184755908152771267 : ℝ)
    / 915527343750000000 * s ^ 6 + (44961319321483 : ℝ) / 5126953125000000 * s ^ 7

private theorem hbSp4Pair_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp4PairLow s ≤ hbSp4PairExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp4PairExact s - hbSp4PairLow s =
      (26013896870260206545663213859850948781 : ℝ) / 97656250000000000000000000000000 * hbGapLo
      + (193594469472666359778048353951876909 : ℝ) / 820312500000000000000000000000 * hbGapLo * s
      + (44121014665740654650172638679 : ℝ) / 488281250000000000000000 * hbGapLo * s ^ 2
      + (1122706471429330625827799 : ℝ) / 58593750000000000000 * hbGapLo * s ^ 3
      + (2629413343297544887 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (169903143168367 : ℝ)
      / 976562500000 * hbGapLo * s ^ 5 + (2973929168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold hbSp4PairExact hbSp4PairLow hbGapLo
    ring
  have hrem : 0 ≤
      (26013896870260206545663213859850948781 : ℝ) / 97656250000000000000000000000000 * hbGapLo
      + (193594469472666359778048353951876909 : ℝ) / 820312500000000000000000000000 * hbGapLo * s
      + (44121014665740654650172638679 : ℝ) / 488281250000000000000000 * hbGapLo * s ^ 2
      + (1122706471429330625827799 : ℝ) / 58593750000000000000 * hbGapLo * s ^ 3
      + (2629413343297544887 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (169903143168367 : ℝ)
      / 976562500000 * hbGapLo * s ^ 5 + (2973929168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp4Pair_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSp4PairLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp4PairLow s =
      (14382098049535650230395859460256390725691291 : ℝ)
      / 29296875000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (11069825006558608159294083448256957912412367277 : ℝ)
      / 615234375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (49550353548417123411212382214184224794244344331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (18249153918134301310704746539350663493683862277 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (16646550166745890069858263626684346599219609777 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (39026305121331112173345070359706241744066071831 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (10014605958422853120169515384123488440091104777 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (251890005623860944192663182239759044396466373 : ℝ)
      / 87890625000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSp4PairLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp4PairLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp4Pair_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSp4PairLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSp4PairLow s =
      (251890005623860944192663182239759044396466373 : ℝ)
      / 87890625000000000000000000000000000000000000
      + (931201726858533258108392218249881894134299 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (11404642998215394463321047031578493307 : ℝ) / 439453125000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (668363907840835572631250930057089 : ℝ)
      / 17578125000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (297581835668264756357777849 : ℝ)
      / 18310546875000000000000000 * (s - (1 : ℝ)) ^ 4 + (886782326141227562304937 : ℝ)
      / 292968750000000000000000 * (s - (1 : ℝ)) ^ 5 + (80319185768208339 : ℝ) / 305175781250000000
      * (s - (1 : ℝ)) ^ 6 + (44961319321483 : ℝ) / 5126953125000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSp4PairLow
    ring
  rw [key]
  positivity

private theorem hbSp4Pair_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4PairLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSp4Pair_iv0 hs h0
  exact hbSp4Pair_tail h0.le

private theorem hbSp4Pair_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4PairVal s := by
  rw [hbSp4Pair_eq]
  exact le_trans (hbSp4Pair_low_nonneg hs) (hbSp4Pair_low_le hs)

private def hbSp4TailB0 (q : ℝ) : ℝ :=
  let p := (7 : ℝ) + q
  let L := (30 : ℝ)
  bernB0 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L

private def hbSp4Tail0Exact (s : ℝ) : ℝ :=
  ((-12941461581289850605606911047281393781 : ℝ) / 1171875000000000000000000000000000
    + (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * Real.sqrt 2) + (
    (-1301905017372044052343585920739 : ℝ) / 140625000000000000000000000
    + (32448670350564588738985461578657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-914978053853863742037797988677 : ℝ) / 281250000000000000000000000
    + (13470055370359207355597183 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-172868735822142084529 : ℝ) / 281250000000000000 + (310631018799532882304747 : ℝ)
    / 625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-73786301847477440647 : ℝ)
    / 1125000000000000000 + (7211095510893113 : ℝ) / 112500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-11688278133 : ℝ) / 3125000000 + (2883620701556159 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-556584673 : ℝ) / 6250000000 + (441301 : ℝ) / 1875000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (63043 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbSp4Tail0_eq (s : ℝ) : hbSp4TailB0 s = hbSp4Tail0Exact s := by
  simp only [hbSp4TailB0, hbSp4Tail0Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB0,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp4Tail0Low (s : ℝ) : ℝ :=
  (17185218834227915570445078614122864882937 : ℝ) / 23437500000000000000000000000000000000000
    + (4609629751717170704415835613238691957806973 : ℝ) / 70312500000000000000000000000000000000000
    * s + (74997391355956950013263975562680371 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (49631268066914685480535171748413351 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (281939888630272041132895781 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (65805514697720474066804561 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (15237281912914779 : ℝ) / 62500000000000000 * s ^ 6 + (424553645773771 : ℝ)
    / 62500000000000000 * s ^ 7

private theorem hbSp4Tail0_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp4Tail0Low s ≤ hbSp4Tail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp4Tail0Exact s - hbSp4Tail0Low s =
      (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * hbGapLo
      + (32448670350564588738985461578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (13470055370359207355597183 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (310631018799532882304747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (7211095510893113 : ℝ) / 112500000000000 * hbGapLo * s ^ 4 + (2883620701556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (441301 : ℝ) / 1875000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbSp4Tail0Exact hbSp4Tail0Low hbGapLo
    ring
  have hrem : 0 ≤
      (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * hbGapLo
      + (32448670350564588738985461578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (13470055370359207355597183 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (310631018799532882304747 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (7211095510893113 : ℝ) / 112500000000000 * hbGapLo * s ^ 4 + (2883620701556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (441301 : ℝ) / 1875000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp4Tail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSp4Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp4Tail0Low s =
      (17185218834227915570445078614122864882937 : ℝ) / 23437500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (99410386944719138627903645282705442406973 : ℝ)
      / 1406250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (38115121216354001659091050577456938609466869 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (6201308617959446057224557432414509046490649 : ℝ) / 3515625000000000000000000000000000000000
      * s ^ 3 * ((1 : ℝ) - s) ^ 4 + (42864308108856015147428319895612775843769569 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (103365224449690086711574617706715298427364813 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (21100945590190956081029952206492127856876703 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (309253922015805354742127499971774663922997 : ℝ) / 976562500000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp4Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp4Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp4Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSp4Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSp4Tail0Low s =
      (309253922015805354742127499971774663922997 : ℝ) / 976562500000000000000000000000000000000
      + (50359248745011118384882498953313791332806973 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (41294011281549187362347449175990053 : ℝ) / 70312500000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (128637345345028634012155696248413351 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (65396472732084765491663683 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (95907310109341833566804561 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (2276144679166397 : ℝ) / 7812500000000000
      * (s - (1 : ℝ)) ^ 6 + (424553645773771 : ℝ) / 62500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSp4Tail0Low
    ring
  rw [key]
  positivity

private theorem hbSp4Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSp4Tail0_iv0 hs h0
  exact hbSp4Tail0_tail h0.le

private theorem hbSp4Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4TailB0 s := by
  rw [hbSp4Tail0_eq]
  exact le_trans (hbSp4Tail0_low_nonneg hs) (hbSp4Tail0_low_le hs)

private def hbSp4TailB1 (q : ℝ) : ℝ :=
  let p := (7 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB1 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp4Tail1Exact (s : ℝ) : ℝ :=
  ((-12941461581289850605606911047281393781 : ℝ) / 390625000000000000000000000000000
    + (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-2648494275082828282704437841613 : ℝ) / 93750000000000000000000000
    + (33009963419777774018520724703657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt 2) * s
    + ((-1437318612031256948081182554473 : ℝ) / 140625000000000000000000000
    + (42411889668637658091642419 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-374857512088929845717 : ℝ) / 187500000000000000 + (4566564297841272083430187 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-49743440943209074483 : ℝ)
    / 225000000000000000 + (24432382744061411 : ℝ) / 112500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-244385948569 : ℝ) / 18750000000 + (10111345713843847 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-2990301631 : ℝ) / 9375000000 + (532791 : ℝ) / 625000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (117437 : ℝ) / 6562500 * Real.sqrt 2) * s ^ 7

private theorem hbSp4Tail1_eq (s : ℝ) : hbSp4TailB1 s = hbSp4Tail1Exact s := by
  simp only [hbSp4TailB1, hbSp4Tail1Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB1,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp4Tail1Low (s : ℝ) : ℝ :=
  (17185218834227915570445078614122864882937 : ℝ) / 7812500000000000000000000000000000000000
    + (4778402109111693730762317322939386332806973 : ℝ) / 23437500000000000000000000000000000000000
    * s + (248672509387718339126837911927417303 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (9280383134531282312947073405169591 : ℝ) / 31250000000000000000000000000000 * s ^ 3
    + (968088656606186677085870407 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (77422486502885972130835971 : ℝ) / 6250000000000000000000000 * s ^ 5
    + (166238044812602401 : ℝ) / 187500000000000000 * s ^ 6 + (790861895828789 : ℝ)
    / 31250000000000000 * s ^ 7

private theorem hbSp4Tail1_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp4Tail1Low s ≤ hbSp4Tail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp4Tail1Exact s - hbSp4Tail1Low s =
      (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (33009963419777774018520724703657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (42411889668637658091642419 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (4566564297841272083430187 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (24432382744061411 : ℝ) / 112500000000000 * hbGapLo * s ^ 4 + (10111345713843847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (532791 : ℝ) / 625000 * hbGapLo * s ^ 6 + (117437 : ℝ)
      / 6562500 * hbGapLo * s ^ 7 := by
    unfold hbSp4Tail1Exact hbSp4Tail1Low hbGapLo
    ring
  have hrem : 0 ≤
      (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (33009963419777774018520724703657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (42411889668637658091642419 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (4566564297841272083430187 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (24432382744061411 : ℝ) / 112500000000000 * hbGapLo * s ^ 4 + (10111345713843847 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (532791 : ℝ) / 625000 * hbGapLo * s ^ 6 + (117437 : ℝ)
      / 6562500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp4Tail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSp4Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp4Tail1Low s =
      (17185218834227915570445078614122864882937 : ℝ) / 7812500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (102785834092609599154833279476719329906973 : ℝ)
      / 468750000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (120343307997144355587390570661905338328400607 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (19837130963141367922369954470599424076971947 : ℝ)
      / 3515625000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (15389602433971145526828599549763551781256523 : ℝ)
      / 1562500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (336712287802519498221141627537201356844594439 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (69198736170631601814827197369102165570630109 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1020006594528052564184586202033388991768991 : ℝ) / 976562500000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp4Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp4Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp4Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSp4Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSp4Tail1Low s =
      (1020006594528052564184586202033388991768991 : ℝ) / 976562500000000000000000000000000000000
      + (168089642788980483274895458979317223998420919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1117699691300051352356493371806575217 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (220408695639263036548986888296526319 : ℝ)
      / 281250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (912235067675472664281697073 : ℝ)
      / 5625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (113991715427887366130835971 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (199454244437411539 : ℝ)
      / 187500000000000000 * (s - (1 : ℝ)) ^ 6 + (790861895828789 : ℝ) / 31250000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSp4Tail1Low
    ring
  rw [key]
  positivity

private theorem hbSp4Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSp4Tail1_iv0 hs h0
  exact hbSp4Tail1_tail h0.le

private theorem hbSp4Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4TailB1 s := by
  rw [hbSp4Tail1_eq]
  exact le_trans (hbSp4Tail1_low_nonneg hs) (hbSp4Tail1_low_le hs)

private def hbSp4TailB2 (q : ℝ) : ℝ :=
  let p := (7 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB2 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp4Tail2Exact (s : ℝ) : ℝ :=
  ((-12941461581289850605606911047281393781 : ℝ) / 390625000000000000000000000000000
    + (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-224431542951797371726808653479 : ℝ) / 7812500000000000000000000
    + (33571256488990959298055987828657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt 2) * s
    + ((-2985097216667005208523086251861 : ℝ) / 281250000000000000000000000
    + (44150556294151711566493289 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-1190752668972408648449 : ℝ) / 562500000000000000 + (9719157288615136561492579 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-3711533221923196511 : ℝ)
    / 15625000000000000 + (13218065663203793 : ℝ) / 56250000000000 * Real.sqrt 2) * s ^ 4 + (
    (-66131794561 : ℝ) / 4687500000 + (460855451663143 : ℝ) / 23437500000000 * Real.sqrt 2) * s ^ 5
    + ((-269045733 : ℝ) / 781250000 + (146489 : ℝ) / 156250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (32203 : ℝ) / 1640625 * Real.sqrt 2) * s ^ 7

private theorem hbSp4Tail2_eq (s : ℝ) : hbSp4TailB2 s = hbSp4Tail2Exact s := by
  simp only [hbSp4TailB2, hbSp4Tail2Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB2,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp4Tail2Low (s : ℝ) : ℝ :=
  (17185218834227915570445078614122864882937 : ℝ) / 7812500000000000000000000000000000000000
    + (1649058155502072252369599677546693569268991 : ℝ) / 7812500000000000000000000000000000000000
    * s + (273637116402941344122148232816793493 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (183743736264267603604245271190865223 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (177721604342550176207535647 : ℝ) / 1875000000000000000000000 * s ^ 4
    + (32108905722916880326072891 : ℝ) / 2343750000000000000000000 * s ^ 5 + (15335758393801893 : ℝ)
    / 15625000000000000 * s ^ 6 + (216866282614291 : ℝ) / 7812500000000000 * s ^ 7

private theorem hbSp4Tail2_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp4Tail2Low s ≤ hbSp4Tail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp4Tail2Exact s - hbSp4Tail2Low s =
      (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (33571256488990959298055987828657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (44150556294151711566493289 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (9719157288615136561492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (13218065663203793 : ℝ) / 56250000000000 * hbGapLo * s ^ 4 + (460855451663143 : ℝ)
      / 23437500000000 * hbGapLo * s ^ 5 + (146489 : ℝ) / 156250 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    unfold hbSp4Tail2Exact hbSp4Tail2Low hbGapLo
    ring
  have hrem : 0 ≤
      (1830320566370791026765654776219101 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (33571256488990959298055987828657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (44150556294151711566493289 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (9719157288615136561492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (13218065663203793 : ℝ) / 56250000000000 * hbGapLo * s ^ 4 + (460855451663143 : ℝ)
      / 23437500000000 * hbGapLo * s ^ 5 + (146489 : ℝ) / 156250 * hbGapLo * s ^ 6 + (32203 : ℝ)
      / 1640625 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp4Tail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSp4Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp4Tail2Low s =
      (17185218834227915570445078614122864882937 : ℝ) / 7812500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (35387093746833353227254304556911072468991 : ℝ)
      / 156250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (126501786307148645686041031547689860828400607 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (2344596442835740766674774781342257890496883 : ℝ) / 390625000000000000000000000000000000000
      * s ^ 3 * ((1 : ℝ) - s) ^ 4 + (148565327144362182478761731020155604531308707 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (363341001357275307100854633879256818407094439 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (25001073387488294556584922492909315856876703 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (9983448374534574391540545537363085925920919 : ℝ) / 8789062500000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp4Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp4Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp4Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSp4Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSp4Tail2Low s =
      (9983448374534574391540545537363085925920919 : ℝ) / 8789062500000000000000000000000000000000
      + (184057008161611747577496712698693073998420919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (615218899049650407551511574694694581 : ℝ) / 281250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (485659284286053704115862985990865223 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (111861089705673716437275737 : ℝ)
      / 625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (47277345857808617326072891 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (18371886350401967 : ℝ) / 15625000000000000
      * (s - (1 : ℝ)) ^ 6 + (216866282614291 : ℝ) / 7812500000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSp4Tail2Low
    ring
  rw [key]
  positivity

private theorem hbSp4Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSp4Tail2_iv0 hs h0
  exact hbSp4Tail2_tail h0.le

private theorem hbSp4Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4TailB2 s := by
  rw [hbSp4Tail2_eq]
  exact le_trans (hbSp4Tail2_low_nonneg hs) (hbSp4Tail2_low_le hs)

private def hbSp4TailB3 (q : ℝ) : ℝ :=
  let p := (7 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB3 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSp4Tail3Exact (s : ℝ) : ℝ :=
  ((-12941461581289850605606911047281393781 : ℝ) / 1171875000000000000000000000000000
    + (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * Real.sqrt 2) + (
    (-2737862755760308638738969841883 : ℝ) / 281250000000000000000000000
    + (34132549558204144577591250953657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt 2) * s
    + ((-128179755807294381799814891449 : ℝ) / 35156250000000000000000000
    + (15208721995873260830448053 : ℝ) / 5625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-102879547566313320089 : ℝ) / 140625000000000000 + (70307937023508090320311 : ℝ)
    / 117187500000000000000 * Real.sqrt 2) * s ^ 3 + ((-1436830221565659641 : ℝ) / 17578125000000000
    + (126884440183879 : ℝ) / 1562500000000 * Real.sqrt 2) * s ^ 4 + (
    (-11181970961 : ℝ) / 2343750000 + (117124588363367 : ℝ) / 17578125000000 * Real.sqrt 2) * s ^ 5
    + ((-98785903 : ℝ) / 878906250 + (215201 : ℝ) / 703125 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (29648 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem hbSp4Tail3_eq (s : ℝ) : hbSp4TailB3 s = hbSp4Tail3Exact s := by
  simp only [hbSp4TailB3, hbSp4Tail3Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB3,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSp4Tail3Low (s : ℝ) : ℝ :=
  (17185218834227915570445078614122864882937 : ℝ) / 23437500000000000000000000000000000000000
    + (5115946823900739783455280742340775082806973 : ℝ) / 70312500000000000000000000000000000000000
    * s + (99961998371179955008574296452056561 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (4109244532691967231670820102889121 : ℝ) / 35156250000000000000000000000000 * s ^ 3
    + (46551108820337257311529907 : ℝ) / 1406250000000000000000000 * s ^ 4
    + (908604434921967700863331 : ℝ) / 195312500000000000000000 * s ^ 5 + (22531145043558637 : ℝ)
    / 70312500000000000 * s ^ 6 + (12478751100341 : ℝ) / 1464843750000000 * s ^ 7

private theorem hbSp4Tail3_low_le {s : ℝ} (hs : 0 ≤ s) : hbSp4Tail3Low s ≤ hbSp4Tail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSp4Tail3Exact s - hbSp4Tail3Low s =
      (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * hbGapLo
      + (34132549558204144577591250953657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (15208721995873260830448053 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (70307937023508090320311 : ℝ) / 117187500000000000000 * hbGapLo * s ^ 3
      + (126884440183879 : ℝ) / 1562500000000 * hbGapLo * s ^ 4 + (117124588363367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (215201 : ℝ) / 703125 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold hbSp4Tail3Exact hbSp4Tail3Low hbGapLo
    ring
  have hrem : 0 ≤
      (1830320566370791026765654776219101 : ℝ) / 234375000000000000000000000000 * hbGapLo
      + (34132549558204144577591250953657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (15208721995873260830448053 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 2
      + (70307937023508090320311 : ℝ) / 117187500000000000000 * hbGapLo * s ^ 3
      + (126884440183879 : ℝ) / 1562500000000 * hbGapLo * s ^ 4 + (117124588363367 : ℝ)
      / 17578125000000 * hbGapLo * s ^ 5 + (215201 : ℝ) / 703125 * hbGapLo * s ^ 6 + (29648 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSp4Tail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSp4Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSp4Tail3Low s =
      (17185218834227915570445078614122864882937 : ℝ) / 23437500000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (109536728388390520208692547864747104906973 : ℝ)
      / 1406250000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (44273599526358291757741511463241461109466869 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (7461919419173821711521325993895405983990649 : ℝ) / 3515625000000000000000000000000000000000
      * s ^ 3 * ((1 : ℝ) - s) ^ 4 + (17618492941475751418910884989298804781256523 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (129697533710484251471287624048770759989864813 : ℝ)
      / 35156250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (26813233688736879727957522316117909856876703 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (1189959354369583275519472406269518991768991 : ℝ) / 2929687500000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSp4Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSp4Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSp4Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSp4Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSp4Tail3Low s =
      (1189959354369583275519472406269518991768991 : ℝ) / 2929687500000000000000000000000000000000
      + (65847003090405591647483752672689641332806973 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (437900570889056655725309370990734369 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (10635636998945107634377806602889121 : ℝ)
      / 35156250000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (86439498027567143242609823 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (3957192066186699352589993 : ℝ)
      / 585937500000000000000000 * (s - (1 : ℝ)) ^ 5 + (26724005413273213 : ℝ) / 70312500000000000
      * (s - (1 : ℝ)) ^ 6 + (12478751100341 : ℝ) / 1464843750000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSp4Tail3Low
    ring
  rw [key]
  positivity

private theorem hbSp4Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSp4Tail3_iv0 hs h0
  exact hbSp4Tail3_tail h0.le

private theorem hbSp4Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSp4TailB3 s := by
  rw [hbSp4Tail3_eq]
  exact le_trans (hbSp4Tail3_low_nonneg hs) (hbSp4Tail3_low_le hs)

private def hbSpRPairB0 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  bernB0 (hbPair_c0 D 1) (hbPair_c1 D 1) (hbPair_c2 D 1) (hbPair_c3 D 1) L

private def hbSpRPair0Exact (s : ℝ) : ℝ :=
  ((-3383551496145518848577970902535175292087 : ℝ) / 1757812500000000000000000000000000
    + (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * Real.sqrt
    2) + ((-206401526609581655832846118364982821 : ℝ) / 153808593750000000000000000000
    + (2335439848044905823881370669874270727 : ℝ) / 2460937500000000000000000000000 * Real.sqrt
    2) * s + ((-7016300613562915118992780598041 : ℝ) / 17578125000000000000000000
    + (1241025725070877854039813298111 : ℝ) / 4394531250000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-1442850338556455622402337 : ℝ) / 21972656250000000000 + (8178127019014856982843397 : ℝ)
    / 175781250000000000000 * Real.sqrt 2) * s ^ 3 + ((-18782713136668713923 : ℝ) / 2929687500000000
    + (5007475972860423637 : ℝ) / 1098632812500000 * Real.sqrt 2) * s ^ 4 + (
    (-134824083030121 : ℝ) / 366210937500 + (772500212945101 : ℝ) / 2929687500000 * Real.sqrt
    2) * s ^ 5 + ((-556280903 : ℝ) / 48828125 + (3641009168 : ℝ) / 439453125 * Real.sqrt 2) * s ^ 6
    + ((-237184 : ℝ) / 1640625 + (59296 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem hbSpRPair0_eq (s : ℝ) : hbSpRPairB0 s = hbSpRPair0Exact s := by
  simp only [hbSpRPairB0, hbSpRPair0Exact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, bernB0,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRPair0Low (s : ℝ) : ℝ :=
  (574271618667727432512908557948625194790858873 : ℝ) / 87890625000000000000000000000000000000000000
    + (38628145113125159689514148160050883647974299 : ℝ)
    / 246093750000000000000000000000000000000000 * s + (100025825456961095659011062100610168307 : ℝ)
    / 439453125000000000000000000000000000 * s ^ 2 + (2281543662370464244433444320217089 : ℝ)
    / 17578125000000000000000000000000 * s ^ 3 + (423588975670593659379130441 : ℝ)
    / 12207031250000000000000000 * s ^ 4 + (1388761383970687444944937 : ℝ)
    / 292968750000000000000000 * s ^ 5 + (297159206456478767 : ℝ) / 915527343750000000 * s ^ 6
    + (44961319321483 : ℝ) / 5126953125000000 * s ^ 7

private theorem hbSpRPair0_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRPair0Low s ≤ hbSpRPair0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRPair0Exact s - hbSpRPair0Low s =
      (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * hbGapLo
      + (2335439848044905823881370669874270727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (1241025725070877854039813298111 : ℝ) / 4394531250000000000000000 * hbGapLo * s ^ 2
      + (8178127019014856982843397 : ℝ) / 175781250000000000000 * hbGapLo * s ^ 3
      + (5007475972860423637 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (772500212945101 : ℝ)
      / 2929687500000 * hbGapLo * s ^ 5 + (3641009168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold hbSpRPair0Exact hbSpRPair0Low hbGapLo
    ring
  have hrem : 0 ≤
      (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * hbGapLo
      + (2335439848044905823881370669874270727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (1241025725070877854039813298111 : ℝ) / 4394531250000000000000000 * hbGapLo * s ^ 2
      + (8178127019014856982843397 : ℝ) / 175781250000000000000 * hbGapLo * s ^ 3
      + (5007475972860423637 : ℝ) / 1098632812500000 * hbGapLo * s ^ 4 + (772500212945101 : ℝ)
      / 2929687500000 * hbGapLo * s ^ 5 + (3641009168 : ℝ) / 439453125 * hbGapLo * s ^ 6
      + (59296 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRPair0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRPair0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRPair0Low s =
      (574271618667727432512908557948625194790858873 : ℝ)
      / 87890625000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (13856630233059060379657543304401093740520870253 : ℝ)
      / 68359375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (803876260280778861844725267360065393983670739331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (473857358939496125498138227722238120534359327277 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (84738452349621543540464783403673159364899452753 : ℝ)
      / 13671875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (3479422147209334456425865181053687086731292466831 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (565745839620999368555973879784703175804455523259 : ℝ)
      / 205078125000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (16426229407685355689889443351458092195870083791 : ℝ)
      / 29296875000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRPair0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRPair0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRPair0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRPair0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRPair0Low s =
      (16426229407685355689889443351458092195870083791 : ℝ)
      / 29296875000000000000000000000000000000000000
      + (31885253514077741366481179258232445572423811 : ℝ)
      / 27343750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (385688716300419772613985616372891843307 : ℝ) / 439453125000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (5674177486213361995952197860377089 : ℝ)
      / 17578125000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (582069661424429660356994237 : ℝ)
      / 9155273437500000000000000 * (s - (1 : ℝ)) ^ 4 + (2013260643552906277584937 : ℝ)
      / 292968750000000000000000 * (s - (1 : ℝ)) ^ 5 + (353360855608332517 : ℝ) / 915527343750000000
      * (s - (1 : ℝ)) ^ 6 + (44961319321483 : ℝ) / 5126953125000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRPair0Low
    ring
  rw [key]
  positivity

private theorem hbSpRPair0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPair0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRPair0_iv0 hs h0
  exact hbSpRPair0_tail h0.le

private theorem hbSpRPair0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPairB0 s := by
  rw [hbSpRPair0_eq]
  exact le_trans (hbSpRPair0_low_nonneg hs) (hbSpRPair0_low_le hs)

private def hbSpRPairB1 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB1 (hbPair_c0 D 1) (hbPair_c1 D 1) (hbPair_c2 D 1) (hbPair_c3 D 1) L U

private def hbSpRPair1Exact (s : ℝ) : ℝ :=
  ((-3383551496145518848577970902535175292087 : ℝ) / 585937500000000000000000000000000
    + (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * Real.sqrt
    2) + ((-2492769965450269042069514609784409477 : ℝ) / 615234375000000000000000000000
    + (7051218679981508012927499169701787181 : ℝ) / 2460937500000000000000000000000 * Real.sqrt
    2) * s + ((-19014981021786308913969786737691 : ℝ) / 15625000000000000000000000
    + (20177484181879332514656353787691 : ℝ) / 23437500000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-141347488829991651598763467 : ℝ) / 703125000000000000000 + (133486436402965320239770967 : ℝ)
    / 937500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-457452734187865312507 : ℝ)
    / 23437500000000000 + (487539021375872653757 : ℝ) / 35156250000000000 * Real.sqrt 2) * s ^ 4 + (
    (-3226502689112629 : ℝ) / 2929687500000 + (9234870128604137 : ℝ) / 11718750000000 * Real.sqrt
    2) * s ^ 5 + ((-12885291747 : ℝ) / 390625000 + (14040424247 : ℝ) / 585937500 * Real.sqrt
    2) * s ^ 6 + ((-216744 : ℝ) / 546875 + (162558 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem hbSpRPair1_eq (s : ℝ) : hbSpRPairB1 s = hbSpRPair1Exact s := by
  simp only [hbSpRPairB1, hbSpRPair1Exact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, bernB1,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRPair1Low (s : ℝ) : ℝ :=
  (574271618667727432512908557948625194790858873 : ℝ) / 29296875000000000000000000000000000000000000
    + (84922666546128440884017418154371179760997897 : ℝ)
    / 246093750000000000000000000000000000000000 * s + (426675061347748869175073996967725559589 : ℝ)
    / 781250000000000000000000000000000000 * s ^ 2 + (94503094057549670850921738190913537 : ℝ)
    / 281250000000000000000000000000000 * s ^ 3 + (36724388139538618629472603601 : ℝ)
    / 390625000000000000000000000 * s ^ 4 + (15406782614704062228952469 : ℝ)
    / 1171875000000000000000000 * s ^ 5 + (17607359034533159513 : ℝ) / 19531250000000000000 * s ^ 6
    + (657386413587123 : ℝ) / 27343750000000000 * s ^ 7

private theorem hbSpRPair1_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRPair1Low s ≤ hbSpRPair1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRPair1Exact s - hbSpRPair1Low s =
      (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (7051218679981508012927499169701787181 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (20177484181879332514656353787691 : ℝ) / 23437500000000000000000000 * hbGapLo * s ^ 2
      + (133486436402965320239770967 : ℝ) / 937500000000000000000 * hbGapLo * s ^ 3
      + (487539021375872653757 : ℝ) / 35156250000000000 * hbGapLo * s ^ 4 + (9234870128604137 : ℝ)
      / 11718750000000 * hbGapLo * s ^ 5 + (14040424247 : ℝ) / 585937500 * hbGapLo * s ^ 6
      + (162558 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold hbSpRPair1Exact hbSpRPair1Low hbGapLo
    ring
  have hrem : 0 ≤
      (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (7051218679981508012927499169701787181 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (20177484181879332514656353787691 : ℝ) / 23437500000000000000000000 * hbGapLo * s ^ 2
      + (133486436402965320239770967 : ℝ) / 937500000000000000000 * hbGapLo * s ^ 3
      + (487539021375872653757 : ℝ) / 35156250000000000 * hbGapLo * s ^ 4 + (9234870128604137 : ℝ)
      / 11718750000000 * hbGapLo * s ^ 5 + (14040424247 : ℝ) / 585937500 * hbGapLo * s ^ 6
      + (162558 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRPair1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRPair1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRPair1Low s =
      (574271618667727432512908557948625194790858873 : ℝ)
      / 29296875000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (296724594309477034789441103404375853036750996831 : ℝ)
      / 615234375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (621033464278582215157941572994331761831358239331 : ℝ)
      / 205078125000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (1098689641501649454682177227246840302455577981831 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1782606411892811399227710196754741147346910224331 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (2739961430587728570418453164320188968942854966831 : ℝ)
      / 205078125000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (4055447540710750371051395547029653439680912209331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (39695114029331999026588361757339586612235251373 : ℝ)
      / 29296875000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRPair1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRPair1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRPair1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRPair1Low s =
      (39695114029331999026588361757339586612235251373 : ℝ)
      / 29296875000000000000000000000000000000000000
      + (711893688640421394342837452519706316927067897 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1768564234202025467520576185104005034589 : ℝ) / 781250000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (242553188685547556073032762161793537 : ℝ)
      / 281250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (204039780243596695094880155803 : ℝ)
      / 1171875000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (22337079639364410353632469 : ℝ)
      / 1171875000000000000000000 * (s - (1 : ℝ)) ^ 5 + (20894291102468774513 : ℝ)
      / 19531250000000000000 * (s - (1 : ℝ)) ^ 6 + (657386413587123 : ℝ) / 27343750000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRPair1Low
    ring
  rw [key]
  positivity

private theorem hbSpRPair1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPair1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRPair1_iv0 hs h0
  exact hbSpRPair1_tail h0.le

private theorem hbSpRPair1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPairB1 s := by
  rw [hbSpRPair1_eq]
  exact le_trans (hbSpRPair1_low_nonneg hs) (hbSpRPair1_low_le hs)

private def hbSpRPairB2 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB2 (hbPair_c0 D 1) (hbPair_c1 D 1) (hbPair_c2 D 1) (hbPair_c3 D 1) L U

private def hbSpRPair2Exact (s : ℝ) : ℝ :=
  ((-3383551496145518848577970902535175292087 : ℝ) / 585937500000000000000000000000000
    + (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * Real.sqrt
    2) + ((-1254360805792779107072437899594512551 : ℝ) / 307617187500000000000000000000
    + (7096117815828298554210886329780762181 : ℝ) / 2460937500000000000000000000000 * Real.sqrt
    2) * s + ((-9529444814803429970013620940303 : ℝ) / 7812500000000000000000000
    + (30331274027220413026116167208409 : ℝ) / 35156250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-69628544719916053811765041 : ℝ) / 351562500000000000000 + (197167061758371817308241373 : ℝ)
    / 1406250000000000000000 * Real.sqrt 2) * s ^ 3 + ((-232570200372821820307 : ℝ)
    / 12500000000000000 + (742675180001700758921 : ℝ) / 56250000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-23310568089252547 : ℝ) / 23437500000000 + (66556405009525141 : ℝ) / 93750000000000 * Real.sqrt
    2) * s ^ 5 + ((-42626126093 : ℝ) / 1562500000 + (46278818593 : ℝ) / 2343750000 * Real.sqrt
    2) * s ^ 6 + ((-153114 : ℝ) / 546875 + (229671 : ℝ) / 1093750 * Real.sqrt 2) * s ^ 7

private theorem hbSpRPair2_eq (s : ℝ) : hbSpRPairB2 s = hbSpRPair2Exact s := by
  simp only [hbSpRPairB2, hbSpRPair2Exact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, bernB2,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRPair2Low (s : ℝ) : ℝ :=
  (574271618667727432512908557948625194790858873 : ℝ) / 29296875000000000000000000000000000000000000
    + (53960897752881402699492391828589708578072897 : ℝ)
    / 246093750000000000000000000000000000000000 * s + (413247554686726326173414729705670332311 : ℝ)
    / 1171875000000000000000000000000000000 * s ^ 2 + (32215391166858867943869247014993401 : ℝ)
    / 140625000000000000000000000000000 * s ^ 3 + (124513677209600718363332246759 : ℝ)
    / 1875000000000000000000000000 * s ^ 4 + (88269827005087543568654417 : ℝ)
    / 9375000000000000000000000 * s ^ 5 + (50298125506050704847 : ℝ) / 78125000000000000000 * s ^ 6
    + (1857584308308027 : ℝ) / 109375000000000000 * s ^ 7

private theorem hbSpRPair2_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRPair2Low s ≤ hbSpRPair2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRPair2Exact s - hbSpRPair2Low s =
      (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (7096117815828298554210886329780762181 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (30331274027220413026116167208409 : ℝ) / 35156250000000000000000000 * hbGapLo * s ^ 2
      + (197167061758371817308241373 : ℝ) / 1406250000000000000000 * hbGapLo * s ^ 3
      + (742675180001700758921 : ℝ) / 56250000000000000 * hbGapLo * s ^ 4 + (66556405009525141 : ℝ)
      / 93750000000000 * hbGapLo * s ^ 5 + (46278818593 : ℝ) / 2343750000 * hbGapLo * s ^ 6
      + (229671 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    unfold hbSpRPair2Exact hbSpRPair2Low hbGapLo
    ring
  have hrem : 0 ≤
      (1196270164425368550330677861743498344029 : ℝ) / 292968750000000000000000000000000 * hbGapLo
      + (7096117815828298554210886329780762181 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (30331274027220413026116167208409 : ℝ) / 35156250000000000000000000 * hbGapLo * s ^ 2
      + (197167061758371817308241373 : ℝ) / 1406250000000000000000 * hbGapLo * s ^ 3
      + (742675180001700758921 : ℝ) / 56250000000000000 * hbGapLo * s ^ 4 + (66556405009525141 : ℝ)
      / 93750000000000 * hbGapLo * s ^ 5 + (46278818593 : ℝ) / 2343750000 * hbGapLo * s ^ 6
      + (229671 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRPair2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRPair2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRPair2Low s =
      (574271618667727432512908557948625194790858873 : ℝ)
      / 29296875000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (219320172326359439328128537589922175079438496831 : ℝ)
      / 615234375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (142180246259580017719069031619962918226348579777 : ℝ)
      / 68359375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (734268094572299283517518820966466868308077981831 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (1178861917044918687002542985741335116841535224331 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (1806783996067096157363916853081606476154417466831 : ℝ)
      / 205078125000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2676925234246042364827670121321703297121724709331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (8760548497166160937129828772347465545620083791 : ℝ)
      / 9765625000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRPair2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRPair2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRPair2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRPair2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRPair2Low s =
      (8760548497166160937129828772347465545620083791 : ℝ)
      / 9765625000000000000000000000000000000000000
      + (474590661201693843378633746913411603398692897 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1807630941858790862759034851676755357311 : ℝ) / 1171875000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (84704292192593901577659083592693401 : ℝ)
      / 140625000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (232005379981851331876906663759 : ℝ)
      / 1875000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (127828129124398499658494417 : ℝ)
      / 9375000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (59586047047590839847 : ℝ)
      / 78125000000000000000 * (s - (1 : ℝ)) ^ 6 + (1857584308308027 : ℝ) / 109375000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRPair2Low
    ring
  rw [key]
  positivity

private theorem hbSpRPair2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPair2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRPair2_iv0 hs h0
  exact hbSpRPair2_tail h0.le

private theorem hbSpRPair2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPairB2 s := by
  rw [hbSpRPair2_eq]
  exact le_trans (hbSpRPair2_low_nonneg hs) (hbSpRPair2_low_le hs)

private def hbSpRPairB3 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB3 (hbPair_c0 D 1) (hbPair_c1 D 1) (hbPair_c2 D 1) (hbPair_c3 D 1) L U

private def hbSpRPair3Exact (s : ℝ) : ℝ :=
  ((-3383551496145518848577970902535175292087 : ℝ) / 1757812500000000000000000000000000
    + (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * Real.sqrt
    2) + ((-280519250857871931802248554288182303 : ℝ) / 205078125000000000000000000000
    + (2380338983891696365164757829953245727 : ℝ) / 2460937500000000000000000000000 * Real.sqrt
    2) * s + ((-56525582378888280186459341070563 : ℝ) / 140625000000000000000000000
    + (6662169036645624724300095274507 : ℝ) / 23437500000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-4872457037702128993515711 : ℝ) / 78125000000000000000 + (124064278240544385622664197 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1011880367339102495621 : ℝ)
    / 187500000000000000 + (1074029182056691015621 : ℝ) / 281250000000000000 * Real.sqrt 2) * s ^ 4
    + ((-1948564689397253 : ℝ) / 7812500000000 + (16567773436035277 : ℝ) / 93750000000000
    * Real.sqrt 2) * s ^ 5 + ((-15809048747 : ℝ) / 3125000000 + (50648506241 : ℝ) / 14062500000
    * Real.sqrt 2) * s ^ 6 + ((-26099 : ℝ) / 1640625 + (26099 : ℝ) / 2187500 * Real.sqrt 2) * s ^ 7

private theorem hbSpRPair3_eq (s : ℝ) : hbSpRPairB3 s = hbSpRPair3Exact s := by
  simp only [hbSpRPairB3, hbSpRPair3Exact, hbPair_c0, hbPair_c1, hbPair_c2, hbPair_c3, bernB3,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRPair3Low (s : ℝ) : ℝ :=
  (574271618667727432512908557948625194790858873 : ℝ) / 87890625000000000000000000000000000000000000
    + (851819591097569056109902426029934718338811 : ℝ) / 27343750000000000000000000000000000000000
    * s + (239822983301995665008999399134254650477 : ℝ) / 7031250000000000000000000000000000000
    * s ^ 2 + (1497717871550253098844954987515563 : ℝ) / 93750000000000000000000000000000 * s ^ 3
    + (12067607078628234047196975353 : ℝ) / 3125000000000000000000000000 * s ^ 4
    + (1586453958248947171990883 : ℝ) / 3125000000000000000000000 * s ^ 5
    + (16236169276792925039 : ℝ) / 468750000000000000000 * s ^ 6 + (633267929288389 : ℝ)
    / 656250000000000000 * s ^ 7

private theorem hbSpRPair3_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRPair3Low s ≤ hbSpRPair3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRPair3Exact s - hbSpRPair3Low s =
      (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * hbGapLo
      + (2380338983891696365164757829953245727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (6662169036645624724300095274507 : ℝ) / 23437500000000000000000000 * hbGapLo * s ^ 2
      + (124064278240544385622664197 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (1074029182056691015621 : ℝ) / 281250000000000000 * hbGapLo * s ^ 4
      + (16567773436035277 : ℝ) / 93750000000000 * hbGapLo * s ^ 5 + (50648506241 : ℝ) / 14062500000
      * hbGapLo * s ^ 6 + (26099 : ℝ) / 2187500 * hbGapLo * s ^ 7 := by
    unfold hbSpRPair3Exact hbSpRPair3Low hbGapLo
    ring
  have hrem : 0 ≤
      (1196270164425368550330677861743498344029 : ℝ) / 878906250000000000000000000000000 * hbGapLo
      + (2380338983891696365164757829953245727 : ℝ) / 2460937500000000000000000000000 * hbGapLo * s
      + (6662169036645624724300095274507 : ℝ) / 23437500000000000000000000 * hbGapLo * s ^ 2
      + (124064278240544385622664197 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (1074029182056691015621 : ℝ) / 281250000000000000 * hbGapLo * s ^ 4
      + (16567773436035277 : ℝ) / 93750000000000 * hbGapLo * s ^ 5 + (50648506241 : ℝ) / 14062500000
      * hbGapLo * s ^ 6 + (26099 : ℝ) / 2187500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRPair3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRPair3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRPair3Low s =
      (574271618667727432512908557948625194790858873 : ℝ)
      / 87890625000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (47305250114413947955605323925156165707375332277 : ℝ)
      / 615234375000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (220398083781252375842521832956736372526733239331 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (36195799153046294453690794647288228795619775759 : ℝ)
      / 41015625000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (155110275445708916104143027119652403778720074777 : ℝ)
      / 123046875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (648164555074967973874995622337939608365979966831 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (295146010084758828451297463646159384854179069777 : ℝ)
      / 615234375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (900145613156146763029355970386967406831694597 : ℝ)
      / 9765625000000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRPair3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRPair3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRPair3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRPair3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRPair3Low s =
      (900145613156146763029355970386967406831694597 : ℝ)
      / 9765625000000000000000000000000000000000000
      + (40727282126840757617859407717797296623439299 : ℝ)
      / 246093750000000000000000000000000000000000 * (s - (1 : ℝ))
      + (779213037394253378914843306090756325477 : ℝ) / 7031250000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (3489877925213938981261856929875563 : ℝ)
      / 93750000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (65187115357300981733154171059 : ℝ)
      / 9375000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (2299227522249503073550883 : ℝ)
      / 3125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (19402508923234870039 : ℝ)
      / 468750000000000000000 * (s - (1 : ℝ)) ^ 6 + (633267929288389 : ℝ) / 656250000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRPair3Low
    ring
  rw [key]
  positivity

private theorem hbSpRPair3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPair3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRPair3_iv0 hs h0
  exact hbSpRPair3_tail h0.le

private theorem hbSpRPair3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRPairB3 s := by
  rw [hbSpRPair3_eq]
  exact le_trans (hbSpRPair3_low_nonneg hs) (hbSpRPair3_low_le hs)

private def hbSpRTailB0 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  bernB0 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L

private def hbSpRTail0Exact (s : ℝ) : ℝ :=
  ((-193099419718081320150125500070144181343 : ℝ) / 3515625000000000000000000000000000
    + (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-571513494755318705426797988677 : ℝ) / 15625000000000000000000000
    + (140945894578814468923501368578657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt
    2) * s + ((-2744450444741711397833797988677 : ℝ) / 281250000000000000000000000
    + (5226898960327182422228169 : ℝ) / 625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-43056391163277440647 : ℝ) / 31250000000000000 + (7687760897845652740742723 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-124206436486677440647 : ℝ)
    / 1125000000000000000 + (1713789301556159 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-15027786171 : ℝ) / 3125000000 + (4777679101556159 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-556584673 : ℝ) / 6250000000 + (189129 : ℝ) / 625000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (63043 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbSpRTail0_eq (s : ℝ) : hbSpRTailB0 s = hbSpRTail0Exact s := by
  simp only [hbSpRTailB0, hbSpRTail0Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB0,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRTail0Low (s : ℝ) : ℝ :=
  (197197423205284919939463487913639614010262757 : ℝ) / 70312500000000000000000000000000000000000
    + (91908784884791850562681728752087276319268991 : ℝ) / 23437500000000000000000000000000000000000
    * s + (1163855369465695763008133941653160477 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (104066177220038363481457344449471117 : ℝ) / 187500000000000000000000000000000 * s ^ 3
    + (939233301108022417133723147 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (135055235709747887666804561 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (21181032953747573 : ℝ) / 62500000000000000 * s ^ 6 + (424553645773771 : ℝ)
    / 62500000000000000 * s ^ 7

private theorem hbSpRTail0_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRTail0Low s ≤ hbSpRTail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRTail0Exact s - hbSpRTail0Low s =
      (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (140945894578814468923501368578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (5226898960327182422228169 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 2
      + (7687760897845652740742723 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (1713789301556159 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (4777679101556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (189129 : ℝ) / 625000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbSpRTail0Exact hbSpRTail0Low hbGapLo
    ring
  have hrem : 0 ≤
      (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (140945894578814468923501368578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (5226898960327182422228169 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 2
      + (7687760897845652740742723 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (1713789301556159 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (4777679101556159 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (189129 : ℝ) / 625000 * hbGapLo * s ^ 6 + (63043 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRTail0Low s =
      (197197423205284919939463487913639614010262757 : ℝ)
      / 70312500000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (25876692454552656113504525025808423859838223 : ℝ)
      / 1098632812500000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (1188197187284089719846604221286129585517471947 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (131158217270824219015417000983589898796958901 : ℝ)
      / 781250000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (935548372737772374715437667700802022751022397 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (2496031599808377397635716329554529984520655623 : ℝ)
      / 17578125000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3936896329435036642305168606354230245443681137 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (66383148705114798450690820781759817146806973 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRTail0Low s =
      (66383148705114798450690820781759817146806973 : ℝ) / 7031250000000000000000000000000000000000
      + (236641359974333083081062949456318984944268991 : ℝ)
      / 23437500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (242567720557917929085540835409840053 : ℝ) / 56250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (544508082924737241176158031048413351 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (140426248518075928453413683 : ℝ)
      / 1125000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (175855782994868276366804561 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (2415290847416397 : ℝ) / 6250000000000000
      * (s - (1 : ℝ)) ^ 6 + (424553645773771 : ℝ) / 62500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRTail0Low
    ring
  rw [key]
  positivity

private theorem hbSpRTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRTail0_iv0 hs h0
  exact hbSpRTail0_tail h0.le

private theorem hbSpRTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTailB0 s := by
  rw [hbSpRTail0_eq]
  exact le_trans (hbSpRTail0_low_nonneg hs) (hbSpRTail0_low_le hs)

private def hbSpRTailB1 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB1 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSpRTail1Exact (s : ℝ) : ℝ :=
  ((-193099419718081320150125500070144181343 : ℝ) / 1171875000000000000000000000000000
    + (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-5211441095948835769993066469753 : ℝ) / 46875000000000000000000000
    + (142624524480135654335330283578657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt
    2) * s + ((-8900901395795627355269336251861 : ℝ) / 281250000000000000000000000
    + (50762390844817700424904391 : ℝ) / 1875000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-454608462815962218193 : ℝ) / 93750000000000000 + (26999062352858735111492579 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-472473462096058422889 : ℝ)
    / 1125000000000000000 + (3912406696343471 : ℝ) / 7500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-60624817793 : ℝ) / 3125000000 + (19507739523019217 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-6951944467 : ℝ) / 18750000000 + (815717 : ℝ) / 625000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (280619 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbSpRTail1_eq (s : ℝ) : hbSpRTailB1 s = hbSpRTail1Exact s := by
  simp only [hbSpRTailB1, hbSpRTail1Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB1,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRTail1Low (s : ℝ) : ℝ :=
  (197197423205284919939463487913639614010262757 : ℝ) / 23437500000000000000000000000000000000000
    + (275729978402438058123729263556575093957806973 : ℝ)
    / 23437500000000000000000000000000000000000 * s + (3734855685729119480801977935107610001 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 + (121177026463648584931290214171207247 : ℝ)
    / 62500000000000000000000000000000 * s ^ 3 + (714946659250726047022235881 : ℝ)
    / 2250000000000000000000000 * s ^ 4 + (555854753396501716384602143 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (276559968666730787 : ℝ) / 187500000000000000 * s ^ 6
    + (1889786645993843 : ℝ) / 62500000000000000 * s ^ 7

private theorem hbSpRTail1_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRTail1Low s ≤ hbSpRTail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRTail1Exact s - hbSpRTail1Low s =
      (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (142624524480135654335330283578657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (50762390844817700424904391 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (26999062352858735111492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (3912406696343471 : ℝ) / 7500000000000 * hbGapLo * s ^ 4 + (19507739523019217 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (815717 : ℝ) / 625000 * hbGapLo * s ^ 6 + (280619 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbSpRTail1Exact hbSpRTail1Low hbGapLo
    ring
  have hrem : 0 ≤
      (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (142624524480135654335330283578657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (50762390844817700424904391 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (26999062352858735111492579 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (3912406696343471 : ℝ) / 7500000000000 * hbGapLo * s ^ 4 + (19507739523019217 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (815717 : ℝ) / 625000 * hbGapLo * s ^ 6 + (280619 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRTail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRTail1Low s =
      (197197423205284919939463487913639614010262757 : ℝ)
      / 23437500000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (8625583025205377592187362911208606208487741 : ℝ) / 122070312500000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (3570686846778594987502714744893219724802415841 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3558418742301693354276042079136290310267890327 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (8497147290010120650646029059652572044259201573 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (7596727982615920579846868708756334082311966869 : ℝ)
      / 17578125000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (12055165791165466026474246293333722447581043411 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (204649569473596236486191411655920352690420919 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRTail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRTail1Low s =
      (204649569473596236486191411655920352690420919 : ℝ) / 7031250000000000000000000000000000000000
      + (252256007998474503062128058064522471194268991 : ℝ)
      / 7812500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (825861418340876658113754818213020567 : ℝ) / 56250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (1989485204356005734084228451440865223 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (2751553592056477151732492917 : ℝ)
      / 5625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (733696390466301399484602143 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (31624548823260149 : ℝ) / 18750000000000000
      * (s - (1 : ℝ)) ^ 6 + (1889786645993843 : ℝ) / 62500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRTail1Low
    ring
  rw [key]
  positivity

private theorem hbSpRTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRTail1_iv0 hs h0
  exact hbSpRTail1_tail h0.le

private theorem hbSpRTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTailB1 s := by
  rw [hbSpRTail1_eq]
  exact le_trans (hbSpRTail1_low_nonneg hs) (hbSpRTail1_low_le hs)

private def hbSpRTailB2 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB2 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSpRTail2Exact (s : ℝ) : ℝ :=
  ((-193099419718081320150125500070144181343 : ℝ) / 1171875000000000000000000000000000
    + (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-5279260739099803191144951041413 : ℝ) / 46875000000000000000000000
    + (144303154381456839747159198578657303 : ℝ) / 1640625000000000000000000000000 * Real.sqrt
    2) * s + ((-9165187771827009047069278537691 : ℝ) / 281250000000000000000000000
    + (52014260618657354249755261 : ℝ) / 1875000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-157884335025640425929 : ℝ) / 31250000000000000 + (27958226895486008000756989 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-492718213689331427449 : ℝ)
    / 1125000000000000000 + (6799786466038657 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-62310564573 : ℝ) / 3125000000 + (20350377808954817 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-6915239377 : ℝ) / 18750000000 + (840667 : ℝ) / 625000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (280129 : ℝ) / 13125000 * Real.sqrt 2) * s ^ 7

private theorem hbSpRTail2_eq (s : ℝ) : hbSpRTailB2 s = hbSpRTail2Exact s := by
  simp only [hbSpRTailB2, hbSpRTail2Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB2,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRTail2Low (s : ℝ) : ℝ :=
  (197197423205284919939463487913639614010262757 : ℝ) / 23437500000000000000000000000000000000000
    + (275733602150500564559413340856888358957806973 : ℝ)
    / 23437500000000000000000000000000000000000 * s + (3737406297411887017845076832455738571 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 + (370657445026624546000695435678830131 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 + (3727533080449343649800483381 : ℝ)
    / 11250000000000000000000000 * s ^ 4 + (585462622454579567864714543 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (287512408081070237 : ℝ) / 187500000000000000 * s ^ 6
    + (1886486814348313 : ℝ) / 62500000000000000 * s ^ 7

private theorem hbSpRTail2_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRTail2Low s ≤ hbSpRTail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRTail2Exact s - hbSpRTail2Low s =
      (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (144303154381456839747159198578657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (52014260618657354249755261 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (27958226895486008000756989 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (6799786466038657 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (20350377808954817 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (840667 : ℝ) / 625000 * hbGapLo * s ^ 6 + (280129 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    unfold hbSpRTail2Exact hbSpRTail2Low hbGapLo
    ring
  have hrem : 0 ≤
      (9567592725680348907094449997995987 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (144303154381456839747159198578657303 : ℝ) / 1640625000000000000000000000000 * hbGapLo * s
      + (52014260618657354249755261 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (27958226895486008000756989 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (6799786466038657 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (20350377808954817 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (840667 : ℝ) / 625000 * hbGapLo * s ^ 6 + (280129 : ℝ)
      / 13125000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRTail2Low s =
      (197197423205284919939463487913639614010262757 : ℝ)
      / 23437500000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (25876805696679609439619652441443213391088223 : ℝ) / 366210937500000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (3570763657563689199097254895608050693052415841 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3558861701109485558972070037815653353017890327 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (2833385779109503630421807259837641961253067191 : ℝ)
      / 4687500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (7602318402968217307245240647724078211061966869 : ℝ)
      / 17578125000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (12070605861522224627484008977879754158831043411 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (68352263705551204995309052647187084646806973 : ℝ)
      / 2343750000000000000000000000000000000000 * s ^ 7 := by
    unfold hbSpRTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRTail2Low s =
      (68352263705551204995309052647187084646806973 : ℝ) / 2343750000000000000000000000000000000000
      + (2283369516643528421530892078029533616998420919 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (33522066471576979555891580523060839 : ℝ) / 2250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (2050962725737500171136597346136490393 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (575456698201643993859462701 : ℝ)
      / 1125000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (769854934233616081964714543 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (32712863118238481 : ℝ) / 18750000000000000
      * (s - (1 : ℝ)) ^ 6 + (1886486814348313 : ℝ) / 62500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRTail2Low
    ring
  rw [key]
  positivity

private theorem hbSpRTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRTail2_iv0 hs h0
  exact hbSpRTail2_tail h0.le

private theorem hbSpRTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTailB2 s := by
  rw [hbSpRTail2_eq]
  exact le_trans (hbSpRTail2_low_nonneg hs) (hbSpRTail2_low_le hs)

private def hbSpRTailB3 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB3 (hbTail_c0 p) (hbTail_c1 p) (hbTail_c2 p) (hbTail_c3 p) L U

private def hbSpRTail3Exact (s : ℝ) : ℝ :=
  ((-193099419718081320150125500070144181343 : ℝ) / 3515625000000000000000000000000000
    + (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * Real.sqrt 2) + (
    (-1782360127416923537432278537691 : ℝ) / 46875000000000000000000000
    + (145981784282778025158988113578657303 : ℝ) / 4921875000000000000000000000000 * Real.sqrt
    2) * s + ((-3008736820773093089633740274507 : ℝ) / 281250000000000000000000000
    + (16932566654821201091535377 : ℝ) / 1875000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-29106154199118276307 : ℝ) / 18750000000000000 + (8287985280472925630007133 : ℝ)
    / 5625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-136402353814350445207 : ℝ)
    / 1125000000000000000 + (5114578621067093 : ℝ) / 37500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-14850376871 : ℝ) / 3125000000 + (3875469387491759 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-3967568747 : ℝ) / 56250000000 + (98679 : ℝ) / 625000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (26099 : ℝ) / 39375000 * Real.sqrt 2) * s ^ 7

private theorem hbSpRTail3_eq (s : ℝ) : hbSpRTailB3 s = hbSpRTail3Exact s := by
  simp only [hbSpRTailB3, hbSpRTail3Exact, hbTail_c0, hbTail_c1, hbTail_c2, hbTail_c3, bernB3,
    hbPhiA_c0, hbPhiA_c1, hbPhiA_c2, hbPhiA_c3, hbPhiB_c0, hbPhiB_c1, hbPhiB_c2, hbPhiB_c3]
  ring

private def hbSpRTail3Low (s : ℝ) : ℝ :=
  (197197423205284919939463487913639614010262757 : ℝ) / 70312500000000000000000000000000000000000
    + (91912408632854356998365806052400541319268991 : ℝ) / 23437500000000000000000000000000000000000
    * s + (1166405981148463300051232839001289047 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (33212610318136187349427379204893169 : ℝ) / 62500000000000000000000000000000 * s ^ 3
    + (805908397372716324623027123 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (93589117718686747146916961 : ℝ) / 18750000000000000000000000 * s ^ 5
    + (85922174638998307 : ℝ) / 562500000000000000 * s ^ 6 + (175759808401403 : ℝ)
    / 187500000000000000 * s ^ 7

private theorem hbSpRTail3_low_le {s : ℝ} (hs : 0 ≤ s) : hbSpRTail3Low s ≤ hbSpRTail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : hbSpRTail3Exact s - hbSpRTail3Low s =
      (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (145981784282778025158988113578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (16932566654821201091535377 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (8287985280472925630007133 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (5114578621067093 : ℝ) / 37500000000000 * hbGapLo * s ^ 4 + (3875469387491759 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (98679 : ℝ) / 625000 * hbGapLo * s ^ 6 + (26099 : ℝ)
      / 39375000 * hbGapLo * s ^ 7 := by
    unfold hbSpRTail3Exact hbSpRTail3Low hbGapLo
    ring
  have hrem : 0 ≤
      (3189197575226782969031483332665329 : ℝ) / 78125000000000000000000000000 * hbGapLo
      + (145981784282778025158988113578657303 : ℝ) / 4921875000000000000000000000000 * hbGapLo * s
      + (16932566654821201091535377 : ℝ) / 1875000000000000000000 * hbGapLo * s ^ 2
      + (8287985280472925630007133 : ℝ) / 5625000000000000000000 * hbGapLo * s ^ 3
      + (5114578621067093 : ℝ) / 37500000000000 * hbGapLo * s ^ 4 + (3875469387491759 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (98679 : ℝ) / 625000 * hbGapLo * s ^ 6 + (26099 : ℝ)
      / 39375000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem hbSpRTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ hbSpRTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * hbSpRTail3Low s =
      (197197423205284919939463487913639614010262757 : ℝ)
      / 70312500000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (25876862317743086102677216149260608156713223 : ℝ)
      / 1098632812500000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (1188273998069183931441144372000960553767471947 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (1180433612548911103610780967531672131922630109 : ℝ)
      / 7031250000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (2805831096101401012589705722962759907753067191 : ℝ)
      / 14062500000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (2493714653378652819929088268522274113270655623 : ℝ)
      / 17578125000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3929089243583233727629931290900261956693681137 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (7349980846801018798380729674155635377422997 : ℝ) / 781250000000000000000000000000000000000
      * s ^ 7 := by
    unfold hbSpRTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * hbSpRTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem hbSpRTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ hbSpRTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : hbSpRTail3Low s =
      (7349980846801018798380729674155635377422997 : ℝ) / 781250000000000000000000000000000000000
      + (701398689901408115349928403817788331082806973 : ℝ)
      / 70312500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (233429561975307554301075530273340461 : ℝ) / 56250000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (163302935308679029556175641914679507 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (556410749259059502231889003 : ℝ)
      / 5625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (111142648244129354846916961 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (8961313061542777 : ℝ) / 56250000000000000
      * (s - (1 : ℝ)) ^ 6 + (175759808401403 : ℝ) / 187500000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold hbSpRTail3Low
    ring
  rw [key]
  positivity

private theorem hbSpRTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact hbSpRTail3_iv0 hs h0
  exact hbSpRTail3_tail h0.le

private theorem hbSpRTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ hbSpRTailB3 s := by
  rw [hbSpRTail3_eq]
  exact le_trans (hbSpRTail3_low_nonneg hs) (hbSpRTail3_low_le hs)

end B4Cases

/-! ## H. Exclusion theorems: `Δ_ε < 73 / 50`, `ν < 50 / 77` -/

section B4Exclusion

/-- Every scalar block carrying `b_4` (`ℓ = 0`, `Δ ≥ 73 / 50`) has nonnegative pairing with
`ising3dDualAlpha7B4`. Uses the exact `(k = 0, 1, 2)` triple and the tail from `Δ + 6`. -/
theorem ising3dDualAlpha7B4_scalar_nonneg {Δ : ℝ} (hΔ : (73 : ℝ) / 50 ≤ Δ)
    (B : Unitary3DBlockData7B4 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7B4 j * B.crossingVec j := by
  have hΔh : 1 / 2 < Δ := by linarith
  set s : ℝ := Δ - (73 : ℝ) / 50 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (73 : ℝ) / 50 + s := by linarith
  have hC2 : casimir3d Δ 0 = Δ * (Δ - 3) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_triple_and_tail ising3dDualAlpha7B4
  · have key : hbQ Δ *
        ((∑ j : Fin 10, ising3dDualAlpha7B4 j *
            radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) Δ j) +
          casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, ising3dDualAlpha7B4 j *
              radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 2) j) +
          casimir3d_b4 Δ 0 * rhoCoord (1 / 2) ^ 4 *
            (∑ j : Fin 10, ising3dDualAlpha7B4 j *
              radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 4) j)) =
        hbScTripleVal s := by
      rw [show ∀ X Y Z : ℝ, hbQ Δ * (X + casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 * Y +
          casimir3d_b4 Δ 0 * rhoCoord (1 / 2) ^ 4 * Z) =
          hbQ Δ * X + (casimir3d_b2 Δ 0 * hbQ Δ) * rhoCoord (1 / 2) ^ 2 * Y +
          (casimir3d_b4 Δ 0 * hbQ Δ) * rhoCoord (1 / 2) ^ 4 * Z from fun X Y Z => by ring]
      rw [casimir3d_b2_mul_hbQ hΔh, casimir3d_b4_mul_hbQ hΔh, hbRadialBasisVec3D7_triple_eq,
        hC2]
      unfold hbScTripleVal
      rw [hDs]
    have hval := hbScTriple_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (hbQ_pos hΔh)
  · intro t ht
    rw [hbRadialBasisVec3D7_tail_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 6 + t = (373 : ℝ) / 50 + q := by linarith
    have hC2_lo : (-9 : ℝ) / 4 ≤ casimir3d Δ 0 := by
      rw [hC2]; nlinarith [sq_nonneg (Δ - 3 / 2)]
    have hC2_hi : casimir3d Δ 0 ≤ (73 : ℝ) / 50 * ((73 : ℝ) / 50 - 3) + q ^ 2 := by
      rw [hC2, hDs]
      have hsq : s ≤ q := by linarith
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hsq)]
    rw [hp]
    refine cubic_bernstein_nonneg (L := (-9 : ℝ) / 4)
      (U := (73 : ℝ) / 50 * ((73 : ℝ) / 50 - 3) + q ^ 2) hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact hbScTail0_nonneg hq
    · exact hbScTail1_nonneg hq
    · exact hbScTail2_nonneg hq
    · exact hbScTail3_nonneg hq

/-- Spin-`2` blocks (`Δ ≥ 3`): exact Casimir, paired `(k = 0, 1)` term with `b_2 ≥ 1`. -/
theorem ising3dDualAlpha7B4_spin2_nonneg {Δ : ℝ} (hΔ : (3 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 2) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7B4 j * B.crossingVec j := by
  set s : ℝ := Δ - 3 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (3 : ℝ) + s := by linarith
  have hC2 : casimir3d Δ 2 = Δ * (Δ - 3) + (6 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7B4 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by norm_num, by norm_num; linarith⟩)
  · rw [hbRadialBasisVec3D7_pair_eq, hC2, hDs]
    exact hbSp2Pair_nonneg hs
  · intro t ht
    rw [hbRadialBasisVec3D7_tail_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (5 : ℝ) + q := by linarith
    have hC2_lo : (6 : ℝ) ≤ casimir3d Δ 2 := by
      rw [hC2]; nlinarith
    have hC2_hi : casimir3d Δ 2 ≤ ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ) := by
      rw [hC2]
      have hle : Δ ≤ 3 + q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 3 + q + Δ - 3)]
    rw [hp]
    refine cubic_bernstein_nonneg (L := (6 : ℝ))
      (U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact hbSp2Tail0_nonneg hq
    · exact hbSp2Tail1_nonneg hq
    · exact hbSp2Tail2_nonneg hq
    · exact hbSp2Tail3_nonneg hq

/-- Spin-`4` blocks (`Δ ≥ 5`): exact Casimir, paired `(k = 0, 1)` term with `b_2 ≥ 1`. -/
theorem ising3dDualAlpha7B4_spin4_nonneg {Δ : ℝ} (hΔ : (5 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 4) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7B4 j * B.crossingVec j := by
  set s : ℝ := Δ - 5 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (5 : ℝ) + s := by linarith
  have hC2 : casimir3d Δ 4 = Δ * (Δ - 3) + (20 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7B4 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by norm_num, by norm_num; linarith⟩)
  · rw [hbRadialBasisVec3D7_pair_eq, hC2, hDs]
    exact hbSp4Pair_nonneg hs
  · intro t ht
    rw [hbRadialBasisVec3D7_tail_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = (7 : ℝ) + q := by linarith
    have hC2_lo : (30 : ℝ) ≤ casimir3d Δ 4 := by
      rw [hC2]; nlinarith
    have hC2_hi : casimir3d Δ 4 ≤ ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ) := by
      rw [hC2]
      have hle : Δ ≤ 5 + q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 5 + q + Δ - 3)]
    rw [hp]
    refine cubic_bernstein_nonneg (L := (30 : ℝ))
      (U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact hbSp4Tail0_nonneg hq
    · exact hbSp4Tail1_nonneg hq
    · exact hbSp4Tail2_nonneg hq
    · exact hbSp4Tail3_nonneg hq

/-- Spin `ℓ ≥ 6` blocks (`Δ ≥ ℓ + 1`): Casimir bracketed in `x = Δ - 7`, `b_2 ≥ 1`. -/
theorem ising3dDualAlpha7B4_spin_ge6_nonneg {Δ : ℝ} {ℓ : ℕ} (hℓ : 6 ≤ ℓ)
    (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7B4 j * B.crossingVec j := by
  have hℓr : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail ising3dDualAlpha7B4 (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [hbRadialBasisVec3D7_pair_eq]
    set m : ℝ := (ℓ : ℝ) - 6 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set x : ℝ := m + s with hx_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hx : 0 ≤ x := by linarith
    have hDx : Δ = 7 + x := by linarith
    have hℓm : (ℓ : ℝ) = 6 + m := by linarith
    have hC2_lo : (7 + x) * (4 + x) + 42 ≤ casimir3d (7 + x) ℓ := by
      unfold casimir3d
      rw [hℓm]
      nlinarith
    have hC2_hi : casimir3d (7 + x) ℓ ≤ (7 + x) * (4 + x) + (6 + x) * (7 + x) := by
      unfold casimir3d
      rw [hℓm]
      have hmx : m ≤ x := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hmx) (by linarith : (0 : ℝ) ≤ 13 + x + m)]
    rw [hDx]
    refine cubic_bernstein_nonneg (L := (7 + x) * (4 + x) + 42)
      (U := (7 + x) * (4 + x) + (6 + x) * (7 + x)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact hbSpRPair0_nonneg hx
    · exact hbSpRPair1_nonneg hx
    · exact hbSpRPair2_nonneg hx
    · exact hbSpRPair3_nonneg hx
  · intro t ht
    rw [hbRadialBasisVec3D7_tail_eq]
    set m : ℝ := (ℓ : ℝ) - 6 with hm_def
    set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
    set q : ℝ := m + s + t with hq_def
    have hm : 0 ≤ m := by linarith
    have hs : 0 ≤ s := by linarith
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 2 + t = 9 + q := by linarith
    have hℓm : (ℓ : ℝ) = 6 + m := by linarith
    have hΔms : Δ = 7 + m + s := by linarith
    have hC2_lo : (70 : ℝ) ≤ casimir3d Δ ℓ := by
      unfold casimir3d
      rw [hℓm, hΔms]
      nlinarith [mul_nonneg hm hs]
    have hC2_hi : casimir3d Δ ℓ ≤ (7 + q) * (4 + q) + (6 + q) * (7 + q) := by
      unfold casimir3d
      rw [hℓm, hΔms]
      have h1 : m + s ≤ q := by linarith
      have h2 : m ≤ q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 11 + q + m + s),
        mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 13 + q + m)]
    rw [hp]
    refine cubic_bernstein_nonneg (L := (70 : ℝ))
      (U := (7 + q) * (4 + q) + (6 + q) * (7 + q)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact hbSpRTail0_nonneg hq
    · exact hbSpRTail1_nonneg hq
    · exact hbSpRTail2_nonneg hq
    · exact hbSpRTail3_nonneg hq

/-- Every unitary spinning block (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`) has nonnegative pairing with
`ising3dDualAlpha7B4`. -/
theorem ising3dDualAlpha7B4_spinning_nonneg {Δ : ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hev : Even ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, ising3dDualAlpha7B4 j * B.crossingVec j := by
  obtain ⟨k, hk⟩ := hev
  rcases (by omega : ℓ = 2 ∨ ℓ = 4 ∨ 6 ≤ ℓ) with h2 | h4 | h6
  · subst h2
    exact ising3dDualAlpha7B4_spin2_nonneg (by norm_num at hΔ; linarith) B
  · subst h4
    exact ising3dDualAlpha7B4_spin4_nonneg (by norm_num at hΔ; linarith) B
  · exact ising3dDualAlpha7B4_spin_ge6_nonneg h6 hΔ B

/-- **Headline `Λ = 7` 3D Ising theorem with exact `b_4` (`Δ_ε < 1.46`, `ν < 0.6494`):**
every unitary 3D `SO(4, 1)` crossing-equation solution at `Δ_σ = 51815 / 100000` whose blocks
carry the exact level-4 coefficient `c_2 = b_4(Δ, ℓ) c_0` (the hypotheses of
`Unitary3DCrossingSolution7B4`) contains a scalar primary `ε` with
* `Δ_ε < 73 / 50` (`1.46`)
* `ν = 1 / (3 - Δ_ε) < 50 / 77` (`≈ 0.64935`). -/
theorem bootstrap3d_ising_lambda7_b4_gap_and_nu_bound
    (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 := by
  obtain ⟨i, hspin, hdim⟩ := S.exists_scalar_lt ising3dDualAlpha7B4
    ising3dDualAlpha7B4_identity_pos
    (fun Δ B hΔ => ising3dDualAlpha7B4_scalar_nonneg hΔ B)
    (fun Δ ℓ B hℓ hev hΔ => ising3dDualAlpha7B4_spinning_nonneg hℓ hev hΔ B)
  refine ⟨i, hspin, hdim, ?_⟩
  have hpos : 0 < 3 - S.dim i := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

/-- The new bound is below the base `Λ = 7` bound `38 / 25` of `Bootstrap3DHighOrder`. -/
theorem lambda7_b4_gap_lt_base : (73 : ℝ) / 50 < 38 / 25 := by norm_num

end B4Exclusion

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
