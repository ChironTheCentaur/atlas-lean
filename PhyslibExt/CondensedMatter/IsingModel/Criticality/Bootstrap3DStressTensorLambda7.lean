/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor

/-!
# 3D bootstrap at `Λ = 7`: `c_T / c_T^{free} ≥ 9/10` at `Δ_σ = 0.51815`

`Bootstrap3DStressTensor` bounds the stress-tensor OPE coefficient with a three-component
(`Λ = 3`) functional and gets `c_T / c_T^{free} ≥ 13/25`. This module does the same with the
ten-component `Λ = 7` framework of `Bootstrap3DHighOrder` (`Unitary3DBlockData7`,
`Unitary3DCrossingSolution7`, `radialBasisVec3D7`) and a new rational functional `st7Alpha`, and
gets

* `p_T · c_0(T) ≤ 1905 / 100` (`bootstrap3d_lambda7_stress_tensor_ope_bound`),
* `c_T / c_T^{free} ≥ 9 / 10` (`bootstrap3d_lambda7_stress_tensor_cT_ratio_bound`),

for every operator of spin `2` and dimension `3` in every unitary `Λ = 7` crossing solution at
`Δ_σ = 51815 / 100000`. As in `Bootstrap3DStressTensor` there is no gap assumption: scalars are
only assumed to satisfy `Δ > 1/2`, spinning operators `Δ ≥ ℓ + 1`. The ratio uses
`cTRatioOverFree` of `Bootstrap3DStressTensor` unchanged.

## Comparison

| result | `Λ` | `c_T / c_T^{free}` lower bound |
| --- | --- | --- |
| `bootstrap3d_stress_tensor_cT_ratio_bound` | 3 | `13/25 = 0.52` |
| this module | 7 | `9/10 = 0.90` |
| float LP optimum for the same `Λ = 7` hypotheses (not a proof) | 7 | `≈ 0.9075` |
| numerical bootstrap estimate for 3D Ising (high `Λ`, true blocks) | — | `≈ 0.9466` |

## Method

`st7Alpha · radialBasisVec3D7 a C_2 p` is an exact polynomial in `ℚ(√2)[C_2, p]`, cubic in
`C_2` (`st7_dot_eq`). Positivity on every unitary block is reduced, via
`Unitary3DBlockData7.functional_nonneg_of_pair_and_tail`, to 27 univariate polynomial
conditions `st7F_*` in one variable `v ≥ 0`:

* paired leading terms with the **exact** `b_2(Δ, ℓ)` (denominator cleared) for scalars
  (`Δ > 1/2`), spin `2` and spin `4`;
* paired leading terms for all spins `ℓ ≥ 6` at once, with `b_2 ≥ 1` and the cubic Bernstein
  reduction of `cubic_bernstein_nonneg` over a `C_2` interval;
* tail terms (`p = Δ + 2 + t`) for scalars (two regions), spin `2`, spin `4` and spins `ℓ ≥ 6`,
  again by the cubic Bernstein reduction.

Each condition is certified on `v ≥ 0` by an explicit decomposition: on a piece `[a, b]` it is
written in the Bernstein form `∑ γ_k s^k u^{n-k}` (`s = v - a`, `u = b - v`), on `[a, ∞)` as
`∑ γ_k s^k`, and every `ℚ(√2)` coefficient `γ_k = A_k + B_k √2` is split against twelve-digit
rational bounds on `√2` (`st7_qsqrt2_nonneg`). The stress tensor itself has `b_2(3, 2) = 1`, so
the quantitative pair-and-tail bound `st7_functional_ge_of_pair_and_tail` gives
`α · V_T ≥ c_0 · ρ(1/2)³ · m` with `m > 26.6339`, and the crossing equation gives
`p_T · c_0 · ρ(1/2)³ · m ≤ -α · V_id`.

## Scope

Every theorem is conditional on the unitary `Λ = 7` crossing-solution hypotheses packaged in
`Unitary3DCrossingSolution7`, exactly as in `Bootstrap3DHighOrder`. Nothing here derives
conformal invariance or the scaling limit of the lattice Ising model. `9/10` is not the best
value these hypotheses allow; the float LP over the same reductions reaches about `0.9075`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Twelve-digit `√2` bounds -/

section St7SqrtTwo

/-- Twelve-digit rational lower bound `141421356237 / 10¹¹ < √2`. -/
theorem st7_sqrt_two_gt : (141421356237 : ℝ) / 100000000000 < Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Twelve-digit rational upper bound `√2 < 141421356238 / 10¹¹`. -/
theorem st7_sqrt_two_lt : Real.sqrt 2 < (141421356238 : ℝ) / 100000000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- `ℚ(√2)` sign certificate: `P0 + (√2 - lo) Pp + (hi - √2) Pm ≥ 0` for nonnegative parts. -/
theorem st7_qsqrt2_nonneg {P0 Pp Pm : ℝ} (h0 : 0 ≤ P0) (hp : 0 ≤ Pp) (hm : 0 ≤ Pm) :
    0 ≤ P0 + (Real.sqrt 2 - (141421356237 : ℝ) / 100000000000) * Pp +
      ((141421356238 : ℝ) / 100000000000 - Real.sqrt 2) * Pm := by
  have h1 : 0 ≤ Real.sqrt 2 - (141421356237 : ℝ) / 100000000000 := by
    linarith [st7_sqrt_two_gt]
  have h2 : 0 ≤ (141421356238 : ℝ) / 100000000000 - Real.sqrt 2 := by
    linarith [st7_sqrt_two_lt]
  have := mul_nonneg h1 hp
  have := mul_nonneg h2 hm
  linarith

end St7SqrtTwo

/-! ## B. Exact `ℚ(√2)` components of `radialBasisVec3D7` at `Δ_σ = 51815 / 100000`

The helpers of `Bootstrap3DHighOrder` that compute these components are private there, so they
are restated here verbatim (renamed). -/

section St7Basis

private def s7g2_0 (C2 p : ℝ) : ℝ :=
  (7 : ℝ) / 2 * Real.sqrt 2 * p
   - (2 : ℝ) * p ^ 2
   + (2 : ℝ) * C2

private def s7g2_1 (C2 p : ℝ) : ℝ :=
  (-1 : ℝ) / 2 * Real.sqrt 2 * p
   + (18 : ℝ) * p ^ 2
   - (4 : ℝ) * Real.sqrt 2 * p ^ 3
   - (4 : ℝ) * C2
   + (4 : ℝ) * Real.sqrt 2 * C2 * p

private def s7g2_2 (C2 p : ℝ) : ℝ :=
  (93 : ℝ) / 2 * Real.sqrt 2 * p
   - (50 : ℝ) * p ^ 2
   + (48 : ℝ) * Real.sqrt 2 * p ^ 3
   - (16 : ℝ) * p ^ 4
   + (32 : ℝ) * C2
   - (20 : ℝ) * Real.sqrt 2 * C2 * p
   + (16 : ℝ) * C2 * p ^ 2

private def s7g2_3 (C2 p : ℝ) : ℝ :=
  (-87 : ℝ) / 2 * Real.sqrt 2 * p
   + (854 : ℝ) * p ^ 2
   - (340 : ℝ) * Real.sqrt 2 * p ^ 3
   + (256 : ℝ) * p ^ 4
   - (32 : ℝ) * Real.sqrt 2 * p ^ 5
   - (192 : ℝ) * C2
   + (244 : ℝ) * Real.sqrt 2 * C2 * p
   - (144 : ℝ) * C2 * p ^ 2
   + (32 : ℝ) * Real.sqrt 2 * C2 * p ^ 3

private def s7g2_4 (C2 p : ℝ) : ℝ :=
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

private def s7g2_5 (C2 p : ℝ) : ℝ :=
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

private lemma s7_G2_radial (C2 p : ℝ) :
    casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = s7g2_0 C2 p ∧
    casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = s7g2_1 C2 p ∧
    casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = s7g2_2 C2 p ∧
    casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = s7g2_3 C2 p ∧
    casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = s7g2_4 C2 p ∧
    casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = s7g2_5 C2 p := by
  have h0 : casimir3d_G2_0 C2 (fun r => radialPowDerivCoeff r p) = s7g2_0 C2 p := by
    unfold casimir3d_G2_0 radialPowDerivCoeff s7g2_0; ring
  have h1 : casimir3d_G2_1 C2 (fun r => radialPowDerivCoeff r p) = s7g2_1 C2 p := by
    unfold casimir3d_G2_1; rw [h0]; unfold radialPowDerivCoeff s7g2_0 s7g2_1; ring
  have h2 : casimir3d_G2_2 C2 (fun r => radialPowDerivCoeff r p) = s7g2_2 C2 p := by
    unfold casimir3d_G2_2; rw [h0, h1]; unfold radialPowDerivCoeff s7g2_0 s7g2_1 s7g2_2; ring
  have h3 : casimir3d_G2_3 C2 (fun r => radialPowDerivCoeff r p) = s7g2_3 C2 p := by
    unfold casimir3d_G2_3; rw [h0, h1, h2]
    unfold radialPowDerivCoeff s7g2_0 s7g2_1 s7g2_2 s7g2_3; ring
  have h4 : casimir3d_G2_4 C2 (fun r => radialPowDerivCoeff r p) = s7g2_4 C2 p := by
    unfold casimir3d_G2_4; rw [h1, h2, h3]
    unfold radialPowDerivCoeff s7g2_1 s7g2_2 s7g2_3 s7g2_4; ring
  have h5 : casimir3d_G2_5 C2 (fun r => radialPowDerivCoeff r p) = s7g2_5 C2 p := by
    unfold casimir3d_G2_5; rw [h2, h3, h4]
    unfold radialPowDerivCoeff s7g2_2 s7g2_3 s7g2_4 s7g2_5; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def s7g4_0 (C2 p : ℝ) : ℝ :=
  (261 : ℝ) / 32 * Real.sqrt 2 * p
   - (25 : ℝ) / 8 * p ^ 2
   - (5 : ℝ) / 2 * Real.sqrt 2 * p ^ 3
   + (1 : ℝ) * p ^ 4
   + (9 : ℝ) / 2 * C2
   + (5 : ℝ) / 2 * Real.sqrt 2 * C2 * p
   - (2 : ℝ) * C2 * p ^ 2
   + (1 : ℝ) * C2 ^ 2

private def s7g4_1 (C2 p : ℝ) : ℝ :=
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

private def s7g4_2 (C2 p : ℝ) : ℝ :=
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

private def s7g4_3 (C2 p : ℝ) : ℝ :=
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

private lemma s7_G4_radial (C2 p : ℝ) :
    casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = s7g4_0 C2 p ∧
    casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = s7g4_1 C2 p ∧
    casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = s7g4_2 C2 p ∧
    casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = s7g4_3 C2 p := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := s7_G2_radial C2 p
  have h0 : casimir3d_G4_0 C2 (fun r => radialPowDerivCoeff r p) = s7g4_0 C2 p := by
    unfold casimir3d_G4_0; rw [g20, g21, g22]
    unfold radialPowDerivCoeff s7g2_0 s7g2_1 s7g2_2 s7g4_0; ring
  have h1 : casimir3d_G4_1 C2 (fun r => radialPowDerivCoeff r p) = s7g4_1 C2 p := by
    unfold casimir3d_G4_1; rw [h0, g20, g21, g22, g23]
    unfold radialPowDerivCoeff s7g2_0 s7g2_1 s7g2_2 s7g2_3 s7g4_0 s7g4_1; ring
  have h2 : casimir3d_G4_2 C2 (fun r => radialPowDerivCoeff r p) = s7g4_2 C2 p := by
    unfold casimir3d_G4_2; rw [h0, h1, g21, g22, g23, g24]
    unfold radialPowDerivCoeff s7g2_1 s7g2_2 s7g2_3 s7g2_4 s7g4_0 s7g4_1 s7g4_2; ring
  have h3 : casimir3d_G4_3 C2 (fun r => radialPowDerivCoeff r p) = s7g4_3 C2 p := by
    unfold casimir3d_G4_3; rw [h0, h1, h2, g22, g23, g24, g25]
    unfold radialPowDerivCoeff s7g2_2 s7g2_3 s7g2_4 s7g2_5 s7g4_0 s7g4_1 s7g4_2 s7g4_3
    ring
  exact ⟨h0, h1, h2, h3⟩

private def s7g6_0 (C2 p : ℝ) : ℝ :=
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

private def s7g6_1 (C2 p : ℝ) : ℝ :=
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

private lemma s7_G6_radial (C2 p : ℝ) :
    casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = s7g6_0 C2 p ∧
    casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = s7g6_1 C2 p := by
  obtain ⟨_, g21, g22, g23, _, _⟩ := s7_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := s7_G4_radial C2 p
  have h0 : casimir3d_G6_0 C2 (fun r => radialPowDerivCoeff r p) = s7g6_0 C2 p := by
    unfold casimir3d_G6_0; rw [g21, g22, g40, g41, g42]
    unfold s7g2_1 s7g2_2 s7g4_0 s7g4_1 s7g4_2 s7g6_0; ring
  have h1 : casimir3d_G6_1 C2 (fun r => radialPowDerivCoeff r p) = s7g6_1 C2 p := by
    unfold casimir3d_G6_1; rw [h0, g22, g23, g40, g41, g42, g43]
    unfold s7g2_2 s7g2_3 s7g4_0 s7g4_1 s7g4_2 s7g4_3 s7g6_0 s7g6_1; ring
  exact ⟨h0, h1⟩

private def s7bA_0 (_C2 _p : ℝ) : ℝ :=
  (-10363 : ℝ) / 5000
private def s7bB_0 (_C2 p : ℝ) : ℝ :=
  (2 : ℝ) * p

private def s7bA_1 (_C2 p : ℝ) : ℝ :=
  (12084055951 : ℝ) / 250000000000
   - (15363 : ℝ) / 1250 * p ^ 2
private def s7bB_1 (_C2 p : ℝ) : ℝ :=
  (341730307 : ℝ) / 75000000 * p
   + (8 : ℝ) / 3 * p ^ 3

private def s7bA_2 (_C2 p : ℝ) : ℝ :=
  (7032700259057957319 : ℝ) / 125000000000000000000
   - (6598336867147 : ℝ) / 187500000000 * p ^ 2
   - (20363 : ℝ) / 1875 * p ^ 4
private def s7bB_2 (_C2 p : ℝ) : ℝ :=
  (25588702097199787 : ℝ) / 2500000000000000 * p
   + (371706769 : ℝ) / 18750000 * p ^ 3
   + (16 : ℝ) / 15 * p ^ 5

private def s7bA_3 (_C2 p : ℝ) : ℝ :=
  (658884232977758427636487491 : ℝ) / 6250000000000000000000000000
   - (31450695200622805459129 : ℝ) / 281250000000000000000 * p ^ 2
   - (18662375902147 : ℝ) / 281250000000 * p ^ 4
   - (101452 : ℝ) / 28125 * p ^ 6
private def s7bB_3 (_C2 p : ℝ) : ℝ :=
  (373376334025237446636277421 : ℝ) / 13125000000000000000000000 * p
   + (467418574259539361 : ℝ) / 5625000000000000 * p ^ 3
   + (2038510307 : ℝ) / 140625000 * p ^ 5
   + (64 : ℝ) / 315 * p ^ 7

private def s7bA_4 (C2 p : ℝ) : ℝ :=
  (-99868231 : ℝ) / 25000000
   + (55363 : ℝ) / 2500 * p ^ 2
   - (20363 : ℝ) / 2500 * C2
private def s7bB_4 (C2 p : ℝ) : ℝ :=
  (-118993 : ℝ) / 10000 * p
   - (4 : ℝ) * p ^ 3
   + (4 : ℝ) * C2 * p

private def s7bA_5 (C2 p : ℝ) : ℝ :=
  (-19373829914760213 : ℝ) / 1250000000000000
   + (70394017787147 : ℝ) / 375000000000 * p ^ 2
   + (111089 : ℝ) / 1875 * p ^ 4
   - (8170733634049 : ℝ) / 125000000000 * C2
   - (25363 : ℝ) / 625 * C2 * p ^ 2
private def s7bB_5 (C2 p : ℝ) : ℝ :=
  (-107754941925793 : ℝ) / 1500000000000 * p
   - (1402961769 : ℝ) / 12500000 * p ^ 3
   - (16 : ℝ) / 3 * p ^ 5
   + (2313510307 : ℝ) / 37500000 * C2 * p
   + (16 : ℝ) / 3 * C2 * p ^ 3

private def s7bA_6 (C2 p : ℝ) : ℝ :=
  (-38117269676399247879796797 : ℝ) / 625000000000000000000000
   + (228665711043505554553043 : ℝ) / 187500000000000000000 * p ^ 2
   + (69696194542147 : ℝ) / 93750000000 * p ^ 4
   + (74726 : ℝ) / 1875 * p ^ 6
   - (24542566566272431392681 : ℝ) / 62500000000000000000 * C2
   - (14710229979049 : ℝ) / 31250000000 * C2 * p ^ 2
   - (20242 : ℝ) / 625 * C2 * p ^ 4
private def s7bB_6 (C2 p : ℝ) : ℝ :=
  (-286739851394784672882161 : ℝ) / 750000000000000000000 * p
   - (3577839451413649361 : ℝ) / 3750000000000000 * p ^ 3
   - (1518545269 : ℝ) / 9375000 * p ^ 5
   - (32 : ℝ) / 15 * p ^ 7
   + (597847931959159787 : ℝ) / 1250000000000000 * C2 * p
   + (1128966769 : ℝ) / 9375000 * C2 * p ^ 3
   + (32 : ℝ) / 15 * C2 * p ^ 5

private def s7bA_7 (C2 p : ℝ) : ℝ :=
  (-2959794762147 : ℝ) / 250000000000
   + (1438363337 : ℝ) / 25000000 * p ^ 2
   - (80363 : ℝ) / 5000 * p ^ 4
   - (350321981 : ℝ) / 12500000 * C2
   + (55363 : ℝ) / 2500 * C2 * p ^ 2
   - (30363 : ℝ) / 5000 * C2 ^ 2
private def s7bB_7 (C2 p : ℝ) : ℝ :=
  (-4181337533 : ℝ) / 100000000 * p
   + (57219 : ℝ) / 10000 * p ^ 3
   + (2 : ℝ) * p ^ 5
   - (29719 : ℝ) / 10000 * C2 * p
   - (4 : ℝ) * C2 * p ^ 3
   + (2 : ℝ) * C2 ^ 2 * p

private def s7bA_8 (C2 p : ℝ) : ℝ :=
  (-1941094346203556952681 : ℝ) / 12500000000000000000
   + (7080382287735473153 : ℝ) / 3750000000000000 * p ^ 2
   + (9095843705951 : ℝ) / 250000000000 * p ^ 4
   - (156089 : ℝ) / 3750 * p ^ 6
   - (415095722301341463 : ℝ) / 625000000000000 * C2
   + (64587523927147 : ℝ) / 375000000000 * C2 * p ^ 2
   + (131089 : ℝ) / 1875 * C2 * p ^ 4
   - (26426151324049 : ℝ) / 250000000000 * C2 ^ 2
   - (35363 : ℝ) / 1250 * C2 ^ 2 * p ^ 2
private def s7bB_8 (C2 p : ℝ) : ℝ :=
  (-12980008579632950989 : ℝ) / 15000000000000000 * p
   - (1043524434400237 : ℝ) / 1500000000000 * p ^ 3
   + (6943780307 : ℝ) / 75000000 * p ^ 5
   + (8 : ℝ) / 3 * p ^ 7
   + (472221032822737 : ℝ) / 1500000000000 * C2 * p
   - (5777035307 : ℝ) / 37500000 * C2 * p ^ 3
   - (16 : ℝ) / 3 * C2 * p ^ 5
   + (4885290307 : ℝ) / 75000000 * C2 ^ 2 * p
   + (8 : ℝ) / 3 * C2 ^ 2 * p ^ 3

private def s7bA_9 (C2 p : ℝ) : ℝ :=
  (-48971777536230213 : ℝ) / 1250000000000000
   + (5279768908193 : ℝ) / 31250000000 * p ^ 2
   - (20731790329 : ℝ) / 225000000 * p ^ 4
   + (85363 : ℝ) / 22500 * p ^ 6
   - (114878741346823 : ℝ) / 1125000000000 * C2
   + (434311397 : ℝ) / 3515625 * C2 * p ^ 2
   - (70363 : ℝ) / 7500 * C2 * p ^ 4
   - (7757889079 : ℝ) / 225000000 * C2 ^ 2
   + (55363 : ℝ) / 7500 * C2 ^ 2 * p ^ 2
   - (40363 : ℝ) / 22500 * C2 ^ 3
private def s7bB_9 (C2 p : ℝ) : ℝ :=
  (-4665312769561 : ℝ) / 30000000000 * p
   + (9904413487 : ℝ) / 150000000 * p ^ 3
   + (142733 : ℝ) / 18000 * p ^ 5
   - (4 : ℝ) / 9 * p ^ 7
   - (5146037459 : ℝ) / 112500000 * C2 * p
   - (129233 : ℝ) / 9000 * C2 * p ^ 3
   + (4 : ℝ) / 3 * C2 * p ^ 5
   + (115733 : ℝ) / 18000 * C2 ^ 2 * p
   - (4 : ℝ) / 3 * C2 ^ 2 * p ^ 3
   + (4 : ℝ) / 9 * C2 ^ 3 * p

private lemma s7_rbv_eq_0 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 0 =
      s7bA_0 C2 p + s7bB_0 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    s7bA_0,
    s7bB_0]
  ring

private lemma s7_rbv_eq_1 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 1 =
      s7bA_1 C2 p + s7bB_1 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    s7bA_1,
    s7bB_1]
  ring

private lemma s7_rbv_eq_2 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 2 =
      s7bA_2 C2 p + s7bB_2 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    s7bA_2,
    s7bB_2]
  ring

private lemma s7_rbv_eq_3 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 3 =
      s7bA_3 C2 p + s7bB_3 C2 p * Real.sqrt 2 := by
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial]
  simp only [radialPowDerivCoeff,
    s7bA_3,
    s7bB_3]
  ring

private lemma s7_rbv_eq_4 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 4 =
      s7bA_4 C2 p + s7bB_4 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := s7_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21]
  unfold radialPowDerivCoeff s7bA_4 s7bB_4 s7g2_0 s7g2_1
  ring

private lemma s7_rbv_eq_5 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 5 =
      s7bA_5 C2 p + s7bB_5 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := s7_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23]
  unfold radialPowDerivCoeff s7bA_5 s7bB_5 s7g2_0 s7g2_1 s7g2_2 s7g2_3
  ring

private lemma s7_rbv_eq_6 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 6 =
      s7bA_6 C2 p + s7bB_6 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, g24, g25⟩ := s7_G2_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2]
  rw [g20, g21, g22, g23, g24, g25]
  unfold radialPowDerivCoeff s7bA_6 s7bB_6 s7g2_0 s7g2_1 s7g2_2 s7g2_3 s7g2_4 s7g2_5
  ring

private lemma s7_rbv_eq_7 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 7 =
      s7bA_7 C2 p + s7bB_7 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := s7_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := s7_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g40, g41]
  unfold radialPowDerivCoeff s7bA_7 s7bB_7 s7g2_0 s7g2_1 s7g4_0 s7g4_1
  ring

private lemma s7_rbv_eq_8 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 8 =
      s7bA_8 C2 p + s7bB_8 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, g22, g23, _, _⟩ := s7_G2_radial C2 p
  obtain ⟨g40, g41, g42, g43⟩ := s7_G4_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4]
  rw [g20, g21, g22, g23, g40, g41, g42, g43]
  unfold radialPowDerivCoeff s7bA_8 s7bB_8 s7g2_0 s7g2_1 s7g2_2 s7g2_3
    s7g4_0 s7g4_1 s7g4_2 s7g4_3
  ring

private lemma s7_rbv_eq_9 (C2 p : ℝ) :
    radialBasisVec3D7 ising3dDeltaSigma C2 p 9 =
      s7bA_9 C2 p + s7bB_9 C2 p * Real.sqrt 2 := by
  obtain ⟨g20, g21, _, _, _, _⟩ := s7_G2_radial C2 p
  obtain ⟨g40, g41, _, _⟩ := s7_G4_radial C2 p
  obtain ⟨g60, g61⟩ := s7_G6_radial C2 p
  simp only [radialBasisVec3D7, crossing3dVec7, crossingSliceTerm, crossingW,
    binomPowCoeff, ising3dDeltaSigma, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceLT, ↓reduceDIte,
    Nat.reduceSub, Nat.factorial, casimir3d_G2, casimir3d_G4, casimir3d_G6]
  rw [g20, g21, g40, g41, g60, g61]
  unfold radialPowDerivCoeff s7bA_9 s7bB_9 s7g2_0 s7g2_1 s7g4_0 s7g4_1 s7g6_0 s7g6_1
  ring


end St7Basis

/-! ## C. The functional `st7Alpha` -/

section St7Functional

/-- Rational `Λ = 7` dual functional for the `c_T` bound (six significant digits). -/
def st7Alpha : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (961991 : ℝ) / 1000000
  | ⟨2, _⟩ => (-42149 : ℝ) / 200000
  | ⟨3, _⟩ => (245607 : ℝ) / 10000000
  | ⟨4, _⟩ => (100633 : ℝ) / 250000
  | ⟨5, _⟩ => (-264031 : ℝ) / 5000000
  | ⟨6, _⟩ => (186421 : ℝ) / 50000000
  | ⟨7, _⟩ => (-11121 : ℝ) / 250000
  | ⟨8, _⟩ => (51471 : ℝ) / 50000000
  | ⟨9, _⟩ => (-313967 : ℝ) / 100000000

/-- `C_2^0` coefficient of the rational part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiA_c0 (p : ℝ) : ℝ :=
  (-160157105582475261784087885203871963 : ℝ) / 62500000000000000000000000000000000
  - (44541164630262625611098341907 : ℝ) / 9375000000000000000000000000 * p ^ 2
  + (151189928133480082417 : ℝ) / 112500000000000000000 * p ^ 4
  + (11783476543 : ℝ) / 2250000000000 * p ^ 6

/-- `C_2^1` coefficient of the rational part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiA_c1 (p : ℝ) : ℝ :=
  (-11459517053634655626510562309 : ℝ) / 28125000000000000000000000000
  - (45440150790215860933 : ℝ) / 56250000000000000000 * p ^ 2
  - (2898979559 : ℝ) / 150000000000 * p ^ 4

/-- `C_2^2` coefficient of the rational part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiA_c2 (p : ℝ) : ℝ :=
  (30327004959130830289 : ℝ) / 112500000000000000000 - (39224182697 : ℝ) / 750000000000 * p ^ 2

/-- `C_2^3` coefficient of the rational part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiA_c3 (_p : ℝ) : ℝ :=
  (12672650021 : ℝ) / 2250000000000

/-- `C_2^0` coefficient of the `√2` part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiB_c0 (p : ℝ) : ℝ :=
  (519808583617041330896836688306047 : ℝ) / 131250000000000000000000000000000 * p
  + (1831980153577242862609 : ℝ) / 187500000000000000000000 * p ^ 3
  - (2358082379717143 : ℝ) / 11250000000000000 * p ^ 5 + (9266329 : ℝ) / 7875000000 * p ^ 7

/-- `C_2^1` coefficient of the `√2` part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiB_c1 (p : ℝ) : ℝ :=
  (413684952083911610823443 : ℝ) / 562500000000000000000000 * p
  + (1303805123858947 : ℝ) / 5625000000000000 * p ^ 3 - (215313 : ℝ) / 125000000 * p ^ 5

/-- `C_2^2` coefficient of the `√2` part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiB_c2 (p : ℝ) : ℝ :=
  (-473639810393959 : ℝ) / 11250000000000000 * p + (519851 : ℝ) / 75000000 * p ^ 3

/-- `C_2^3` coefficient of the `√2` part of `st7Alpha · radialBasisVec3D7`. -/
def st7PhiB_c3 (p : ℝ) : ℝ :=
  (-313967 : ℝ) / 225000000 * p

/-- `C_2^0` coefficient of `st7Alpha · radialBasisVec3D7` in `ℚ(√2)`. -/
def st7Tc0 (p : ℝ) : ℝ := st7PhiA_c0 p + st7PhiB_c0 p * Real.sqrt 2
/-- `C_2^1` coefficient of `st7Alpha · radialBasisVec3D7` in `ℚ(√2)`. -/
def st7Tc1 (p : ℝ) : ℝ := st7PhiA_c1 p + st7PhiB_c1 p * Real.sqrt 2
/-- `C_2^2` coefficient of `st7Alpha · radialBasisVec3D7` in `ℚ(√2)`. -/
def st7Tc2 (p : ℝ) : ℝ := st7PhiA_c2 p + st7PhiB_c2 p * Real.sqrt 2
/-- `C_2^3` coefficient of `st7Alpha · radialBasisVec3D7` in `ℚ(√2)`. -/
def st7Tc3 (p : ℝ) : ℝ := st7PhiA_c3 p + st7PhiB_c3 p * Real.sqrt 2

/-- `C_2^0` coefficient of the paired term `Φ(D) + ρ(1/2)² Φ(D + 2)` in `ℚ(√2)`. -/
def st7Pc0 (D : ℝ) : ℝ :=
  (st7PhiA_c0 D + 17 * st7PhiA_c0 (D + 2) - 24 * st7PhiB_c0 (D + 2)) +
    (st7PhiB_c0 D + 17 * st7PhiB_c0 (D + 2) - 12 * st7PhiA_c0 (D + 2)) * Real.sqrt 2
/-- `C_2^1` coefficient of the paired term `Φ(D) + ρ(1/2)² Φ(D + 2)` in `ℚ(√2)`. -/
def st7Pc1 (D : ℝ) : ℝ :=
  (st7PhiA_c1 D + 17 * st7PhiA_c1 (D + 2) - 24 * st7PhiB_c1 (D + 2)) +
    (st7PhiB_c1 D + 17 * st7PhiB_c1 (D + 2) - 12 * st7PhiA_c1 (D + 2)) * Real.sqrt 2
/-- `C_2^2` coefficient of the paired term `Φ(D) + ρ(1/2)² Φ(D + 2)` in `ℚ(√2)`. -/
def st7Pc2 (D : ℝ) : ℝ :=
  (st7PhiA_c2 D + 17 * st7PhiA_c2 (D + 2) - 24 * st7PhiB_c2 (D + 2)) +
    (st7PhiB_c2 D + 17 * st7PhiB_c2 (D + 2) - 12 * st7PhiA_c2 (D + 2)) * Real.sqrt 2
/-- `C_2^3` coefficient of the paired term `Φ(D) + ρ(1/2)² Φ(D + 2)` in `ℚ(√2)`. -/
def st7Pc3 (D : ℝ) : ℝ :=
  (st7PhiA_c3 D + 17 * st7PhiA_c3 (D + 2) - 24 * st7PhiB_c3 (D + 2)) +
    (st7PhiB_c3 D + 17 * st7PhiB_c3 (D + 2) - 12 * st7PhiA_c3 (D + 2)) * Real.sqrt 2

private lemma st7_sum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Exact cubic-in-`C_2` form of `st7Alpha · radialBasisVec3D7` with `ℚ(√2)[p]` coefficients. -/
theorem st7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      st7Tc0 p + st7Tc1 p * C2 + st7Tc2 p * C2 ^ 2 + st7Tc3 p * C2 ^ 3 := by
  rw [st7_sum_fin10]
  rw [s7_rbv_eq_0, s7_rbv_eq_1, s7_rbv_eq_2, s7_rbv_eq_3, s7_rbv_eq_4, s7_rbv_eq_5,
    s7_rbv_eq_6, s7_rbv_eq_7, s7_rbv_eq_8, s7_rbv_eq_9]
  simp only [st7Alpha, st7Tc0, st7Tc1, st7Tc2, st7Tc3,
    st7PhiA_c0, st7PhiA_c1, st7PhiA_c2, st7PhiA_c3, st7PhiB_c0, st7PhiB_c1, st7PhiB_c2,
    st7PhiB_c3, s7bA_0, s7bA_1, s7bA_2, s7bA_3, s7bA_4, s7bA_5, s7bA_6, s7bA_7, s7bA_8,
    s7bA_9, s7bB_0, s7bB_1, s7bB_2, s7bB_3, s7bB_4, s7bB_5, s7bB_6, s7bB_7, s7bB_8, s7bB_9]
  ring

/-- Paired leading term with `b_2 = 1`: `Φ(C_2, D) + ρ(1/2)² Φ(C_2, D + 2)` is cubic in `C_2`. -/
theorem st7_pair_one_eq (C2 D : ℝ) :
    (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      1 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
      st7Pc0 D + st7Pc1 D * C2 + st7Pc2 D * C2 ^ 2 + st7Pc3 D * C2 ^ 3 := by
  rw [st7_dot_eq, st7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7Pc0 st7Pc1 st7Pc2 st7Pc3
  linear_combination
    -12 * (st7PhiB_c0 (D + 2) + st7PhiB_c1 (D + 2) * C2 + st7PhiB_c2 (D + 2) * C2 ^ 2 +
      st7PhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- Exact value of `st7Alpha` on the identity block (rational, negative). -/
theorem st7_identity_eq :
    (∑ j : Fin 10, st7Alpha j * identity3dCrossingVec7 ising3dDeltaSigma j) = st7PhiA_c0 0 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, st7_dot_eq]
  unfold st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiB_c0
  ring

end St7Functional

/-! ## D. The 27 condition polynomials and their certificates -/

section St7Conditions

/-- Condition polynomial: scalar pair, `Δ = 1/2 + v`, exact `b_2`, denominator cleared. -/
def st7F_scP (v : ℝ) : ℝ :=
  (
    (499117074182528875884994171609309789661 : ℝ) / 2250000000000000000000000000000000000
    + (3176670415421690627068737382823657264749 : ℝ) / 1312500000000000000000000000000000000 * v
    + (3640811285831344405002878218198617781727 : ℝ) / 437500000000000000000000000000000000 * v ^ 2
    + (564827107926476087340376950281093981 : ℝ) / 49218750000000000000000000000000 * v ^ 3
    + (1937589192809394948303805327049 : ℝ) / 312500000000000000000000000 * v ^ 4
    + (1127006634302240339394873 : ℝ) / 781250000000000000000 * v ^ 5
    + (47900492484415522207 : ℝ) / 312500000000000000 * v ^ 6
    - (1748758701539693 : ℝ) / 136718750000000 * v ^ 7 - (313815360779 : ℝ) / 54687500000 * v ^ 8
    - (982428 : ℝ) / 2734375 * v ^ 9
  ) + (
    (-88214326546736249109587115338359388249 : ℝ) / 562500000000000000000000000000000000
    - (1685354344825474520876618694103948158611 : ℝ) / 984375000000000000000000000000000000 * v
    - (5788419090329682631005654189971093758229 : ℝ) / 984375000000000000000000000000000000 * v ^ 2
    - (1065691046531009005497199230090603509 : ℝ) / 131250000000000000000000000000000 * v ^ 3
    - (342674166286444052361984473697 : ℝ) / 78125000000000000000000000 * v ^ 4
    - (6355917104862511007743141 : ℝ) / 6250000000000000000000 * v ^ 5
    - (8408114618871744521 : ℝ) / 78125000000000000 * v ^ 6
    + (29537997412904993 : ℝ) / 3281250000000000 * v ^ 7
    + (162961962661 : ℝ) / 41015625000 * v ^ 8 + (4339057 : ℝ) / 16406250 * v ^ 9
  ) * Real.sqrt 2

private theorem st7F_scP_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (1 : ℝ) / 16) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 16 - u := ⟨(1 : ℝ) / 16 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (140953038998580865001363937323766082856664041 : ℝ) / 45474735088646411895751953125000000 * u
          ^ 9
      + (272273477349917839758415073855047533401234912279 : ℝ) /
          11459633242338895797729492187500000000 * s * u ^ 8
      + (1631068902879638358084120897144622400926027044581 : ℝ) /
          20372681319713592529296875000000000000 * s ^ 2 * u ^ 7
      + (37995491508408662745011840009728750446431400369217 : ℝ) /
          244472175836563110351562500000000000000 * s ^ 3 * u ^ 6
      + (70111072270240273405564731874351985731551962058179 : ℝ) /
          366708263754844665527343750000000000000 * s ^ 4 * u ^ 5
      + (37703357366295379379951671157240625754496068885721 : ℝ) /
          244472175836563110351562500000000000000 * s ^ 5 * u ^ 4
      + (310798179371555247672022778946116491885240119433 : ℝ) /
          3819877747446298599243164062500000000 * s ^ 6 * u ^ 3
      + (19796127472674218199735929300411289151202529627941 : ℝ) /
          733416527509689331054687500000000000000 * s ^ 7 * u ^ 2
      + (622659638532657792242911105033735442318906104741 : ℝ) /
          122236087918281555175781250000000000000 * s ^ 8 * u
      + (4840433023506611484164739048011655302238234611 : ℝ) /
          11641532182693481445312500000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1411429224747779985753393845413750211984 : ℝ) / 130967237055301666259765625 * u ^ 9
      + (95661458538412037185970287037482055989436 : ℝ) / 916770659387111663818359375 * s * u ^ 8
      + (78296877798750126044887325867254127225729 : ℝ) / 174622982740402221679687500 * s ^ 2 * u ^
          7
      + (16462955037595841202932295563362447601386171 : ℝ) / 14668330550193786621093750000 * s ^ 3
          * u ^ 6
      + (13228341441666413338881411277568371727011259 : ℝ) / 7334165275096893310546875000 * s ^ 4 *
          u ^ 5
      + (9436388738421915772645898344780318664760641 : ℝ) / 4889443516731262207031250000 * s ^ 5 *
          u ^ 4
      + (1260628547611403038846786054585684644495116 : ℝ) / 916770659387111663818359375 * s ^ 6 * u
          ^ 3
      + (9227917909079385721698676636484904757457261 : ℝ) / 14668330550193786621093750000 * s ^ 7 *
          u ^ 2
      + (136668227305016701290169212739650713956687 : ℝ) / 814907252788543701171875000 * s ^ 8 * u
      + (4621635655821700821363519634718872532331 : ℝ) / 232830643653869628906250000 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_1 {v : ℝ} (h0 : (1 : ℝ) / 16 ≤ v) (h1 : v ≤ (3 : ℝ) / 32) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (1 : ℝ) / 16 + s := ⟨v - (1 : ℝ) / 16, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 32 - u := ⟨(1 : ℝ) / 32 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (4840433023506611484164739048011655302238234611 : ℝ) / 22737367544323205947875976562500000 *
          u ^ 9
      + (299841249452586625407116966031027534346253362991 : ℝ) /
          190993887372314929962158203125000000 * s * u ^ 8
      + (28936058399788449731527383623567293486566895424969 : ℝ) /
          5729816621169447898864746093750000000 * s ^ 2 * u ^ 7
      + (35401495052053356024513041692024024384036301015119 : ℝ) /
          3819877747446298599243164062500000000 * s ^ 3 * u ^ 6
      + (8132778678206032985767365531935570036359862835959 : ℝ) /
          763975549489259719848632812500000000 * s ^ 4 * u ^ 5
      + (180937760096459864435154727261043763394303468143913 : ℝ) /
          22919266484677791595458984375000000000 * s ^ 5 * u ^ 4
      + (76562417187274041965981913536122585683251036807 : ℝ) / 20372681319713592529296875000000000
          * s ^ 6 * u ^ 3
      + (5618352706907127120071866736801336910773422430623 : ℝ) /
          5093170329928398132324218750000000000 * s ^ 7 * u ^ 2
      + (8361265550085311065102483092088746883008920009233 : ℝ) /
          45838532969355583190917968750000000000 * s ^ 8 * u
      + (2360647768253529281078802231868754701336481893 : ℝ) / 174622982740402221679687500000000000
          * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (147892340986294426283632628311003921034592 : ℝ) / 14551915228366851806640625 * u ^ 9
      + (1920488589888857768503573713544209538230992 : ℝ) / 20372681319713592529296875 * s * u ^ 8
      + (356192565759557823440141916134699379664870792 : ℝ) / 916770659387111663818359375 * s ^ 2 *
          u ^ 7
      + (856187717279027178566484891971711159986923988 : ℝ) / 916770659387111663818359375 * s ^ 3 *
          u ^ 6
      + (88182960759303544258205470583899755944938556 : ℝ) / 61118043959140777587890625 * s ^ 4 * u
          ^ 5
      + (1362076444961814444668843677401195563007757346 : ℝ) / 916770659387111663818359375 * s ^ 5
          * u ^ 4
      + (7478889503770391474226075406637680334976046 : ℝ) / 7334165275096893310546875 * s ^ 6 * u ^
          3
      + (137467111966931002346579619113381214370763749 : ℝ) / 305590219795703887939453125 * s ^ 7 *
          u ^ 2
      + (106102109165199213907221197227116563801710393 : ℝ) / 916770659387111663818359375 * s ^ 8 *
          u
      + (138628652355570905764360062999736165898759 : ℝ) / 10477378964424133300781250 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) / 32 ≤ v) (h1 : v ≤ (1 : ℝ) / 8) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) / 32 + s := ⟨v - (3 : ℝ) / 32, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 32 - u := ⟨(1 : ℝ) / 32 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (2360647768253529281078802231868754701336481893 : ℝ) / 174622982740402221679687500000000000 *
          u ^ 9
      + (349099394364076848499357181686389885100744616899 : ℝ) /
          5729816621169447898864746093750000000 * s * u ^ 8
      + (6017411200782573863785795522431009779337097283279 : ℝ) /
          45838532969355583190917968750000000000 * s ^ 2 * u ^ 7
      + (3900881777324787149104627692100327847223189583463 : ℝ) /
          11459633242338895797729492187500000000 * s ^ 3 * u ^ 6
      + (4557273507985703694411875791777480224480635368903 : ℝ) /
          4583853296935558319091796875000000000 * s ^ 4 * u ^ 5
      + (1087539552309837311370271021725681006739427176949 : ℝ) /
          572981662116944789886474609375000000 * s ^ 5 * u ^ 4
      + (24522675750575566035418678730868787800428323277533 : ℝ) /
          11459633242338895797729492187500000000 * s ^ 6 * u ^ 3
      + (4025191271208662270384757620667083642197109674319 : ℝ) /
          2864908310584723949432373046875000000 * s ^ 7 * u ^ 2
      + (358556377321797508237832479825622585827613386883 : ℝ) /
          716227077646180987358093261718750000 * s ^ 8 * u
      + (384551415442722972443936415718471390218772291 : ℝ) / 5115907697472721338272094726562500 *
          s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (138628652355570905764360062999736165898759 : ℝ) / 10477378964424133300781250 * u ^ 9
      + (112238018294824962671645901997467897488835032 : ℝ) / 916770659387111663818359375 * s * u ^
          8
      + (461488608937798997155136495502954312609288359 : ℝ) / 916770659387111663818359375 * s ^ 2 *
          u ^ 7
      + (122965116293895607290409132431081374528392988 : ℝ) / 101863406598567962646484375 * s ^ 3 *
          u ^ 6
      + (341160754897259954213162667884396032670196926 : ℝ) / 183354131877422332763671875 * s ^ 4 *
          u ^ 5
      + (350509819638998634965031710529488944238246864 : ℝ) / 183354131877422332763671875 * s ^ 5 *
          u ^ 4
      + (133354077521666317986935077751267390708664308 : ℝ) / 101863406598567962646484375 * s ^ 6 *
          u ^ 3
      + (528289079460839274884134121534158360592323184 : ℝ) / 916770659387111663818359375 * s ^ 7 *
          u ^ 2
      + (135625686119519111666461237314461804573826752 : ℝ) / 916770659387111663818359375 * s ^ 8 *
          u
      + (442072334971694793917823007310785705884416 : ℝ) / 26193447411060333251953125 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_3 {v : ℝ} (h0 : (1 : ℝ) / 8 ≤ v) (h1 : v ≤ (1 : ℝ) / 4) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (1 : ℝ) / 8 + s := ⟨v - (1 : ℝ) / 8, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 8 - u := ⟨(1 : ℝ) / 8 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (384551415442722972443936415718471390218772291 : ℝ) /
          1341104507446289062500000000000000000000 * u ^ 9
      + (123556051000245586680683687465484926883476485721 : ℝ) /
          23469328880310058593750000000000000000000 * s * u ^ 8
      + (85538369751549312993116929655906142903995303119 : ℝ) /
          2235174179077148437500000000000000000000 * s ^ 2 * u ^ 7
      + (209131243489689063584741715346298921954373795251 : ℝ) /
          1466833055019378662109375000000000000000 * s ^ 3 * u ^ 6
      + (2914701322698066186566291541377685435396894747031 : ℝ) /
          9387731552124023437500000000000000000000 * s ^ 4 * u ^ 5
      + (658475187123054106773493829071801014857749814171 : ℝ) /
          1564621925354003906250000000000000000000 * s ^ 5 * u ^ 4
      + (16962970393064330561137225889869077759794722382357 : ℝ) /
          46938657760620117187500000000000000000000 * s ^ 6 * u ^ 3
      + (2250815807595641065471461460893499941231384947281 : ℝ) /
          11734664440155029296875000000000000000000 * s ^ 7 * u ^ 2
      + (225160512245636955087850850605949680909890923791 : ℝ) /
          3911554813385009765625000000000000000000 * s ^ 8 * u
      + (34854908806781778649034682611322438591219937 : ℝ) / 4656612873077392578125000000000000000
          * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1726845058483182788741496122307756663611 : ℝ) / 26822090148925781250000000000 * u ^ 9
      + (300314810746763386239699779798125524360641 : ℝ) / 469386577606201171875000000000 * s * u ^
          8
      + (294181442647029748230804125226733842458331 : ℝ) / 104308128356933593750000000000 * s ^ 2 *
          u ^ 7
      + (212353248661440292156859616774824095375771 : ℝ) / 29336661100387573242187500000 * s ^ 3 *
          u ^ 6
      + (2238311682635028158448504623592296821503151 : ℝ) / 187754631042480468750000000000 * s ^ 4
          * u ^ 5
      + (408890151775292587280648432788683013483091 : ℝ) / 31292438507080078125000000000 * s ^ 5 *
          u ^ 4
      + (8948493169575319818325349062620900971307997 : ℝ) / 938773155212402343750000000000 * s ^ 6
          * u ^ 3
      + (1047441248700883912724779888857232290833401 : ℝ) / 234693288803100585937500000000 * s ^ 7
          * u ^ 2
      + (95212521897343178682170275675135897595111 : ℝ) / 78231096267700195312500000000 * s ^ 8 * u
      + (13717388855811529046282319374104687177 : ℝ) / 93132257461547851562500000 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_4 {v : ℝ} (h0 : (1 : ℝ) / 4 ≤ v) (h1 : v ≤ (1 : ℝ) / 2) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (1 : ℝ) / 4 + s := ⟨v - (1 : ℝ) / 4, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 4 - u := ⟨(1 : ℝ) / 4 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (34854908806781778649034682611322438591219937 : ℝ) / 2384185791015625000000000000000000000000
          * u ^ 9
      + (170094153623268414792202450206446772714543161789 : ℝ) /
          1001358032226562500000000000000000000000000 * s * u ^ 8
      + (251924270478601468029958050740489518743025046249 : ℝ) /
          300407409667968750000000000000000000000000 * s ^ 2 * u ^ 7
      + (6954122067215209352022344214283867317403296583609 : ℝ) /
          3004074096679687500000000000000000000000000 * s ^ 3 * u ^ 6
      + (989510581042256684970081726423122066955543230983 : ℝ) /
          250339508056640625000000000000000000000000 * s ^ 4 * u ^ 5
      + (522023009463832905598145674001010358885884480577 : ℝ) /
          120162963867187500000000000000000000000000 * s ^ 5 * u ^ 4
      + (4628451409506056222597311256415936622489479436621 : ℝ) /
          1502037048339843750000000000000000000000000 * s ^ 6 * u ^ 3
      + (272925969239917196242706103853657386628754264089 : ℝ) /
          200271606445312500000000000000000000000000 * s ^ 7 * u ^ 2
      + (256443539557332714864915457264456854778558390811 : ℝ) /
          751018524169921875000000000000000000000000 * s ^ 8 * u
      + (495957949212906016771228056895645180756905119 : ℝ) /
          13411045074462890625000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (13717388855811529046282319374104687177 : ℝ) / 47683715820312500000000000000 * u ^ 9
      + (60342667727559560702671226027211254992069 : ℝ) / 20027160644531250000000000000000 * s * u
          ^ 8
      + (83956774728955757818759399038917744795729 : ℝ) / 6008148193359375000000000000000 * s ^ 2 *
          u ^ 7
      + (2263280506945851757374736287971599113760289 : ℝ) / 60081481933593750000000000000000 * s ^
          3 * u ^ 6
      + (325742480948913789752942774685317400242143 : ℝ) / 5006790161132812500000000000000 * s ^ 4
          * u ^ 5
      + (179441709087073398521590523265582770480617 : ℝ) / 2403259277343750000000000000000 * s ^ 5
          * u ^ 4
      + (1710766122770661793686104358667355681779541 : ℝ) / 30040740966796875000000000000000 * s ^
          6 * u ^ 3
      + (37168662863234679273494910123520876430123 : ℝ) / 1335144042968750000000000000000 * s ^ 7 *
          u ^ 2
      + (118895654556632723015724518152013333912531 : ℝ) / 15020370483398437500000000000000 * s ^ 8
          * u
      + (267567974267339241554403663910184266999 : ℝ) / 268220901489257812500000000000 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_5 {v : ℝ} (h0 : (1 : ℝ) / 2 ≤ v) (h1 : v ≤ (3 : ℝ) / 4) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (1 : ℝ) / 2 + s := ⟨v - (1 : ℝ) / 2, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 4 - u := ⟨(1 : ℝ) / 4 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (495957949212906016771228056895645180756905119 : ℝ) /
          13411045074462890625000000000000000000000 * u ^ 9
      + (243482073249276550040482424086353487424401969141 : ℝ) /
          751018524169921875000000000000000000000000 * s * u ^ 8
      + (735824523348192133851746899221110608819661693579 : ℝ) /
          600814819335937500000000000000000000000000 * s ^ 2 * u ^ 7
      + (978300397350719924853868923793398096905086406869 : ℝ) /
          375509262084960937500000000000000000000000 * s ^ 3 * u ^ 6
      + (2054862860273373240623522795781487345675916642569 : ℝ) /
          600814819335937500000000000000000000000000 * s ^ 4 * u ^ 5
      + (4286409459123981223999488172091555632972934917723 : ℝ) /
          1502037048339843750000000000000000000000000 * s ^ 5 * u ^ 4
      + (4514980210359565389233180711771523359554790304529 : ℝ) /
          3004074096679687500000000000000000000000000 * s ^ 6 * u ^ 3
      + (14460906284664657479238521672798049915797553667 : ℝ) /
          30040740966796875000000000000000000000000 * s ^ 7 * u ^ 2
      + (263080027814615733713878677205604582311633644427 : ℝ) /
          3004074096679687500000000000000000000000000 * s ^ 8 * u
      + (111194107907657286770305436165963106523514489 : ℝ) /
          14305114746093750000000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (267567974267339241554403663910184266999 : ℝ) / 268220901489257812500000000000 * u ^ 9
      + (150812863504845232471114375069452407222461 : ℝ) / 15020370483398437500000000000000 * s * u
          ^ 8
      + (538788103037672173975949275383297957054659 : ℝ) / 12016296386718750000000000000000 * s ^ 2
          * u ^ 7
      + (291914339476629408191094802060570189059583 : ℝ) / 2503395080566406250000000000000 * s ^ 3
          * u ^ 6
      + (2338720905952864796461901275068140692478449 : ℝ) / 12016296386718750000000000000000 * s ^
          4 * u ^ 5
      + (6495517307014288381413734520932906576033683 : ℝ) / 30040740966796875000000000000000 * s ^
          5 * u ^ 4
      + (3202193557331547473365981725960776099453203 : ℝ) / 20027160644531250000000000000000 * s ^
          6 * u ^ 3
      + (45597956425542866633600216793244643560507 : ℝ) / 600814819335937500000000000000 * s ^ 7 *
          u ^ 2
      + (1260640949524656350952695564847903389846467 : ℝ) / 60081481933593750000000000000000 * s ^
          8 * u
      + (2209657637866105133878529568307636246307 : ℝ) / 858306884765625000000000000000 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_6 {v : ℝ} (h0 : (3 : ℝ) / 4 ≤ v) (h1 : v ≤ (1 : ℝ)) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) / 4 + s := ⟨v - (3 : ℝ) / 4, by linarith, by
      ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) / 4 - u := ⟨(1 : ℝ) / 4 - s, by linarith, by
      ring⟩
  have h0 : (0 : ℝ) ≤
      (111194107907657286770305436165963106523514489 : ℝ) /
          14305114746093750000000000000000000000000 * u ^ 9
      + (157233700076328810277875871501735960347251123993 : ℝ) /
          3004074096679687500000000000000000000000000 * s * u ^ 8
      + (49943333880014196702985810137404667988724600269 : ℝ) /
          250339508056640625000000000000000000000000 * s ^ 2 * u ^ 7
      + (652345993620863071590613644952915632085727113709 : ℝ) /
          1001358032226562500000000000000000000000000 * s ^ 3 * u ^ 6
      + (2539977123977120413031625960769869073085529171821 : ℝ) /
          1502037048339843750000000000000000000000000 * s ^ 4 * u ^ 5
      + (597405475023413362411254269009654757778913727581 : ℝ) /
          200271606445312500000000000000000000000000 * s ^ 5 * u ^ 4
      + (69811486118868471602991866535704837363019460317 : ℝ) /
          20861625671386718750000000000000000000000 * s ^ 6 * u ^ 3
      + (6859823022585500324306206390347090868578372026993 : ℝ) /
          3004074096679687500000000000000000000000000 * s ^ 7 * u ^ 2
      + (36115856105752004087510550873902686252092463411 : ℝ) /
          41723251342773437500000000000000000000000 * s ^ 8 * u
      + (1669221719455585390416697571464945686367622361 : ℝ) /
          11920928955078125000000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (2209657637866105133878529568307636246307 : ℝ) / 858306884765625000000000000000 * u ^ 9
      + (1523527674186636117734251691219718280500353 : ℝ) / 60081481933593750000000000000000 * s *
          u ^ 8
      + (185080262218059022155901963619416207813383 : ℝ) / 1668930053710937500000000000000 * s ^ 2
          * u ^ 7
      + (16981067262225445057886485962886202049827167 : ℝ) / 60081481933593750000000000000000 * s ^
          3 * u ^ 6
      + (13897320496635829355012213799122893953818741 : ℝ) / 30040740966796875000000000000000 * s ^
          4 * u ^ 5
      + (2020039296650504273316779754048213825369701 : ℝ) / 4005432128906250000000000000000 * s ^ 5
          * u ^ 4
      + (1375057844707114486942980801248430761076413 : ℝ) / 3755092620849609375000000000000 * s ^ 6
          * u ^ 3
      + (10259881417061787391463046621043315170963353 : ℝ) / 60081481933593750000000000000000 * s ^
          7 * u ^ 2
      + (116185570646224739356138453365587797211393 : ℝ) / 2503395080566406250000000000000 * s ^ 8
          * u
      + (1335396330747276327339567850011358550081 : ℝ) / 238418579101562500000000000000 * s ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_7 {v : ℝ} (h0 : (1 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (1 : ℝ) + s := ⟨v - (1 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (1669221719455585390416697571464945686367622361 : ℝ) /
          3125000000000000000000000000000000000000000000 * u ^ 9
      + (236877992782493365281175328020236401189061336427 : ℝ) /
          21875000000000000000000000000000000000000000000 * s * u ^ 8
      + (80671866066553219472416032797370747702372238183 : ℝ) /
          878906250000000000000000000000000000000000000 * s ^ 2 * u ^ 7
      + (10435072354258227072461164203711870092912160386969 : ℝ) /
          24609375000000000000000000000000000000000000000 * s ^ 3 * u ^ 6
      + (2586694014065018998428476544597210537635535749103 : ℝ) /
          2187500000000000000000000000000000000000000000 * s ^ 4 * u ^ 5
      + (204613273377916736068758993950749589056203866183699 : ℝ) /
          98437500000000000000000000000000000000000000000 * s ^ 5 * u ^ 4
      + (57036696881766589523898397546684604385503190732751 : ℝ) /
          24609375000000000000000000000000000000000000000 * s ^ 6 * u ^ 3
      + (2172325637606637700400527464678579376452433543653 : ℝ) /
          1367187500000000000000000000000000000000000000 * s ^ 7 * u ^ 2
      + (120144292934011608600201037690581154423770128806907 : ℝ) /
          196875000000000000000000000000000000000000000000 * s ^ 8 * u
      + (564713437257719381053563313552245150943126167797 : ℝ) /
          5625000000000000000000000000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1335396330747276327339567850011358550081 : ℝ) / 62500000000000000000000000000000000 * u ^ 9
      + (332464967386378214486783991336031452135401 : ℝ) / 1312500000000000000000000000000000000 *
          s * u ^ 8
      + (163073431288811485753524010901656410953401 : ℝ) / 123046875000000000000000000000000000 * s
          ^ 2 * u ^ 7
      + (1976959509547074437427694758388067103310849 : ℝ) / 492187500000000000000000000000000000 *
          s ^ 3 * u ^ 6
      + (340040340197409243517608277104461793182663 : ℝ) / 43750000000000000000000000000000000 * s
          ^ 4 * u ^ 5
      + (19606391548246802517699262945974247012407179 : ℝ) / 1968750000000000000000000000000000000
          * s ^ 5 * u ^ 4
      + (4159118995452483824464037398525886626063271 : ℝ) / 492187500000000000000000000000000000 *
          s ^ 6 * u ^ 3
      + (375626910371688338232555011206043827429639 : ℝ) / 82031250000000000000000000000000000 * s
          ^ 7 * u ^ 2
      + (5661879132556365443680013163709597033498547 : ℝ) / 3937500000000000000000000000000000000 *
          s ^ 8 * u
      + (22428419136515957007689769822021235522237 : ℝ) / 112500000000000000000000000000000000 * s
          ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_8 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (564713437257719381053563313552245150943126167797 : ℝ) /
          2880000000000000000000000000000000000000000000000 * u ^ 9
      + (293365612340521597895215255925709358793713970954351 : ℝ) /
          100800000000000000000000000000000000000000000000000 * s * u ^ 8
      + (157348657077616990314038498849118860015890523435881 : ℝ) /
          8400000000000000000000000000000000000000000000000 * s ^ 2 * u ^ 7
      + (1725082830708185407011453900872149927295410554543839 : ℝ) /
          25200000000000000000000000000000000000000000000000 * s ^ 3 * u ^ 6
      + (1573435324308606673820776900509226722672980217666901 : ℝ) /
          10080000000000000000000000000000000000000000000000 * s ^ 4 * u ^ 5
      + (771183378709088566173784856973712021268586862898831 : ℝ) /
          3360000000000000000000000000000000000000000000000 * s ^ 5 * u ^ 4
      + (5461528311223705456835811098605248052641604435431799 : ℝ) /
          25200000000000000000000000000000000000000000000000 * s ^ 6 * u ^ 3
      + (3179217007317622507106035389043402250223941521999043 : ℝ) /
          25200000000000000000000000000000000000000000000000 * s ^ 7 * u ^ 2
      + (1375575646428393985236738881903559816743789326847437 : ℝ) /
          33600000000000000000000000000000000000000000000000 * s ^ 8 * u
      + (362261260575352723709770554024390527665114559969 : ℝ) /
          64000000000000000000000000000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (22428419136515957007689769822021235522237 : ℝ) / 57600000000000000000000000000000000000 * u
          ^ 9
      + (9871097818894848484906806154390873501516871 : ℝ) /
          2016000000000000000000000000000000000000 * s * u ^ 8
      + (4557370119729131009267660006268380673394001 : ℝ) / 168000000000000000000000000000000000000
          * s ^ 2 * u ^ 7
      + (43781228789479224660912676409880184750040119 : ℝ) /
          504000000000000000000000000000000000000 * s ^ 3 * u ^ 6
      + (35698187325487863359526444888065703253755421 : ℝ) /
          201600000000000000000000000000000000000 * s ^ 4 * u ^ 5
      + (15998923219833643650989041462450215468590951 : ℝ) / 67200000000000000000000000000000000000
          * s ^ 5 * u ^ 4
      + (106283817042783325335365988953574227920667279 : ℝ) /
          504000000000000000000000000000000000000 * s ^ 6 * u ^ 3
      + (59703799554111257409268091912011354871401403 : ℝ) /
          504000000000000000000000000000000000000 * s ^ 7 * u ^ 2
      + (8556826648381453017929840443967950413871559 : ℝ) / 224000000000000000000000000000000000000
          * s ^ 8 * u
      + (6871477077068188196366290409011627443849 : ℝ) / 1280000000000000000000000000000000000 * s
          ^ 9
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_9 {v : ℝ} (h0 : (4 : ℝ) ≤ v) (h1 : v ≤ (8 : ℝ)) :
    0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (4 : ℝ) - u := ⟨(4 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (362261260575352723709770554024390527665114559969 : ℝ) /
          32768000000000000000000000000000000000000000000000 * u ^ 9
      + (2383902075798836888112519839488616096165420233865701 : ℝ) /
          17203200000000000000000000000000000000000000000000000 * s * u ^ 8
      + (1882325015149786057435104047461415432999268061906723 : ℝ) /
          2580480000000000000000000000000000000000000000000000 * s ^ 2 * u ^ 7
      + (26902770000262086613651035538889544836664816732450259 : ℝ) /
          12902400000000000000000000000000000000000000000000000 * s ^ 3 * u ^ 6
      + (30368033383514497613911116754379492748566777873595379 : ℝ) /
          8601600000000000000000000000000000000000000000000000 * s ^ 4 * u ^ 5
      + (19734793775520066589686058246233242450852571090960277 : ℝ) /
          5160960000000000000000000000000000000000000000000000 * s ^ 5 * u ^ 4
      + (43682123569489488711868912051143198174872452372385507 : ℝ) /
          12902400000000000000000000000000000000000000000000000 * s ^ 6 * u ^ 3
      + (2895709233971778909086398272546799641030701889767729 : ℝ) /
          860160000000000000000000000000000000000000000000000 * s ^ 7 * u ^ 2
      + (13445174202521145881046628912022961344059771387453313 : ℝ) /
          4915200000000000000000000000000000000000000000000000 * s ^ 8 * u
      + (14638685186683816361840080044380703023623249035382171 : ℝ) /
          14745600000000000000000000000000000000000000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      (200479667619413620141566732656123731605745129 : ℝ) /
          1032192000000000000000000000000000000000000 * s ^ 8 * u
      + (20804098666553643230055440624123752920408583 : ℝ) /
          147456000000000000000000000000000000000000 * s ^ 9
    := by positivity
  have hm : (0 : ℝ) ≤
      (6871477077068188196366290409011627443849 : ℝ) / 655360000000000000000000000000000000000 * u
          ^ 9
      + (15354075892384283191971041294644038844443407 : ℝ) /
          114688000000000000000000000000000000000000 * s * u ^ 8
      + (38261321659644442570415819725833029187302683 : ℝ) /
          51609600000000000000000000000000000000000 * s ^ 2 * u ^ 7
      + (597808023687330061423159238028312814545284939 : ℝ) /
          258048000000000000000000000000000000000000 * s ^ 3 * u ^ 6
      + (762819169939751397005369924790816929097892459 : ℝ) /
          172032000000000000000000000000000000000000 * s ^ 4 * u ^ 5
      + (540010324260948284074594847967339242556404317 : ℝ) /
          103219200000000000000000000000000000000000 * s ^ 5 * u ^ 4
      + (912092314990816179822227865803703988917949147 : ℝ) /
          258048000000000000000000000000000000000000 * s ^ 6 * u ^ 3
      + (2420684052345892086764811576535414125526687 : ℝ) /
          2457600000000000000000000000000000000000 * s ^ 7 * u ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_scP; ring

private theorem st7F_scP_nonneg_10 {v : ℝ} (h0 : (8 : ℝ) ≤ v) : 0 ≤ st7F_scP v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (8 : ℝ) + s := ⟨v - (8 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (14638685186683816361840080044380703023623249035382171 : ℝ) /
          56250000000000000000000000000000000000000000000
      + (76177203393825758011184028052797869317024939296733 : ℝ) /
          187500000000000000000000000000000000000000000 * s
      + (3086188385614704837228314206789785547256207158537303 : ℝ) /
          10937500000000000000000000000000000000000000000 * s ^ 2
      + (4351130047088235110277860209618988738202244373101 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 3
      + (208870961304437021335140343050178398101811 : ℝ) / 7812500000000000000000000000000000000 *
          s ^ 4
      + (2598123126741885090819119742693999583 : ℝ) / 625000000000000000000000000000000 * s ^ 5
      + (3261875467776627927764887860523 : ℝ) / 7812500000000000000000000000 * s ^ 6
      + (410176855895528347265372921 : ℝ) / 15625000000000000000000000 * s ^ 7
      + (1287428115824568362219 : ℝ) / 1367187500000000000000 * s ^ 8
      + (8059508576549503 : ℝ) / 546875000000000000 * s ^ 9
    := by positivity
  have hp : (0 : ℝ) ≤
      (20804098666553643230055440624123752920408583 : ℝ) / 562500000000000000000000000000000000
      + (2775446370933664758379815066659181755949989 : ℝ) / 39375000000000000000000000000000000 * s
      + (40970440953608350881253379904458155474621771 : ℝ) / 984375000000000000000000000000000000 *
          s ^ 2
      + (1641113264925157728910987500423958676491 : ℝ) / 131250000000000000000000000000000 * s ^ 3
      + (525956243650597068150819335078909 : ℝ) / 234375000000000000000000000 * s ^ 4
      + (4806177581365379516334850577 : ℝ) / 18750000000000000000000 * s ^ 5
      + (1475858254747881579479 : ℝ) / 78125000000000000 * s ^ 6
      + (2863340711837224993 : ℝ) / 3281250000000000 * s ^ 7
      + (943992222661 : ℝ) / 41015625000 * s ^ 8 + (4339057 : ℝ) / 16406250 * s ^ 9
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_scP; ring

theorem st7F_scP_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_scP v := by
  rcases le_total v ((1 : ℝ) / 16) with h0 | h0
  · exact st7F_scP_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ) / 32) with h1 | h1
  · exact st7F_scP_nonneg_1 h0 h1
  rcases le_total v ((1 : ℝ) / 8) with h2 | h2
  · exact st7F_scP_nonneg_2 h1 h2
  rcases le_total v ((1 : ℝ) / 4) with h3 | h3
  · exact st7F_scP_nonneg_3 h2 h3
  rcases le_total v ((1 : ℝ) / 2) with h4 | h4
  · exact st7F_scP_nonneg_4 h3 h4
  rcases le_total v ((3 : ℝ) / 4) with h5 | h5
  · exact st7F_scP_nonneg_5 h4 h5
  rcases le_total v ((1 : ℝ)) with h6 | h6
  · exact st7F_scP_nonneg_6 h5 h6
  rcases le_total v ((2 : ℝ)) with h7 | h7
  · exact st7F_scP_nonneg_7 h6 h7
  rcases le_total v ((4 : ℝ)) with h8 | h8
  · exact st7F_scP_nonneg_8 h7 h8
  rcases le_total v ((8 : ℝ)) with h9 | h9
  · exact st7F_scP_nonneg_9 h8 h9
  exact st7F_scP_nonneg_10 h9

/-- Condition polynomial: spin-2 pair, `Δ = 3 + v`, exact `b_2`, denominator cleared. -/
def st7F_s2P (v : ℝ) : ℝ :=
  (
    (1707916703822549068907409930365642856999 : ℝ) / 3125000000000000000000000000000000
    + (82585846558194376213218900563589619774893 : ℝ) / 54687500000000000000000000000000000 * v
    + (645873745071188883425323192362408302055399 : ℝ) / 437500000000000000000000000000000000 * v ^
        2
    + (862022303959440460914412743997393308025181 : ℝ) / 1312500000000000000000000000000000000 * v
        ^ 3
    + (5649048035393752220172694743013921481 : ℝ) / 49218750000000000000000000000000 * v ^ 4
    - (4104740481796820701273132072951 : ℝ) / 312500000000000000000000000 * v ^ 5
    - (8109061458608484331290127 : ℝ) / 781250000000000000000 * v ^ 6
    - (4875703633803070648551 : ℝ) / 2187500000000000000 * v ^ 7
    - (34336203966332193 : ℝ) / 136718750000000 * v ^ 8 - (814853640779 : ℝ) / 54687500000 * v ^ 9
    - (982428 : ℝ) / 2734375 * v ^ 10
  ) + (
    (-602956941920677137064686570205966532333 : ℝ) / 1562500000000000000000000000000000
    - (349889214393176412449547542711715036475867 : ℝ) / 328125000000000000000000000000000000 * v
    - (57007447125015772507058889083522559495351 : ℝ) / 54687500000000000000000000000000000 * v ^ 2
    - (456556251942829851517383485003980380091979 : ℝ) / 984375000000000000000000000000000000 * v ^
        3
    - (3549106836891490930220618999677694503 : ℝ) / 43750000000000000000000000000000 * v ^ 4
    + (721428593508232010230731957553 : ℝ) / 78125000000000000000000000 * v ^ 5
    + (137362165326290860816050577 : ℝ) / 18750000000000000000000 * v ^ 6
    + (2588061440102609543309 : ℝ) / 1640625000000000000 * v ^ 7
    + (195438479243048331 : ℝ) / 1093750000000000 * v ^ 8
    + (439576846411 : ℝ) / 41015625000 * v ^ 9 + (4339057 : ℝ) / 16406250 * v ^ 10
  ) * Real.sqrt 2

private theorem st7F_s2P_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_s2P v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (62423355794148053181751711684876423889630878373 : ℝ) /
          80000000000000000000000000000000000000000000000 * u ^ 10
      + (100394874776489109103368846470519822854636873837477 : ℝ) /
          8400000000000000000000000000000000000000000000000 * s * u ^ 9
      + (5639262239044931475071108927933505192988760909397 : ℝ) /
          70000000000000000000000000000000000000000000000 * s ^ 2 * u ^ 8
      + (198194212953435108248800380752949968810280887907131 : ℝ) /
          630000000000000000000000000000000000000000000000 * s ^ 3 * u ^ 7
      + (1102247155045752201831894766123217275244699215315843 : ℝ) /
          1400000000000000000000000000000000000000000000000 * s ^ 4 * u ^ 6
      + (5532199874479851561442440269679416668087506893374493 : ℝ) /
          4200000000000000000000000000000000000000000000000 * s ^ 5 * u ^ 5
      + (4688954572966232269691620913157629528778317815666067 : ℝ) /
          3150000000000000000000000000000000000000000000000 * s ^ 6 * u ^ 4
      + (4197258468783526888339978016718126807093334207063 : ℝ) /
          3750000000000000000000000000000000000000000000 * s ^ 7 * u ^ 3
      + (898609796199108146145000251411440922253232565225957 : ℝ) /
          1680000000000000000000000000000000000000000000000 * s ^ 8 * u ^ 2
      + (3700703876444616186955897632000731048409962374908779 : ℝ) /
          25200000000000000000000000000000000000000000000000 * s ^ 9 * u
      + (888441423610753970379256789811989008227284148697 : ℝ) /
          50000000000000000000000000000000000000000000000 * s ^ 10
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (602956941920677137064686570205966532333 : ℝ) / 1600000000000000000000000000000000000 * u ^ 10
      + (982994003409887406367468441427979895425517 : ℝ) / 168000000000000000000000000000000000000
          * s * u ^ 9
      + (55683865380116470456343988313590815895837 : ℝ) / 1400000000000000000000000000000000000 * s
          ^ 2 * u ^ 8
      + (1970604433471012755342469524068029437915251 : ℝ) / 12600000000000000000000000000000000000
          * s ^ 3 * u ^ 7
      + (99471802361094425725578403289360525465087827 : ℝ) /
          252000000000000000000000000000000000000 * s ^ 4 * u ^ 6
      + (56181029839484181763198412862950494043010853 : ℝ) / 84000000000000000000000000000000000000
          * s ^ 5 * u ^ 5
      + (48543123346913995181511525583967928025120907 : ℝ) / 63000000000000000000000000000000000000
          * s ^ 6 * u ^ 4
      + (937839601142856828531305277203279092126283 : ℝ) / 1575000000000000000000000000000000000 *
          s ^ 7 * u ^ 3
      + (1414972383517133859922313987986693510403371 : ℝ) / 4800000000000000000000000000000000000 *
          s ^ 8 * u ^ 2
      + (42384930129001744057201478014529534402173859 : ℝ) /
          504000000000000000000000000000000000000 * s ^ 9 * u
      + (93857015080595381101064966655572472140233 : ℝ) / 9000000000000000000000000000000000000 * s
          ^ 10
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_s2P; ring

private theorem st7F_s2P_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) : 0 ≤ st7F_s2P v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (888441423610753970379256789811989008227284148697 : ℝ) /
          48828125000000000000000000000000000000000000
      + (777040898553583823755556588651693553055549734524101 : ℝ) /
          49218750000000000000000000000000000000000000000 * s
      + (840269641867126452535075719012877876832373949631 : ℝ) /
          256347656250000000000000000000000000000000000 * s ^ 2
      + (67598189152393744494364932572295152313354276696977 : ℝ) /
          98437500000000000000000000000000000000000000000 * s ^ 3
      + (66222726490634236523634186587072866841697413101 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 4
      + (9347359556812374590479139153840113258061 : ℝ) / 7812500000000000000000000000000000000 * s
          ^ 5
      + (253193375233573131671170479494559583 : ℝ) / 625000000000000000000000000000000 * s ^ 6
      + (4264140256292056444286753165411 : ℝ) / 54687500000000000000000000000 * s ^ 7
      + (965088682211687471554650447 : ℝ) / 109375000000000000000000000 * s ^ 8
      + (753485672628163788469 : ℝ) / 1367187500000000000000 * s ^ 9
      + (8059508576549503 : ℝ) / 546875000000000000 * s ^ 10
    := by positivity
  have hp : (0 : ℝ) ≤
      (1667553378445891963842642848460746609368021 : ℝ) / 984375000000000000000000000000000000 * s
          ^ 3
      + (149542428877643422380477282227857316491 : ℝ) / 131250000000000000000000000000000 * s ^ 4
      + (26050408835028999816269260807553 : ℝ) / 78125000000000000000000000 * s ^ 5
      + (359464620662273461088496859 : ℝ) / 6250000000000000000000 * s ^ 6
      + (10227097049263129487309 : ℝ) / 1640625000000000000 * s ^ 7
      + (458504049520328331 : ℝ) / 1093750000000000 * s ^ 8
      + (218843232137 : ℝ) / 13671875000 * s ^ 9 + (4339057 : ℝ) / 16406250 * s ^ 10
    := by positivity
  have hm : (0 : ℝ) ≤
      (93857015080595381101064966655572472140233 : ℝ) / 8789062500000000000000000000000000
      + (3391666105377223119798301104197016665452207 : ℝ) / 328125000000000000000000000000000000 * s
      + (9446372685895101957586933801769892620251 : ℝ) / 5126953125000000000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_s2P; ring

theorem st7F_s2P_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_s2P v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_s2P_nonneg_0 hv h0
  exact st7F_s2P_nonneg_1 h0

/-- Condition polynomial: spin-4 pair, `Δ = 5 + v`, exact `b_2`, denominator cleared. -/
def st7F_s4P (v : ℝ) : ℝ :=
  (
    (-9677973796108635135042087975646470549003 : ℝ) / 3125000000000000000000000000000000
    - (5619480647658534535320447367664035492554071 : ℝ) / 656250000000000000000000000000000000 * v
    - (35445003086970173415025732871298827312248151 : ℝ) / 3937500000000000000000000000000000000 *
        v ^ 2
    - (21860556404757244791820517260230316848084457 : ℝ) / 3937500000000000000000000000000000000 *
        v ^ 3
    - (105761567139447315493180106740483903519 : ℝ) / 49218750000000000000000000000000 * v ^ 4
    - (166156789547157539253519341672951 : ℝ) / 312500000000000000000000000 * v ^ 5
    - (66720626736892113974045127 : ℝ) / 781250000000000000000 * v ^ 6
    - (19511206632805992056551 : ℝ) / 2187500000000000000 * v ^ 7
    - (80254925681387193 : ℝ) / 136718750000000 * v ^ 8
    - (1207824840779 : ℝ) / 54687500000 * v ^ 9 - (982428 : ℝ) / 2734375 * v ^ 10
  ) + (
    (3421864936063922957040692170837105073001 : ℝ) / 1562500000000000000000000000000000
    + (132455225950862955196651902547343975817913 : ℝ) / 21875000000000000000000000000000000 * v
    + (87036652246946720326875817693914656463289 : ℝ) / 13671875000000000000000000000000000 * v ^ 2
    + (429612660951733236961096122730392018818669 : ℝ) / 109375000000000000000000000000000000 * v ^
        3
    + (66566291612904255476381835704419105497 : ℝ) / 43750000000000000000000000000000 * v ^ 4
    + (88370694078812876765792182422659 : ℝ) / 234375000000000000000000000 * v ^ 5
    + (379445379925487618048496859 : ℝ) / 6250000000000000000000 * v ^ 6
    + (10442645953960689487309 : ℝ) / 1640625000000000000 * v ^ 7
    + (1382728202440984993 : ℝ) / 3281250000000000 * v ^ 8
    + (218843232137 : ℝ) / 13671875000 * v ^ 9 + (4339057 : ℝ) / 16406250 * v ^ 10
  ) * Real.sqrt 2

private theorem st7F_s4P_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_s4P v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (26090312563520359269776014687571576524311657237 : ℝ) /
          156250000000000000000000000000000000000000000
      + (1186607362605780092363622854865561422253456620143 : ℝ) /
          6562500000000000000000000000000000000000000000 * s
      + (13937981040255756197811671357116778156941760151437 : ℝ) /
          12304687500000000000000000000000000000000000000 * s ^ 2
      + (293736396493970306301859238130263998037943996696977 : ℝ) /
          98437500000000000000000000000000000000000000000 * s ^ 3
      + (115803444523169784543798150528818567561097413101 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 4
      + (11914730731308985047975340144407713258061 : ℝ) / 7812500000000000000000000000000000000 * s
          ^ 5
      + (285178857412501768732963439014559583 : ℝ) / 625000000000000000000000000000000 * s ^ 6
      + (4490885350497321612513993165411 : ℝ) / 54687500000000000000000000000 * s ^ 7
      + (978492020341309488074650447 : ℝ) / 109375000000000000000000000 * s ^ 8
      + (753485672628163788469 : ℝ) / 1367187500000000000000 * s ^ 9
      + (8059508576549503 : ℝ) / 546875000000000000 * s ^ 10
    := by positivity
  have hp : (0 : ℝ) ≤
      (3421864936063922957040692170837105073001 : ℝ) / 1562500000000000000000000000000000
      + (132455225950862955196651902547343975817913 : ℝ) / 21875000000000000000000000000000000 * s
      + (87036652246946720326875817693914656463289 : ℝ) / 13671875000000000000000000000000000 * s ^
          2
      + (429612660951733236961096122730392018818669 : ℝ) / 109375000000000000000000000000000000 * s
          ^ 3
      + (66566291612904255476381835704419105497 : ℝ) / 43750000000000000000000000000000 * s ^ 4
      + (88370694078812876765792182422659 : ℝ) / 234375000000000000000000000 * s ^ 5
      + (379445379925487618048496859 : ℝ) / 6250000000000000000000 * s ^ 6
      + (10442645953960689487309 : ℝ) / 1640625000000000000 * s ^ 7
      + (1382728202440984993 : ℝ) / 3281250000000000 * s ^ 8
      + (218843232137 : ℝ) / 13671875000 * s ^ 9 + (4339057 : ℝ) / 16406250 * s ^ 10
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_s4P; ring

theorem st7F_s4P_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_s4P v := by
  exact st7F_s4P_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` pair, `Δ = 7 + v` (relaxed in `ℓ`), cubic Bernstein
coefficient `B0`. -/
def st7F_r6P0 (v : ℝ) : ℝ :=
  (
    (-213017074955821679713790556070878029669003 : ℝ) / 281250000000000000000000000000000000
    - (22848820937549980859481425443238582923 : ℝ) / 49218750000000000000000000000000 * v
    - (193991699446578386944049511369227 : ℝ) / 1406250000000000000000000000 * v ^ 2
    - (174361879822743194835902381 : ℝ) / 7031250000000000000000 * v ^ 3
    - (1298896273222907368687 : ℝ) / 468750000000000000 * v ^ 4
    - (3701231987747783 : ℝ) / 19531250000000 * v ^ 5 - (28524961841 : ℝ) / 3906250000 * v ^ 6
    - (327476 : ℝ) / 2734375 * v ^ 7
  ) + (
    (75315371247488438600213669988454829743001 : ℝ) / 140625000000000000000000000000000000
    + (64780765639361139492230399047147931269 : ℝ) / 196875000000000000000000000000000 * v
    + (68944604447874147082819853618909 : ℝ) / 703125000000000000000000000 * v ^ 2
    + (497513233242636512732702143 : ℝ) / 28125000000000000000000 * v ^ 3
    + (1397429759624960093687 : ℝ) / 703125000000000000 * v ^ 4
    + (32113424697502547 : ℝ) / 234375000000000 * v ^ 5 + (10444556447 : ℝ) / 1953125000 * v ^ 6
    + (245607 : ℝ) / 2734375 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_r6P0_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_r6P0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (348199521885581130191244210524670817977578447237 : ℝ) /
          14062500000000000000000000000000000000000000000
      + (21855359769708433432394380031939777630840474753 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (50654493912945104739525292674573328285433 : ℝ) / 70312500000000000000000000000000000000 *
          s ^ 2
      + (614244261931290989913903724816315891 : ℝ) / 2812500000000000000000000000000000 * s ^ 3
      + (310218985407850624796457975091 : ℝ) / 7812500000000000000000000000 * s ^ 4
      + (33348562946080687833945213 : ℝ) / 7812500000000000000000000 * s ^ 5
      + (50835245978642009939 : ℝ) / 195312500000000000000 * s ^ 6
      + (1986475041300859 : ℝ) / 273437500000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (75315371247488438600213669988454829743001 : ℝ) / 140625000000000000000000000000000000
      + (64780765639361139492230399047147931269 : ℝ) / 196875000000000000000000000000000 * s
      + (68944604447874147082819853618909 : ℝ) / 703125000000000000000000000 * s ^ 2
      + (497513233242636512732702143 : ℝ) / 28125000000000000000000 * s ^ 3
      + (1397429759624960093687 : ℝ) / 703125000000000000 * s ^ 4
      + (32113424697502547 : ℝ) / 234375000000000 * s ^ 5 + (10444556447 : ℝ) / 1953125000 * s ^ 6
      + (245607 : ℝ) / 2734375 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_r6P0; ring

theorem st7F_r6P0_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_r6P0 v := by
  exact st7F_r6P0_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` pair, `Δ = 7 + v` (relaxed in `ℓ`), cubic Bernstein
coefficient `B1`. -/
def st7F_r6P1 (v : ℝ) : ℝ :=
  (
    (-213017074955821679713790556070878029669003 : ℝ) / 93750000000000000000000000000000000
    - (84337701198780540039454519600081284269 : ℝ) / 49218750000000000000000000000000 * v
    - (2711648367845894206841973794579197 : ℝ) / 4687500000000000000000000000 * v ^ 2
    - (7741282275113592184849584259 : ℝ) / 70312500000000000000000 * v ^ 3
    - (3708690573697567547911 : ℝ) / 292968750000000000 * v ^ 4
    - (2148405825024481 : ℝ) / 2441406250000 * v ^ 5 - (53098783003 : ℝ) / 1562500000 * v ^ 6
    - (7522034 : ℝ) / 13671875 * v ^ 7
  ) + (
    (75315371247488438600213669988454829743001 : ℝ) / 46875000000000000000000000000000000
    + (238946024631822672482652091179485221807 : ℝ) / 196875000000000000000000000000000 * v
    + (962743530576917002678595865676399 : ℝ) / 2343750000000000000000000000 * v ^ 2
    + (7355960329753517450399231759 : ℝ) / 93750000000000000000000 * v ^ 3
    + (15943898863786637098519 : ℝ) / 1757812500000000000 * v ^ 4
    + (74497028006493191 : ℝ) / 117187500000000 * v ^ 5 + (58316617103 : ℝ) / 2343750000 * v ^ 6
    + (11283051 : ℝ) / 27343750 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_r6P1_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_r6P1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (348199521885581130191244210524670817977578447237 : ℝ) /
          4687500000000000000000000000000000000000000000
      + (56990391359754916000710749194471351844707860259 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (570077410290571222893299405817573942350563 : ℝ) / 234375000000000000000000000000000000000
          * s ^ 2
      + (24356748732499671330283493781989392649 : ℝ) / 28125000000000000000000000000000000 * s ^ 3
      + (9864485601243005041098521371001 : ℝ) / 58593750000000000000000000000 * s ^ 4
      + (74374258728843571175294089 : ℝ) / 3906250000000000000000000 * s ^ 5
      + (94132543803363307137 : ℝ) / 78125000000000000000 * s ^ 6
      + (91257574911239087 : ℝ) / 2734375000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (75315371247488438600213669988454829743001 : ℝ) / 46875000000000000000000000000000000
      + (238946024631822672482652091179485221807 : ℝ) / 196875000000000000000000000000000 * s
      + (962743530576917002678595865676399 : ℝ) / 2343750000000000000000000000 * s ^ 2
      + (7355960329753517450399231759 : ℝ) / 93750000000000000000000 * s ^ 3
      + (15943898863786637098519 : ℝ) / 1757812500000000000 * s ^ 4
      + (74497028006493191 : ℝ) / 117187500000000 * s ^ 5 + (58316617103 : ℝ) / 2343750000 * s ^ 6
      + (11283051 : ℝ) / 27343750 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_r6P1; ring

theorem st7F_r6P1_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_r6P1 v := by
  exact st7F_r6P1_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` pair, `Δ = 7 + v` (relaxed in `ℓ`), cubic Bernstein
coefficient `B2`. -/
def st7F_r6P2 (v : ℝ) : ℝ :=
  (
    (-213017074955821679713790556070878029669003 : ℝ) / 93750000000000000000000000000000000
    - (100128939584911137500464762870446819769 : ℝ) / 49218750000000000000000000000000 * v
    - (890118279464162333153580431366531 : ℝ) / 1171875000000000000000000000 * v ^ 2
    - (2713826213529563311928141147 : ℝ) / 17578125000000000000000 * v ^ 3
    - (348018170189880476799301 : ℝ) / 18750000000000000000 * v ^ 4
    - (206175987496065873 : ℝ) / 156250000000000 * v ^ 5
    - (1590362095443 : ℝ) / 31250000000 * v ^ 6 - (22065341 : ℝ) / 27343750 * v ^ 7
  ) + (
    (75315371247488438600213669988454829743001 : ℝ) / 46875000000000000000000000000000000
    + (283549752345561926488612985217526649807 : ℝ) / 196875000000000000000000000000000 * v
    + (947249954411503800311962208872781 : ℝ) / 1757812500000000000000000000 * v ^ 2
    + (3863934535692623931854863283 : ℝ) / 35156250000000000000000 * v ^ 3
    + (373651156259670717789301 : ℝ) / 28125000000000000000 * v ^ 4
    + (1786155488923269107 : ℝ) / 1875000000000000 * v ^ 5
    + (582165507731 : ℝ) / 15625000000 * v ^ 6 + (66196023 : ℝ) / 109375000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_r6P2_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_r6P2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (348199521885581130191244210524670817977578447237 : ℝ) /
          4687500000000000000000000000000000000000000000
      + (48414703410384531704238358293123370796894296259 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (147877109562312887253418189499771337961699 : ℝ) / 58593750000000000000000000000000000000 *
          s ^ 2
      + (3677619742721098214490003126074346071 : ℝ) / 3515625000000000000000000000000000 * s ^ 3
      + (213175916427924512301026609406779 : ℝ) / 937500000000000000000000000000 * s ^ 4
      + (1729782232803833446554623453 : ℝ) / 62500000000000000000000000 * s ^ 5
      + (2812530885569728568247 : ℝ) / 1562500000000000000000 * s ^ 6
      + (535394950155645451 : ℝ) / 10937500000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (75315371247488438600213669988454829743001 : ℝ) / 46875000000000000000000000000000000
      + (283549752345561926488612985217526649807 : ℝ) / 196875000000000000000000000000000 * s
      + (947249954411503800311962208872781 : ℝ) / 1757812500000000000000000000 * s ^ 2
      + (3863934535692623931854863283 : ℝ) / 35156250000000000000000 * s ^ 3
      + (373651156259670717789301 : ℝ) / 28125000000000000000 * s ^ 4
      + (1786155488923269107 : ℝ) / 1875000000000000 * s ^ 5
      + (582165507731 : ℝ) / 15625000000 * s ^ 6 + (66196023 : ℝ) / 109375000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_r6P2; ring

theorem st7F_r6P2_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_r6P2 v := by
  exact st7F_r6P2_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` pair, `Δ = 7 + v` (relaxed in `ℓ`), cubic Bernstein
coefficient `B3`. -/
def st7F_r6P3 (v : ℝ) : ℝ :=
  (
    (-213017074955821679713790556070878029669003 : ℝ) / 281250000000000000000000000000000000
    - (12880019774560192773497222904534706141 : ℝ) / 16406250000000000000000000000000 * v
    - (4486391244498049246757538906353051 : ℝ) / 14062500000000000000000000000 * v ^ 2
    - (1598473278915171982907334713 : ℝ) / 23437500000000000000000 * v ^ 3
    - (52469745176018466160159 : ℝ) / 6250000000000000000 * v ^ 4
    - (93180350807957603 : ℝ) / 156250000000000 * v ^ 5
    - (2812732990423 : ℝ) / 125000000000 * v ^ 6 - (112563551 : ℝ) / 328125000 * v ^ 7
  ) + (
    (75315371247488438600213669988454829743001 : ℝ) / 140625000000000000000000000000000000
    + (109384493353100393498191293085189359269 : ℝ) / 196875000000000000000000000000000 * v
    + (1590215270394005664040259774651017 : ℝ) / 7031250000000000000000000000 * v ^ 2
    + (13639007810762598730968232417 : ℝ) / 281250000000000000000000 * v ^ 3
    + (168746567037235877960477 : ℝ) / 28125000000000000000 * v ^ 4
    + (805964630541208427 : ℝ) / 1875000000000000 * v ^ 5
    + (9255385595269 : ℝ) / 562500000000 * v ^ 6 + (112563551 : ℝ) / 437500000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_r6P3_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_r6P3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (348199521885581130191244210524670817977578447237 : ℝ) /
          14062500000000000000000000000000000000000000000
      + (4426557273446016378640663043530598861008970251 : ℝ) /
          6562500000000000000000000000000000000000000 * s
      + (570838023005492025756372983290267511343029 : ℝ) / 703125000000000000000000000000000000000
          * s ^ 2
      + (3559682542292192759780288324922844943 : ℝ) / 9375000000000000000000000000000000 * s ^ 3
      + (84327680511808989591508274481683 : ℝ) / 937500000000000000000000000000 * s ^ 4
      + (721396720213734487744469733 : ℝ) / 62500000000000000000000000 * s ^ 5
      + (14393112562995183614251 : ℝ) / 18750000000000000000000 * s ^ 6
      + (2731249735818152761 : ℝ) / 131250000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (75315371247488438600213669988454829743001 : ℝ) / 140625000000000000000000000000000000
      + (109384493353100393498191293085189359269 : ℝ) / 196875000000000000000000000000000 * s
      + (1590215270394005664040259774651017 : ℝ) / 7031250000000000000000000000 * s ^ 2
      + (13639007810762598730968232417 : ℝ) / 281250000000000000000000 * s ^ 3
      + (168746567037235877960477 : ℝ) / 28125000000000000000 * s ^ 4
      + (805964630541208427 : ℝ) / 1875000000000000 * s ^ 5
      + (9255385595269 : ℝ) / 562500000000 * s ^ 6 + (112563551 : ℝ) / 437500000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_r6P3; ring

theorem st7F_r6P3_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_r6P3 v := by
  exact st7F_r6P3_nonneg_0 hv

/-- Condition polynomial: scalar tail, `1/2 < Δ ≤ 3/2`, `p = 5/2 + v`, cubic Bernstein coefficient
`B0`. -/
def st7F_t0a0 (v : ℝ) : ℝ :=
  (
    (6588689632126295658479352040648384111 : ℝ) / 187500000000000000000000000000000000
    + (415067274716895849269454974279 : ℝ) / 5625000000000000000000000000 * v
    + (486541102818871704791901658093 : ℝ) / 9375000000000000000000000000 * v ^ 2
    + (174493638237730082417 : ℝ) / 11250000000000000000 * v ^ 3
    + (211317002434605082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (11783476543 : ℝ) / 150000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (-161621080484235594787365215956279 : ℝ) / 7500000000000000000000000000000
    - (17718745719844222552891183285081859 : ℝ) / 393750000000000000000000000000000 * v
    - (7494172073213665914236519 : ℝ) / 225000000000000000000000 * v ^ 2
    - (6595961857148603221412173 : ℝ) / 562500000000000000000000 * v ^ 3
    - (578445311572381 : ℝ) / 300000000000000 * v ^ 4
    - (577044809717143 : ℝ) / 11250000000000000 * v ^ 5 + (9266329 : ℝ) / 450000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0a0_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0a0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (583014354962271840062269349238467025346933 : ℝ) /
          16000000000000000000000000000000000000000000 * u ^ 7
      + (231652266406121801119168655395443822847712709 : ℝ) /
          560000000000000000000000000000000000000000000 * s * u ^ 6
      + (9407621105888447625697018537087518407106524491 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (4370973883630335459302990012347147586228268613 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1871894772472349867440569135592903787442565243 : ℝ) /
          336000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (1318228351512533929260361384725931347157424569 : ℝ) /
          336000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2334405578621737776856580492628592103908849987 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 6 * u
      + (15367155329686003459282907344337557132122397 : ℝ) /
          80000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (161621080484235594787365215956279 : ℝ) / 960000000000000000000000000000000 * u ^ 7
      + (189666477035290052380278166868192501 : ℝ) / 100800000000000000000000000000000000 * s * u ^
          6
      + (886542788768992150574839966025559811 : ℝ) / 100800000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (50123311819894225202075796296538597 : ℝ) / 2240000000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (225362334193554284625815989456391603 : ℝ) / 6720000000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (66357969829790635788258266308633483 : ℝ) / 2240000000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (479521322971680449464641170989943227 : ℝ) / 33600000000000000000000000000000000 * s ^ 6 * u
      + (4620146408823550934339137847868837 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a0; ring

private theorem st7F_t0a0_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0a0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (15367155329686003459282907344337557132122397 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (444250992176978974868718164622427059135712709 : ℝ) /
          2625000000000000000000000000000000000000000 * s * u ^ 6
      + (6391020211473784348194304326497690780705404193 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (1983102422619060853278879697999980483971705917 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (5342947815080036937453295540151381976304831309 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (13791853977807032449990838872525709288543634601 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (50243691870791471378226457366396385162456779 : ℝ) /
          525000000000000000000000000000000000000000 * s ^ 6 * u
      + (6700281095146235023198275135891345634816263 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (4620146408823550934339137847868837 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (155796324331950551257891861992021389 : ℝ) / 52500000000000000000000000000000 * s * u ^ 6
      + (891778902548107092071030919583494851 : ℝ) / 87500000000000000000000000000000 * s ^ 2 * u ^
          5
      + (1018878960566540731086566561986882757 : ℝ) / 52500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (387217795585438236581688235550090221 : ℝ) / 17500000000000000000000000000000 * s ^ 4 * u ^
          3
      + (11893445869623898480244714407482927121 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (179973271567570935805033085681245577 : ℝ) / 31500000000000000000000000000000 * s ^ 6 * u
      + (11549775674423394657029379925173023 : ℝ) / 12500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a0; ring

private theorem st7F_t0a0_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0a0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (6700281095146235023198275135891345634816263 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (713790345203206312364631455792145987574561847 : ℝ) /
          13125000000000000000000000000000000000000000 * s * u ^ 6
      + (4030418849608583952352299261905963741780197297 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (660029160497620883968085254567957354203112657 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (15525299141696645072034495499504690612855081 : ℝ) /
          525000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (777384586116808389433848382357153013607619319 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (1006196918167061489924420928485623365872253331 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 6 * u
      + (19252143382061964680368079230581711012530387 : ℝ) /
          1875000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (11549775674423394657029379925173023 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (5687570355652160692374085951971466861 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (19022877268401222263734267267124891737 : ℝ) / 787500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (7057558688073308439743961366651794297 : ℝ) / 157500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (1568224492242796211461739638648391603 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (26085220212657506250302884931756365199 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (9622326312690951227677747127122285451 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (72279372349602071426265646607431627 : ℝ) / 37500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a0; ring

private theorem st7F_t0a0_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0a0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (19252143382061964680368079230581711012530387 : ℝ) /
          1875000000000000000000000000000000000000000
      + (911934079498023659044843359204944076484856779 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (4614854726576808391328065360185639107 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (1271355077333153755693485040368657413 : ℝ) / 28125000000000000000000000000000000 * s ^ 3
      + (5060445069939296194867678417 : ℝ) / 450000000000000000000000000 * s ^ 4
      + (521154897556161177143709703 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (18214286243037171649 : ℝ) / 225000000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (6935684189559047 : ℝ) / 1500000000000000 * s ^ 4
      + (9430590510282857 : ℝ) / 11250000000000000 * s ^ 5 + (120462277 : ℝ) / 2250000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (72279372349602071426265646607431627 : ℝ) / 37500000000000000000000000000000
      + (501370711350276635991651462085081859 : ℝ) / 393750000000000000000000000000000 * s
      + (323522203837589118885074747 : ℝ) / 1125000000000000000000000 * s ^ 2
      + (7809102722057177221412173 : ℝ) / 562500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0a0; ring

theorem st7F_t0a0_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0a0 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0a0_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0a0_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0a0_nonneg_2 h1 h2
  exact st7F_t0a0_nonneg_3 h2

/-- Condition polynomial: scalar tail, `1/2 < Δ ≤ 3/2`, `p = 5/2 + v`, cubic Bernstein coefficient
`B1`. -/
def st7F_t0a1 (v : ℝ) : ℝ :=
  (
    (18665831891690156774656319039885152333 : ℝ) / 187500000000000000000000000000000000
    + (1222306346244292117341864922837 : ℝ) / 5625000000000000000000000000 * v
    + (4342385480780637412660614922837 : ℝ) / 28125000000000000000000000000 * v ^ 2
    + (57922964449326694139 : ℝ) / 1250000000000000000 * v ^ 3
    + (210592257544855082417 : ℝ) / 37500000000000000000 * v ^ 4
    + (11783476543 : ℝ) / 50000000000 * v ^ 5 + (11783476543 : ℝ) / 750000000000 * v ^ 6
  ) + (
    (-445673004162393642334647547868837 : ℝ) / 7500000000000000000000000000000
    - (51451905558684513051097139755245577 : ℝ) / 393750000000000000000000000000000 * v
    - (7401522125827771214236519 : ℝ) / 75000000000000000000000 * v ^ 2
    - (19735606811559914964236519 : ℝ) / 562500000000000000000000 * v ^ 3
    - (580598441572381 : ℝ) / 100000000000000 * v ^ 4
    - (583504199717143 : ℝ) / 3750000000000000 * v ^ 5 + (9266329 : ℝ) / 150000000 * v ^ 6
    + (9266329 : ℝ) / 2625000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0a1_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0a1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (5817823439725549501615363641104327128122397 : ℝ) /
          48000000000000000000000000000000000000000000 * u ^ 7
      + (2278530848447019552255954466596922230329414381 : ℝ) /
          1680000000000000000000000000000000000000000000 * s * u ^ 6
      + (30521214037360390636480551153547592866419573473 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (4694631134178119725118326624405450349328268613 : ℝ) /
          336000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (18032431834069199188252028765921604783883087187 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (12699180974436786001182163373068601987116821121 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (7524778122362759100131310686994641482426549961 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 6 * u
      + (448967910943998604878437227891423387867304719 : ℝ) /
          720000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (445673004162393642334647547868837 : ℝ) / 960000000000000000000000000000000 * u ^ 7
      + (533377280294097379320354506704577503 : ℝ) / 100800000000000000000000000000000000 * s * u ^
          6
      + (842806212290424228524054331725559811 : ℝ) / 33600000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (1300064213306234084246955225306542119 : ℝ) / 20160000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (1963990123327045157208946990007524427 : ℝ) / 20160000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (581872182494673211929983885677701347 : ℝ) / 6720000000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (4225085243864062205649762343009489043 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (13620845262359460796935069243606511 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a1; ring

private theorem st7F_t0a1_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0a1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (448967910943998604878437227891423387867304719 : ℝ) /
          5625000000000000000000000000000000000000000 * u ^ 7
      + (1447464951389317253891211347968510452307138127 : ℝ) /
          2625000000000000000000000000000000000000000 * s * u ^ 6
      + (62785608110876273213248123066996378008248637737 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (19616600131251157246627088585486825886845353253 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1976017541557022384324291897035603184868277103 : ℝ) /
          875000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (46504943755811885559574846668719819681730903803 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (172409466690897323986853210171653757387370337 : ℝ) /
          525000000000000000000000000000000000000000 * s ^ 6 * u
      + (70483844999158026974816665525281473613346367 : ℝ) /
          1875000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (13620845262359460796935069243606511 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (1379529303823750442869533426628192501 : ℝ) / 157500000000000000000000000000000 * s * u ^ 6
      + (7904996073898423182196658799551453659 : ℝ) / 262500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (9040795130439708692025326760981944813 : ℝ) / 157500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (10317417455397940020998657242752435967 : ℝ) / 157500000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (11747425291904986346426636470182927121 : ℝ) / 262500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (533730008319263397830970026743736731 : ℝ) / 31500000000000000000000000000000 * s ^ 6 * u
      + (34278383035940411330320830075519069 : ℝ) / 12500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a1; ring

private theorem st7F_t0a1_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0a1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (70483844999158026974816665525281473613346367 : ℝ) /
          1875000000000000000000000000000000000000000 * u ^ 7
      + (865726714215017847953567655728746826474561847 : ℝ) /
          4375000000000000000000000000000000000000000 * s * u ^ 6
      + (15669926312519053554983555500827957487040591891 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (2946211334812817794447575767361842020309337971 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (91878037700448795213195883478330815938565243 : ℝ) /
          525000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (3306571601991358786572019999747056136722857957 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2911483728399964460397357637102683666716759993 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 6 * u
      + (17832563142326459666588041852720247912530387 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (34278383035940411330320830075519069 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (16890283629717857847568721458014400583 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (6280497378459177383338526016341630579 : ℝ) / 87500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (20982267151050729881642042061655382891 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (4664785307832136984048619944245174809 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (8625601710548086547929579084352121733 : ℝ) / 87500000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (28649721526164375130433940882466856353 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (215301485693412186112440114522294881 : ℝ) / 37500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a1; ring

private theorem st7F_t0a1_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0a1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (17832563142326459666588041852720247912530387 : ℝ) /
          625000000000000000000000000000000000000000
      + (2476338308683002126283984409973472831354570337 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (13471643241270683090119790783256917321 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (3778964989466793536240483190405972239 : ℝ) / 28125000000000000000000000000000000 * s ^ 3
      + (5045670646354867894277678417 : ℝ) / 150000000000000000000000000 * s ^ 4
      + (520850398991406605333709703 : ℝ) / 125000000000000000000000000 * s ^ 5
      + (18214286243037171649 : ℝ) / 75000000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 12500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (6907693499559047 : ℝ) / 500000000000000 * s ^ 4
      + (9424131120282857 : ℝ) / 3750000000000000 * s ^ 5 + (120462277 : ℝ) / 750000000 * s ^ 6
      + (9266329 : ℝ) / 2625000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (215301485693412186112440114522294881 : ℝ) / 37500000000000000000000000000000
      + (1499798435383608114047377976155245577 : ℝ) / 393750000000000000000000000000000 * s
      + (323829251781572487785074747 : ℝ) / 375000000000000000000000 * s ^ 2
      + (23723836466285636964236519 : ℝ) / 562500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0a1; ring

theorem st7F_t0a1_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0a1 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0a1_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0a1_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0a1_nonneg_2 h1 h2
  exact st7F_t0a1_nonneg_3 h2

/-- Condition polynomial: scalar tail, `1/2 < Δ ≤ 3/2`, `p = 5/2 + v`, cubic Bernstein coefficient
`B2`. -/
def st7F_t0a2 (v : ℝ) : ℝ :=
  (
    (52643171232497308873068745873475456999 : ℝ) / 562500000000000000000000000000000000
    + (1197939961486759186875364922837 : ℝ) / 5625000000000000000000000000 * v
    + (4304430129340291982194114922837 : ℝ) / 28125000000000000000000000000 * v ^ 2
    + (173044148458230082417 : ℝ) / 3750000000000000000 * v ^ 3
    + (69955837551701694139 : ℝ) / 12500000000000000000 * v ^ 4
    + (11783476543 : ℝ) / 50000000000 * v ^ 5 + (11783476543 : ℝ) / 750000000000 * v ^ 6
  ) + (
    (-1218849878793211295921598343606511 : ℝ) / 22500000000000000000000000000000
    - (49709269783200147008520729655245577 : ℝ) / 393750000000000000000000000000000 * v
    - (2434991098647292171412173 : ℝ) / 25000000000000000000000 * v ^ 2
    - (19679429169174020264236519 : ℝ) / 562500000000000000000000 * v ^ 3
    - (582751571572381 : ℝ) / 100000000000000 * v ^ 4
    - (589963589717143 : ℝ) / 3750000000000000 * v ^ 5 + (9266329 : ℝ) / 150000000 * v ^ 6
    + (9266329 : ℝ) / 2625000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0a2_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0a2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (6366880336755229879290164604062451028122397 : ℝ) /
          48000000000000000000000000000000000000000000 * u ^ 7
      + (7390911807648128542041419643739550165088243143 : ℝ) /
          5040000000000000000000000000000000000000000000 * s * u ^ 6
      + (32716644580965188985197731404517630511519573473 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (1668182816552067279821525886149584370809422871 : ℝ) /
          112000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (6390675645920852530743975646840691826927695729 : ℝ) /
          336000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (13505878129683309685578578278848821849816821121 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2677069369926630826211014227049502217708849987 : ℝ) /
          560000000000000000000000000000000000000000000 * s ^ 6 * u
      + (482222514915453879353912217040732733167304719 : ℝ) /
          720000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1218849878793211295921598343606511 : ℝ) / 2880000000000000000000000000000000 * u ^ 7
      + (497455299437137355534874512804577503 : ℝ) / 100800000000000000000000000000000000 * s * u ^
          6
      + (266187334904374738256089565808519937 : ℝ) / 11200000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (415340085823749050197621316868847373 : ℝ) / 6720000000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (1898597318654079969600550074907524427 : ℝ) / 20160000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (566213461449757375980643374577701347 : ℝ) / 6720000000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (4132419232184088891452754147109489043 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (13375194440925238585852724943606511 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a2; ring

private theorem st7F_t0a2_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0a2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (482222514915453879353912217040732733167304719 : ℝ) /
          5625000000000000000000000000000000000000000 * u ^ 7
      + (1559769512107734760970865595384739727207138127 : ℝ) /
          2625000000000000000000000000000000000000000 * s * u ^ 6
      + (67956134988361959241733612439278538990148637737 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (7119528139519219971141506383919609139315117751 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (2168806165958799098557322330055745710968277103 : ℝ) /
          875000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (51596952910825610148582449597397511497830903803 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (582130009854511297478474417027355077862111011 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 6 * u
      + (26904749056684543897295776980846945504448789 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (13375194440925238585852724943606511 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (1356296301316000175763040095328192501 : ℝ) / 157500000000000000000000000000000 * s * u ^ 6
      + (7780674662544131369609039322851453659 : ℝ) / 262500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (8908016173213927215256554464081944813 : ℝ) / 157500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (3391969386947200547468910708550811989 : ℝ) / 52500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (3865649260145585259284519510960975707 : ℝ) / 87500000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (527344340813440353941840796443736731 : ℝ) / 31500000000000000000000000000000 * s ^ 6 * u
      + (305057438299442415950981683379671621 : ℝ) / 112500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a2; ring

private theorem st7F_t0a2_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0a2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (26904749056684543897295776980846945504448789 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (9176738421632985280453014871423128988371056623 : ℝ) /
          39375000000000000000000000000000000000000000 * s * u ^ 6
      + (19337881962446827209529376271833023748740591891 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (3955602043651710036266174304514811978009337971 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (423213043297221952499275384379442680115695729 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (4506368135642689170757325542087653232622857957 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2898011801216228277750303566833497235816759993 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 6 * u
      + (150042689950383579899326637408729063312773483 : ℝ) /
          5625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (305057438299442415950981683379671621 : ℝ) / 112500000000000000000000000000000 * u ^ 7
      + (5570673477669782638216728353371466861 : ℝ) / 262500000000000000000000000000000 * s * u ^ 6
      + (18653771605783433910061888830924891737 : ℝ) / 262500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (20784992091128253894947200023355382891 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (4623411318594764739317020972545174809 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (25660364697516537642429589574356365199 : ℝ) / 262500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (3158200902398766528902182264840761817 : ℝ) / 87500000000000000000000000000000 * s ^ 6 * u
      + (641104315829355081173249867666884643 : ℝ) / 112500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a2; ring

private theorem st7F_t0a2_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0a2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (150042689950383579899326637408729063312773483 : ℝ) /
          5625000000000000000000000000000000000000000
      + (742346667725427856219450277699037811084856779 : ℝ) /
          6562500000000000000000000000000000000000000 * s
      + (13106532501502436784937885485956917321 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (3744140439559607107418011259705972239 : ℝ) / 28125000000000000000000000000000000 * s ^ 3
      + (1676965407590146531229226139 : ℝ) / 50000000000000000000000000 * s ^ 4
      + (520545900426652033523709703 : ℝ) / 125000000000000000000000000 * s ^ 5
      + (18214286243037171649 : ℝ) / 75000000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 12500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (6879702809559047 : ℝ) / 500000000000000 * s ^ 4
      + (9417671730282857 : ℝ) / 3750000000000000 * s ^ 5 + (120462277 : ℝ) / 750000000 * s ^ 6
      + (9266329 : ℝ) / 2625000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (641104315829355081173249867666884643 : ℝ) / 112500000000000000000000000000000
      + (1495151677024750108684801566055245577 : ℝ) / 393750000000000000000000000000000 * s
      + (108028538084351952228358249 : ℝ) / 125000000000000000000000 * s ^ 2
      + (24016465883899742264236519 : ℝ) / 562500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0a2; ring

theorem st7F_t0a2_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0a2 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0a2_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0a2_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0a2_nonneg_2 h1 h2
  exact st7F_t0a2_nonneg_3 h2

/-- Condition polynomial: scalar tail, `1/2 < Δ ≤ 3/2`, `p = 5/2 + v`, cubic Bernstein coefficient
`B3`. -/
def st7F_t0a3 (v : ℝ) : ℝ :=
  (
    (16414912616310975524537844875765152333 : ℝ) / 562500000000000000000000000000000000
    + (43411209995484768755883886031 : ℝ) / 625000000000000000000000000 * v
    + (1421667957016269683909204974279 : ℝ) / 28125000000000000000000000000 * v ^ 2
    + (172319403568480082417 : ℝ) / 11250000000000000000 * v ^ 3
    + (209142767765355082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (11783476543 : ℝ) / 150000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (-366772599508737153279751347868837 : ℝ) / 22500000000000000000000000000000
    - (15976659386609856510314773185081859 : ℝ) / 393750000000000000000000000000000 * v
    - (7204525583555981814236519 : ℝ) / 225000000000000000000000 * v ^ 2
    - (2179928071587569507137391 : ℝ) / 187500000000000000000000 * v ^ 3
    - (584904701572381 : ℝ) / 300000000000000 * v ^ 4
    - (596422979717143 : ℝ) / 11250000000000000 * v ^ 5 + (9266329 : ℝ) / 450000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0a3_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0a3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (2298362001963580225111609010673524976040799 : ℝ) /
          48000000000000000000000000000000000000000000 * u ^ 7
      + (2640226853660434159363824142507777879729414381 : ℝ) /
          5040000000000000000000000000000000000000000000 * s * u ^ 6
      + (3867565671126344472311482929352518684068841497 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (5300452212290172033337493114477055875528268613 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (750538933066628813420706175708798006580855081 : ℝ) /
          112000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (4761031552235872910961749059958013904172273707 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2840588954377728982512562486782457274608849987 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 6 * u
      + (171540731719858582444771155248347359489101573 : ℝ) /
          720000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (366772599508737153279751347868837 : ℝ) / 2880000000000000000000000000000000 * u ^ 7
      + (51255308142026676198266057656064167 : ℝ) / 33600000000000000000000000000000000 * s * u ^ 6
      + (753881044087342109307483063125559811 : ℝ) / 100800000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (44121297147756788129398987996538597 : ℝ) / 2240000000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (610722219462447666269051053269174809 : ℝ) / 20160000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (183421232309206071415434287825900449 : ℝ) / 6720000000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (1345930374327818034196915317069829681 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (4374574079139328723256793547868837 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a3; ring

private theorem st7F_t0a3_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0a3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (171540731719858582444771155248347359489101573 : ℝ) /
          5625000000000000000000000000000000000000000 * u ^ 7
      + (556490689989534155728122412038656334035712709 : ℝ) /
          2625000000000000000000000000000000000000000 * s * u ^ 6
      + (24340435572538726018390652351775233324016212579 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (2563387735279803805606439886757314327671705917 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (7076839382503584097480319437332664711204831309 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (6293337289212972953340397267067800368214544867 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (215578227077042452269344158611582961187370337 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 6 * u
      + (10107151748943745795471830274977799934816263 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (4374574079139328723256793547868837 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (444163113237351386667182254676064167 : ℝ) / 157500000000000000000000000000000 * s * u ^ 6
      + (2551052108920779463625473282050484553 : ℝ) / 262500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (2923895835989090716490927389060648271 : ℝ) / 157500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (1114496625370785250214423000950270663 : ℝ) / 52500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (11442133663071956774525480595582927121 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (57863084129499297305301285127081859 : ℝ) / 10500000000000000000000000000000 * s ^ 6 * u
      + (100500835455039265891358632026557207 : ℝ) / 112500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a3; ring

private theorem st7F_t0a3_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0a3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (10107151748943745795471830274977799934816263 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (3525052165642322484872550337240845512823685541 : ℝ) /
          39375000000000000000000000000000000000000000 * s * u ^ 6
      + (2564530266645495309618290010970343334493399099 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (1667747599935053108183433791720927311903112657 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (193804833167039606904041220442964304138565243 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (1971698094354741971276403924697750109507619319 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (330273204325785638302538952738812311657417777 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 6 * u
      + (47265580777383625703888498425991965137591161 : ℝ) /
          5625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (100500835455039265891358632026557207 : ℝ) / 112500000000000000000000000000000 * u ^ 7
      + (5509350564881400759455549554071466861 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (18459849194085677543873199612824891737 : ℝ) / 787500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (762258803539731383672124369816866033 : ℝ) / 17500000000000000000000000000000 * s ^ 3 * u ^
          4
      + (508953281174557988910046888982797201 : ℝ) / 10500000000000000000000000000000 * s ^ 4 * u ^
          3
      + (25436042314701590246225441895656365199 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (9396461808475724857363446628222285451 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (212038996190674737114726463922294881 : ℝ) / 112500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0a3; ring

private theorem st7F_t0a3_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0a3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (47265580777383625703888498425991965137591161 : ℝ) /
          5625000000000000000000000000000000000000000
      + (662596922557220372291459782328584678384856779 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (4249743986808562086146160062885639107 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (1236530527425967326871013109668657413 : ℝ) / 28125000000000000000000000000000000 * s ^ 3
      + (5016121799186011293097678417 : ℝ) / 450000000000000000000000000 * s ^ 4
      + (520241401861897461713709703 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (18214286243037171649 : ℝ) / 225000000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (6851712119559047 : ℝ) / 1500000000000000 * s ^ 4
      + (9411212340282857 : ℝ) / 11250000000000000 * s ^ 5 + (120462277 : ℝ) / 2250000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (212038996190674737114726463922294881 : ℝ) / 112500000000000000000000000000000
      + (496724502433668630629075051985081859 : ℝ) / 393750000000000000000000000000000 * s
      + (324291291252039225585074747 : ℝ) / 1125000000000000000000000 * s ^ 2
      + (2700577379890427507137391 : ℝ) / 187500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0a3; ring

theorem st7F_t0a3_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0a3 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0a3_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0a3_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0a3_nonneg_2 h1 h2
  exact st7F_t0a3_nonneg_3 h2

/-- Condition polynomial: scalar tail, `Δ ≥ 3/2`, `p = 7/2 + v`, cubic Bernstein coefficient `B0`.
-/
def st7F_t0b0 (v : ℝ) : ℝ :=
  (
    (11143740374159144858092517003936128037 : ℝ) / 62500000000000000000000000000000000
    + (6526533049715077675643184819953 : ℝ) / 28125000000000000000000000000 * v
    + (1036534839753811952042901658093 : ℝ) / 9375000000000000000000000000 * v ^ 2
    + (1345181971365610576919 : ℝ) / 56250000000000000000 * v ^ 3
    + (264342646878105082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (82484335801 : ℝ) / 750000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (-1419259097106297744496199570564651 : ℝ) / 12500000000000000000000000000000
    - (60885797161159620292684563085081859 : ℝ) / 393750000000000000000000000000000 * v
    - (90263409504555664399655633 : ℝ) / 1125000000000000000000000 * v ^ 2
    - (10968000051300032221412173 : ℝ) / 562500000000000000000000 * v ^ 3
    - (2751831121006667 : ℝ) / 1500000000000000 * v ^ 4
    + (1090894410282857 : ℝ) / 11250000000000000 * v ^ 5 + (64864303 : ℝ) / 2250000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0b0_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0b0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (11080630558645464442078698386378216429428531 : ℝ) /
          80000000000000000000000000000000000000000000 * u ^ 7
      + (5939746595238939793572508641423701675317409287 : ℝ) /
          5040000000000000000000000000000000000000000000 * s * u ^ 6
      + (20521347343089391720335418588703285600170509209 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (817558540677178375233560457161196291635140391 : ℝ) /
          112000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1446200797661767634926895062211701710883138127 : ℝ) /
          201600000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (18812565116394274495250861865130340782825353253 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (1527243272553077020501176423343791449804848289 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 6 * u
      + (6700281095146235023198275135891345634816263 : ℝ) /
          80000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1419259097106297744496199570564651 : ℝ) / 1600000000000000000000000000000000 * u ^ 7
      + (869436450468515786493562262959338527 : ℝ) / 100800000000000000000000000000000000 * s * u ^
          6
      + (3591676463952218663311937318298997889 : ℝ) / 100800000000000000000000000000000000 * s ^ 2
          * u ^ 5
      + (1633828694485460681330037807559993399 : ℝ) / 20160000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (441687493274176487981540326972064167 : ℝ) / 4032000000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (8862155225486464310718801566561944813 : ℝ) / 100800000000000000000000000000000000 * s ^ 5
          * u ^ 2
      + (3905212505957829746501697737060975707 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (11549775674423394657029379925173023 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b0; ring

private theorem st7F_t0b0_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0b0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (6700281095146235023198275135891345634816263 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (713790345203206312364631455792145987574561847 : ℝ) /
          13125000000000000000000000000000000000000000 * s * u ^ 6
      + (4030418849608583952352299261905963741780197297 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (660029160497620883968085254567957354203112657 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (15525299141696645072034495499504690612855081 : ℝ) /
          525000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (777384586116808389433848382357153013607619319 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (1006196918167061489924420928485623365872253331 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 6 * u
      + (19252143382061964680368079230581711012530387 : ℝ) /
          1875000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (11549775674423394657029379925173023 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (5687570355652160692374085951971466861 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (19022877268401222263734267267124891737 : ℝ) / 787500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (7057558688073308439743961366651794297 : ℝ) / 157500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (1568224492242796211461739638648391603 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (26085220212657506250302884931756365199 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (9622326312690951227677747127122285451 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (72279372349602071426265646607431627 : ℝ) / 37500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b0; ring

private theorem st7F_t0b0_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0b0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (19252143382061964680368079230581711012530387 : ℝ) /
          1875000000000000000000000000000000000000000 * u ^ 7
      + (4653933236159156126103794365305399671811680447 : ℝ) /
          39375000000000000000000000000000000000000000 * s * u ^ 6
      + (4532760498813875241302017800655162169848836403 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (11888047284408299687806989365558347428291107563 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (6032936601897421280479661830757618394360273707 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (26738223815724813526409782776672017623090534679 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (12828616955556138931669655038554686274653416079 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 6 * u
      + (24568958151390618089361021336613243928040799 : ℝ) /
          125000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (72279372349602071426265646607431627 : ℝ) / 37500000000000000000000000000000 * u ^ 7
      + (11627809158092057771644352975462612887 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (7623623457012829102820504004359665963 : ℝ) / 157500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (4620648031647217569484168851714313441 : ℝ) / 52500000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (5032327486591714230862116009177701347 : ℝ) / 52500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (5470554732497437933397008833181089253 : ℝ) / 87500000000000000000000000000000 * s ^ 5 * u
          ^ 2
      + (5935096271067653713697845793204477159 : ℝ) / 262500000000000000000000000000000 * s ^ 6 * u
      + (8741784331981907630474320215956279 : ℝ) / 2500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b0; ring

private theorem st7F_t0b0_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0b0 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (24568958151390618089361021336613243928040799 : ℝ) /
          125000000000000000000000000000000000000000
      + (2614783642857982682005347821928024006228285593 : ℝ) /
          6562500000000000000000000000000000000000000 * s
      + (1126021373201226520980829883593172239 : ℝ) / 3750000000000000000000000000000000 * s ^ 2
      + (1983004203076495981811977006986242333 : ℝ) / 18750000000000000000000000000000000 * s ^ 3
      + (1752002435771548657331987327 : ℝ) / 90000000000000000000000000 * s ^ 4
      + (716402328131715333363709703 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (4167039974414731919 : ℝ) / 45000000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (2645065341640940592862609 : ℝ) / 187500000000000000000000 * s ^ 3
      + (2897828565282857 : ℝ) / 300000000000000 * s ^ 4
      + (13322448690282857 : ℝ) / 11250000000000000 * s ^ 5 + (9266329 : ℝ) / 150000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (8741784331981907630474320215956279 : ℝ) / 2500000000000000000000000000000
      + (245057606469524197350389782761693953 : ℝ) / 131250000000000000000000000000000 * s
      + (7306764105380746971412173 : ℝ) / 25000000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0b0; ring

theorem st7F_t0b0_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0b0 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0b0_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0b0_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0b0_nonneg_2 h1 h2
  exact st7F_t0b0_nonneg_3 h2

/-- Condition polynomial: scalar tail, `Δ ≥ 3/2`, `p = 7/2 + v`, cubic Bernstein coefficient `B1`.
-/
def st7F_t0b1 (v : ℝ) : ℝ :=
  (
    (33431221122477434574277551011808384111 : ℝ) / 62500000000000000000000000000000000
    + (6526533049715077675643184819953 : ℝ) / 9375000000000000000000000000 * v
    + (187642438075403655322288632511 : ℝ) / 585937500000000000000000000 * v ^ 2
    + (1811845683649397852113 : ℝ) / 28125000000000000000 * v ^ 3
    + (113763542836896705077 : ℝ) / 22500000000000000000 * v ^ 4
    + (44524438273 : ℝ) / 750000000000 * v ^ 5 - (225951771 : ℝ) / 62500000000 * v ^ 6
  ) + (
    (-4257777291318893233488598711693953 : ℝ) / 12500000000000000000000000000000
    - (60885797161159620292684563085081859 : ℝ) / 131250000000000000000000000000000 * v
    - (43095671309915609328867133 : ℝ) / 187500000000000000000000 * v ^ 2
    - (7243986300292728513353269 : ℝ) / 140625000000000000000000 * v ^ 3
    - (31019417981074747 : ℝ) / 7500000000000000 * v ^ 4
    + (631113645713293 : ℝ) / 2250000000000000 * v ^ 5 + (21128219 : ℝ) / 375000000 * v ^ 6
    + (1186189 : ℝ) / 656250000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0b1_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0b1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (33241891675936393326236095159134649288285593 : ℝ) /
          80000000000000000000000000000000000000000000 * u ^ 7
      + (5939746595238939793572508641423701675317409287 : ℝ) /
          1680000000000000000000000000000000000000000000 * s * u ^ 6
      + (20726552596922928653321241600053797884570509209 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (22850591429218063043013956470071486653428790557 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (4712085423604066956848796950364239814793414381 : ℝ) /
          201600000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (66950285266476849906130191918655888662876059759 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (6351716617367651266898185180354935278614544867 : ℝ) /
          1680000000000000000000000000000000000000000000 * s ^ 6 * u
      + (101027790427683762272913233432059562313346367 : ℝ) /
          240000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (4257777291318893233488598711693953 : ℝ) / 1600000000000000000000000000000000 * u ^ 7
      + (869436450468515786493562262959338527 : ℝ) / 33600000000000000000000000000000000 * s * u ^ 6
      + (3580274676674990215234557490698997889 : ℝ) / 33600000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (4858481878530583330709729427559980197 : ℝ) / 20160000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (1303651919732918133675569577940192501 : ℝ) / 4032000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (25929008536800763035507674502085834439 : ℝ) / 100800000000000000000000000000000000 * s ^ 5
          * u ^ 2
      + (11318977204447531671939505550782927121 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (33165551073951093408018900975519069 : ℝ) / 1600000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b1; ring

private theorem st7F_t0b1_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0b1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (101027790427683762272913233432059562313346367 : ℝ) /
          1875000000000000000000000000000000000000000 * u ^ 7
      + (4249684287750930893610030067078910190723685541 : ℝ) /
          13125000000000000000000000000000000000000000 * s * u ^ 6
      + (31234222034025133488705203917833446609840591891 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (7972585360263414347073276860905139021069337971 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1127653967560861135637443325306965898643695729 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (3706173874000930025971417742546682087407619319 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (863742950070075093532990193033608423772253331 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 6 * u
      + (6475921224442419556347742829828543112530387 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (33165551073951093408018900975519069 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (16279523433194882453434750219914400583 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (54272408873570215537469407125874675211 : ℝ) / 787500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (20069824766148751563132447457615382891 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (4445232902365535212596128225633174809 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (24568704370940936516722672381556365199 : ℝ) / 262500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (9035092593892064752866832293022285451 : ℝ) / 262500000000000000000000000000000 * s ^ 6 * u
      + (67669478283419986927195170707431627 : ℝ) / 12500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b1; ring

private theorem st7F_t0b1_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0b1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (6475921224442419556347742829828543112530387 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (1040177889915996256033246198935983251311680447 : ℝ) /
          13125000000000000000000000000000000000000000 * s * u ^ 6
      + (952956702615291400194590755592186210528836403 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (8351077283511427305248479583170459876433322689 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (4863125528929930985104061515263554897660821121 : ℝ) /
          2625000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (73102364905124028767952466395768021909914812111 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (12928767817597004318982608863854872058360248237 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 6 * u
      + (241638160632981367553489015550047427657101573 : ℝ) /
          1125000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (67669478283419986927195170707431627 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (10859734021433411403728547894962612887 : ℝ) / 262500000000000000000000000000000 * s * u ^ 6
      + (7103310587237803284378593198639665963 : ℝ) / 52500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (38660647717609325813293992868188820969 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (42016363328283030943704679971139312123 : ℝ) / 157500000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (136760006721977912297883948889989409831 : ℝ) / 787500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (49372122030652121409903857506040294431 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (72612626807030561856951373143606511 : ℝ) / 7500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b1; ring

private theorem st7F_t0b1_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0b1 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (241638160632981367553489015550047427657101573 : ℝ) /
          1125000000000000000000000000000000000000000
      + (10207522951144711046828491109098501800454570337 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (12848994466870897270057095196903702991 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
      + (2420405919715019633668930231622511247 : ℝ) / 14062500000000000000000000000000000 * s ^ 3
      + (72696083004341844918336747083 : ℝ) / 2250000000000000000000000000 * s ^ 4
      + (235536065454793108295786147 : ℝ) / 75000000000000000000000000 * s ^ 5
      + (1845483212462308197 : ℝ) / 12500000000000000000 * s ^ 6
      + (7988212244448133 : ℝ) / 3125000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (726784254172592462215577 : ℝ) / 46875000000000000000000 * s ^ 3
      + (428510143999434359 : ℝ) / 22500000000000000 * s ^ 4
      + (5040066909713293 : ℝ) / 2250000000000000 * s ^ 5 + (13369081 : ℝ) / 125000000 * s ^ 6
      + (1186189 : ℝ) / 656250000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (72612626807030561856951373143606511 : ℝ) / 7500000000000000000000000000000
      + (1999079336257670777477700877255245577 : ℝ) / 393750000000000000000000000000000 * s
      + (455797605405409095027558311 : ℝ) / 562500000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0b1; ring

theorem st7F_t0b1_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0b1 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0b1_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0b1_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0b1_nonneg_2 h1 h2
  exact st7F_t0b1_nonneg_3 h2

/-- Condition polynomial: scalar tail, `Δ ≥ 3/2`, `p = 7/2 + v`, cubic Bernstein coefficient `B2`.
-/
def st7F_t0b2 (v : ℝ) : ℝ :=
  (
    (33431221122477434574277551011808384111 : ℝ) / 62500000000000000000000000000000000
    + (6526533049715077675643184819953 : ℝ) / 9375000000000000000000000000 * v
    + (2894953499151481114184531266073 : ℝ) / 9375000000000000000000000000 * v ^ 2
    + (642367364100151935539 : ℝ) / 11250000000000000000 * v ^ 3
    + (6220479950124117371 : ℝ) / 2343750000000000000 * v ^ 4
    - (18040558739 : ℝ) / 31250000000 * v ^ 5 - (1175635453 : ℝ) / 15625000000 * v ^ 6
  ) + (
    (-4257777291318893233488598711693953 : ℝ) / 12500000000000000000000000000000
    - (60885797161159620292684563085081859 : ℝ) / 131250000000000000000000000000000 * v
    - (82119275735106772915812899 : ℝ) / 375000000000000000000000 * v ^ 2
    - (25047890248441731442589633 : ℝ) / 562500000000000000000000 * v ^ 3
    - (2908562779445309 : ℝ) / 1125000000000000 * v ^ 4
    + (2306856631621 : ℝ) / 4687500000000 * v ^ 5 + (2319779 : ℝ) / 23437500 * v ^ 6
    + (1151123 : ℝ) / 164062500 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0b2_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0b2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (33241891675936393326236095159134649288285593 : ℝ) /
          80000000000000000000000000000000000000000000 * u ^ 7
      + (5939746595238939793572508641423701675317409287 : ℝ) /
          1680000000000000000000000000000000000000000000 * s * u ^ 6
      + (6977252616918821862102354870468103389656836403 : ℝ) /
          560000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (23627102260152309954721780596790673432708790557 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (564641489151982705613498986746730499659712709 : ℝ) /
          22400000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (8568070371752271775409537171991194997475117751 : ℝ) /
          560000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (24076833832542242038954933386995488623443634601 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 6 * u
      + (47512814482636832184552536160365671304448789 : ℝ) /
          80000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (4257777291318893233488598711693953 : ℝ) / 1600000000000000000000000000000000 * u ^ 7
      + (869436450468515786493562262959338527 : ℝ) / 33600000000000000000000000000000000 * s * u ^ 6
      + (3568872889397761767157177663098997889 : ℝ) / 33600000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (4815477673604784617429345432439980197 : ℝ) / 20160000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (1282149231761816576177718174964192501 : ℝ) / 4032000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (8419682093335216188286314768161944813 : ℝ) / 33600000000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (10900548179204371998533917890382927121 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (283383765912834709524546959579671621 : ℝ) / 14400000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b2; ring

private theorem st7F_t0b2_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (3 : ℝ)) :
    0 ≤ st7F_t0b2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (47512814482636832184552536160365671304448789 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (19391309863993143470604035976584147256171056623 : ℝ) /
          39375000000000000000000000000000000000000000 * s * u ^ 6
      + (5818464066799079169415668934541000221593399099 : ℝ) /
          4375000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (1688744466549838082682415220177156219947704219 : ℝ) /
          875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (2545691132020722734963071100062989581771695729 : ℝ) /
          1575000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (3409497732588970684354471543220403720402539773 : ℝ) /
          4375000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (2663324008324775036758780087856593481672253331 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 6 * u
      + (14632293510407766648818780644075375212530387 : ℝ) /
          625000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (283383765912834709524546959579671621 : ℝ) / 112500000000000000000000000000000 * u ^ 7
      + (15378432704991165150787242583914400583 : ℝ) / 787500000000000000000000000000000 * s * u ^ 6
      + (16997158446417272774352004150124891737 : ℝ) / 262500000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (18746039268171267444281010815275382891 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (4125504004524578130943637535321174809 : ℝ) / 31500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (22641837227147410811067459831356365199 : ℝ) / 262500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (8262089363628484151330917458922285451 : ℝ) / 262500000000000000000000000000000 * s ^ 6 * u
      + (61347359554943368443124694807431627 : ℝ) / 12500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b2; ring

private theorem st7F_t0b2_nonneg_2 {v : ℝ} (h0 : (3 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0b2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (3 : ℝ) + s := ⟨v - (3 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (1 : ℝ) - u := ⟨(1 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (14632293510407766648818780644075375212530387 : ℝ) /
          625000000000000000000000000000000000000000 * u ^ 7
      + (1638570283735108357993941421501566830811680447 : ℝ) /
          13125000000000000000000000000000000000000000 * s * u ^ 6
      + (271998056681927465364958842102070083736278801 : ℝ) /
          875000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (4385570731524558057281707227112877467993322689 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (6421249874784320564363271881306763836722463363 : ℝ) /
          7875000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (10966003227225001311652724736229295070671604037 : ℝ) /
          13125000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (19041300486297947508110738590057055878280744711 : ℝ) /
          39375000000000000000000000000000000000000000 * s ^ 6 * u
      + (130517526161740356786711270371537269257101573 : ℝ) /
          1125000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (61347359554943368443124694807431627 : ℝ) / 12500000000000000000000000000000 * u ^ 7
      + (9774034345524866170947742814462612887 : ℝ) / 262500000000000000000000000000000 * s * u ^ 6
      + (6342701423705140585753682392919665963 : ℝ) / 52500000000000000000000000000000 * s ^ 2 * u
          ^ 5
      + (34221770759476348631117466070948820969 : ℝ) / 157500000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (12278787550023976959691438619893104041 : ℝ) / 52500000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (39541902270697259515082886428029803277 : ℝ) / 262500000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (42317020962690788188847102873240294431 : ℝ) / 787500000000000000000000000000000 * s ^ 6 * u
      + (61405429039528222559633864343606511 : ℝ) / 7500000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b2; ring

private theorem st7F_t0b2_nonneg_3 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0b2 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (130517526161740356786711270371537269257101573 : ℝ) /
          1125000000000000000000000000000000000000000
      + (6467746711664219952316761325484787544854570337 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (6943137377507848154536441138774020403 : ℝ) / 18750000000000000000000000000000000 * s ^ 2
      + (9497516125777600485766508133703908979 : ℝ) / 56250000000000000000000000000000000 * s ^ 3
      + (489178666933652679964145263 : ℝ) / 12500000000000000000000000 * s ^ 4
      + (782235832579164986590059 : ℝ) / 156250000000000000000000 * s ^ 5
      + (267631492607509409 : ℝ) / 781250000000000000 * s ^ 6
      + (7752065516933531 : ℝ) / 781250000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (11400151587013221839712263 : ℝ) / 62500000000000000000000 * s ^ 3
      + (52569452412335491 : ℝ) / 1125000000000000 * s ^ 4
      + (24492576631621 : ℝ) / 4687500000000 * s ^ 5 + (6924271 : ℝ) / 23437500 * s ^ 6
      + (1151123 : ℝ) / 164062500 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (61405429039528222559633864343606511 : ℝ) / 7500000000000000000000000000000
      + (1407984690681227696241893709655245577 : ℝ) / 393750000000000000000000000000000 * s
      + (58358127669895312456529963 : ℝ) / 375000000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0b2; ring

theorem st7F_t0b2_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0b2 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0b2_nonneg_0 hv h0
  rcases le_total v ((3 : ℝ)) with h1 | h1
  · exact st7F_t0b2_nonneg_1 h0 h1
  rcases le_total v ((4 : ℝ)) with h2 | h2
  · exact st7F_t0b2_nonneg_2 h1 h2
  exact st7F_t0b2_nonneg_3 h2

/-- Condition polynomial: scalar tail, `Δ ≥ 3/2`, `p = 7/2 + v`, cubic Bernstein coefficient `B3`.
-/
def st7F_t0b3 (v : ℝ) : ℝ :=
  (
    (11143740374159144858092517003936128037 : ℝ) / 62500000000000000000000000000000000
    + (6526533049715077675643184819953 : ℝ) / 28125000000000000000000000000 * v
    + (92920932969883458107081480399 : ℝ) / 937500000000000000000000000 * v ^ 2
    + (233331856141893637597 : ℝ) / 14062500000000000000 * v ^ 3
    - (16366749167835581 : ℝ) / 312500000000000000 * v ^ 4
    - (8229448171 : ℝ) / 15625000000 * v ^ 5 - (474656649 : ℝ) / 7812500000 * v ^ 6
  ) + (
    (-1419259097106297744496199570564651 : ℝ) / 12500000000000000000000000000000
    - (60885797161159620292684563085081859 : ℝ) / 393750000000000000000000000000000 * v
    - (19511802212595581793472883 : ℝ) / 281250000000000000000000 * v ^ 2
    - (703994509857084961058873 : ℝ) / 56250000000000000000000 * v ^ 3
    - (798808557597743 : ℝ) / 2812500000000000 * v ^ 4
    + (144657587400283 : ℝ) / 468750000000000 * v ^ 5 + (130039 : ℝ) / 1953125 * v ^ 6
    + (81869 : ℝ) / 16406250 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t0b3_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t0b3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (11080630558645464442078698386378216429428531 : ℝ) /
          80000000000000000000000000000000000000000000 * u ^ 7
      + (5939746595238939793572508641423701675317409287 : ℝ) /
          5040000000000000000000000000000000000000000000 * s * u ^ 6
      + (21136963104590002519292887622754822453370509209 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (8134537697028852288809868241169953403996263519 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1815888776425545028599588992568036393027138127 : ℝ) /
          201600000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (28974913195687870567806504494395207097225353253 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (9600201723652080650531907115962057137014544867 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 6 * u
      + (20328307632489601911446400152237162834816263 : ℝ) /
          80000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1419259097106297744496199570564651 : ℝ) / 1600000000000000000000000000000000 * u ^ 7
      + (869436450468515786493562262959338527 : ℝ) / 100800000000000000000000000000000000 * s * u ^
          6
      + (3557471102120533319079797835498997889 : ℝ) / 100800000000000000000000000000000000 * s ^ 2
          * u ^ 5
      + (530274829853220656016551270813331133 : ℝ) / 6720000000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (420184805303074930483688923996064167 : ℝ) / 4032000000000000000000000000000000 * s ^ 4 * u
          ^ 3
      + (8192192968691349840070071368961944813 : ℝ) / 100800000000000000000000000000000000 * s ^ 5
          * u ^ 2
      + (1162343210280890024365370025553658569 : ℝ) / 33600000000000000000000000000000000 * s ^ 6 *
          u
      + (88897045509085420765641270126557207 : ℝ) / 14400000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b3; ring

private theorem st7F_t0b3_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) (h1 : v ≤ (4 : ℝ)) :
    0 ≤ st7F_t0b3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (20328307632489601911446400152237162834816263 : ℝ) /
          80000000000000000000000000000000000000000000 * u ^ 7
      + (8329365608203748235363817818311120483293399099 : ℝ) /
          5040000000000000000000000000000000000000000000 * s * u ^ 6
      + (4269979300599575215359593741697917434979695729 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (5386231152846363729815078371498257066372253331 : ℝ) /
          1008000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (1176125234496688652474372085669915679570560149 : ℝ) /
          336000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (7929775858558624805107212637357324519553322689 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (5253614191390729036379249749815783000990534679 : ℝ) /
          5040000000000000000000000000000000000000000000 * s ^ 6 * u
      + (67752658700975191781471446851009036952367191 : ℝ) /
          144000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (88897045509085420765641270126557207 : ℝ) / 14400000000000000000000000000000000 * u ^ 7
      + (5224880829047701161936734395741630579 : ℝ) / 100800000000000000000000000000000000 * s * u
          ^ 6
      + (3723860031584307274622763456689174809 : ℝ) / 20160000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (2428916060105589696899918362540761817 : ℝ) / 6720000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (8431311519124991010449901130362612887 : ℝ) / 20160000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (28716408570629356376312287933708820969 : ℝ) / 100800000000000000000000000000000000 * s ^ 5
          * u ^ 2
      + (10588060263113368898406058385443267759 : ℝ) / 100800000000000000000000000000000000 * s ^ 6
          * u
      + (15339657436443383594105451847868837 : ℝ) / 960000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t0b3; ring

private theorem st7F_t0b3_nonneg_2 {v : ℝ} (h0 : (4 : ℝ) ≤ v) : 0 ≤ st7F_t0b3 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (4 : ℝ) + s := ⟨v - (4 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (67752658700975191781471446851009036952367191 : ℝ) /
          1125000000000000000000000000000000000000000
      + (2836446797587048237520313682170357763084856779 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (1559898503270060259873013659487708223 : ℝ) / 9375000000000000000000000000000000 * s ^ 2
      + (467853478797596068212671822817259099 : ℝ) / 5625000000000000000000000000000000 * s ^ 3
      + (2021744547721516782354545143 : ℝ) / 93750000000000000000000000 * s ^ 4
      + (48165296935671271112538357 : ℝ) / 15625000000000000000000000 * s ^ 5
      + (45117292231259753 : ℝ) / 195312500000000000 * s ^ 6
      + (551334524465093 : ℝ) / 78125000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (88215032204749659742994737 : ℝ) / 281250000000000000000000 * s ^ 2
      + (1014065089533007875437903 : ℝ) / 6250000000000000000000 * s ^ 3
      + (92939276330436217 : ℝ) / 2812500000000000 * s ^ 4
      + (1679624627400283 : ℝ) / 468750000000000 * s ^ 5 + (1208807 : ℝ) / 5859375 * s ^ 6
      + (81869 : ℝ) / 16406250 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (15339657436443383594105451847868837 : ℝ) / 7500000000000000000000000000000
      + (171646988168129510815362180685081859 : ℝ) / 393750000000000000000000000000000 * s
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t0b3; ring

theorem st7F_t0b3_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t0b3 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t0b3_nonneg_0 hv h0
  rcases le_total v ((4 : ℝ)) with h1 | h1
  · exact st7F_t0b3_nonneg_1 h0 h1
  exact st7F_t0b3_nonneg_2 h1

/-- Condition polynomial: spin-2 tail, `p = 5 + v`, cubic Bernstein coefficient `B0`. -/
def st7F_t20 (v : ℝ) : ℝ :=
  (
    (106536387386895963719253142898528384111 : ℝ) / 187500000000000000000000000000000000
    + (1680085140048928070580204974279 : ℝ) / 2812500000000000000000000000 * v
    + (693155452100520014556133886031 : ℝ) / 3125000000000000000000000000 * v ^ 2
    + (211791248511730082417 : ℝ) / 5625000000000000000 * v ^ 3
    + (359084705299230082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (11783476543 : ℝ) / 75000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (-1336345321022551902693526515956279 : ℝ) / 3750000000000000000000000000000
    - (168648224562060104955990111835081859 : ℝ) / 393750000000000000000000000000000 * v
    - (19457792704635987714236519 : ℝ) / 112500000000000000000000 * v ^ 2
    - (15522614649188187571412173 : ℝ) / 562500000000000000000000 * v ^ 3
    - (17529905524127 : ℝ) / 50000000000000 * v ^ 4
    + (4475395350282857 : ℝ) / 11250000000000000 * v ^ 5 + (9266329 : ℝ) / 225000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t20_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t20 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (12042503536238572187920180323752422265040799 : ℝ) /
          24000000000000000000000000000000000000000000 * u ^ 7
      + (8521971415123019904095455260029458877274700823 : ℝ) /
          2520000000000000000000000000000000000000000000 * s * u ^ 6
      + (22783393550452787388473069190467473515233243143 : ℝ) /
          2520000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (2008474011632621418500606252700674516924709313 : ℝ) /
          168000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (3941397337034459937481121906032952316923841497 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (1073959603101642638917503433300104263652133033 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (63409071252584993110292663825398246758140957 : ℝ) /
          280000000000000000000000000000000000000000000 * s ^ 6 * u
      + (4933946109354535720274054158963900144428531 : ℝ) /
          40000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1336345321022551902693526515956279 : ℝ) / 480000000000000000000000000000000 * u ^ 7
      + (1319510260075695858391722212898028783 : ℝ) / 50400000000000000000000000000000000 * s * u ^
          6
      + (5242829225464352032910418575704577503 : ℝ) / 50400000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (2283897584595930876294975559998356219 : ℝ) / 10080000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (2946200870425435224846211950948519937 : ℝ) / 10080000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (2250670572414818936534298199107210193 : ℝ) / 10080000000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (4711308153018117855867812336448847373 : ℝ) / 50400000000000000000000000000000000 * s ^ 6 *
          u
      + (39668935222950906678762854411693953 : ℝ) / 2400000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t20; ring

private theorem st7F_t20_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) : 0 ≤ st7F_t20 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (4933946109354535720274054158963900144428531 : ℝ) / 312500000000000000000000000000000000000000
      + (89177144052893628591567994981916430159428531 : ℝ) /
          2187500000000000000000000000000000000000000 * s
      + (3026185310908812258769388204370805673 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
      + (187720832230090148389816589413184157 : ℝ) / 3125000000000000000000000000000000 * s ^ 3
      + (3187758524659613363551903763 : ℝ) / 225000000000000000000000000 * s ^ 4
      + (202655377109988997674569901 : ℝ) / 125000000000000000000000000 * s ^ 5
      + (9762371528777707811 : ℝ) / 112500000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (4821016223993333 : ℝ) / 750000000000000 * s ^ 4
      + (11147152230282857 : ℝ) / 11250000000000000 * s ^ 5 + (64864303 : ℝ) / 1125000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (39668935222950906678762854411693953 : ℝ) / 18750000000000000000000000000000
      + (560012662377832712955163631035081859 : ℝ) / 393750000000000000000000000000000 * s
      + (171251563316691925999655633 : ℝ) / 562500000000000000000000 * s ^ 2
      + (4072330685793903571412173 : ℝ) / 562500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t20; ring

theorem st7F_t20_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t20 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t20_nonneg_0 hv h0
  exact st7F_t20_nonneg_1 h0

/-- Condition polynomial: spin-2 tail, `p = 5 + v`, cubic Bernstein coefficient `B1`. -/
def st7F_t21 (v : ℝ) : ℝ :=
  (
    (106536387386895963719253142898528384111 : ℝ) / 62500000000000000000000000000000000
    + (15548482868552127779380039180481 : ℝ) / 9375000000000000000000000000 * v
    + (321590873865529157345804257511 : ℝ) / 585937500000000000000000000 * v ^ 2
    + (4271331089630446280381 : ℝ) / 56250000000000000000 * v ^ 3
    + (91836200984031705077 : ℝ) / 22500000000000000000 * v ^ 4
    + (4024329401 : ℝ) / 150000000000 * v ^ 5 - (225951771 : ℝ) / 62500000000 * v ^ 6
  ) + (
    (-1336345321022551902693526515956279 : ℝ) / 1250000000000000000000000000000
    - (155109035531577941968108061335081859 : ℝ) / 131250000000000000000000000000000 * v
    - (80537307059232127008986747 : ℝ) / 187500000000000000000000 * v ^ 2
    - (7981076905727415625853269 : ℝ) / 140625000000000000000000 * v ^ 3
    + (1465681181126263 : ℝ) / 1250000000000000 * v ^ 4
    + (2134324569713293 : ℝ) / 2250000000000000 * v ^ 5 + (28245353 : ℝ) / 375000000 * v ^ 6
    + (1186189 : ℝ) / 656250000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t21_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t21 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (12042503536238572187920180323752422265040799 : ℝ) /
          8000000000000000000000000000000000000000000 * u ^ 7
      + (8683385945464445619918686413683264896274700823 : ℝ) /
          840000000000000000000000000000000000000000000 * s * u ^ 6
      + (24008293255654325973578824959847409382833243143 : ℝ) /
          840000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (20291795792027105376292637123623449047162383817 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (15125944469810534682830900097110427552531524491 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (5630987179323914275491208324890115261796399099 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (1669702784994211200820569233142418856423268613 : ℝ) /
          840000000000000000000000000000000000000000000 * s ^ 6 * u
      + (38069908862808027713383494423143774299856779 : ℝ) /
          120000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1336345321022551902693526515956279 : ℝ) / 160000000000000000000000000000000 * u ^ 7
      + (1292431882014731532415958111898028783 : ℝ) / 16800000000000000000000000000000000 * s * u ^
          6
      + (5033454318999512204681685595304577503 : ℝ) / 16800000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (6450872676258338589744482391635068657 : ℝ) / 10080000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (8163828535727757301336087369805559811 : ℝ) / 10080000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (6120682941692487080991393904961630579 : ℝ) / 10080000000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (12580274476871440652585012452146542119 : ℝ) / 50400000000000000000000000000000000 * s ^ 6
          * u
      + (104074478738921174844367196235081859 : ℝ) / 2400000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t21; ring

private theorem st7F_t21_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) : 0 ≤ st7F_t21 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (38069908862808027713383494423143774299856779 : ℝ) /
          937500000000000000000000000000000000000000
      + (32620458213897026189203665598604347378285593 : ℝ) /
          2187500000000000000000000000000000000000000 * s
      + (5317541276865039280102827310176229057 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
      + (535408179269757666589029246020003749 : ℝ) / 4687500000000000000000000000000000 * s ^ 3
      + (29602373016365612010813893029 : ℝ) / 1125000000000000000000000000 * s ^ 4
      + (211343627270176819427786147 : ℝ) / 75000000000000000000000000 * s ^ 5
      + (346729648208006867 : ℝ) / 2500000000000000000 * s ^ 6
      + (7988212244448133 : ℝ) / 3125000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (170303813856484524715577 : ℝ) / 46875000000000000000000 * s ^ 3
      + (176442701715801017 : ℝ) / 11250000000000000 * s ^ 4
      + (4509612417713293 : ℝ) / 2250000000000000 * s ^ 5 + (7546973 : ℝ) / 75000000 * s ^ 6
      + (1186189 : ℝ) / 656250000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (104074478738921174844367196235081859 : ℝ) / 18750000000000000000000000000000
      + (1359336948874986024768482697205245577 : ℝ) / 393750000000000000000000000000000 * s
      + (363790346820724855647438697 : ℝ) / 562500000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t21; ring

theorem st7F_t21_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t21 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t21_nonneg_0 hv h0
  exact st7F_t21_nonneg_1 h0

/-- Condition polynomial: spin-2 tail, `p = 5 + v`, cubic Bernstein coefficient `B2`. -/
def st7F_t22 (v : ℝ) : ℝ :=
  (
    (106536387386895963719253142898528384111 : ℝ) / 62500000000000000000000000000000000
    + (3574028584153743713239507154543 : ℝ) / 2343750000000000000000000000 * v
    + (3973490173440463526777281266073 : ℝ) / 9375000000000000000000000000 * v ^ 2
    + (1608086605297082579119 : ℝ) / 56250000000000000000 * v ^ 3
    - (13962931085563382629 : ℝ) / 2343750000000000000 * v ^ 4
    - (39201996893 : ℝ) / 31250000000 * v ^ 5 - (1175635453 : ℝ) / 15625000000 * v ^ 6
  ) + (
    (-1336345321022551902693526515956279 : ℝ) / 1250000000000000000000000000000
    - (141569846501095778980226010835081859 : ℝ) / 131250000000000000000000000000000 * v
    - (20963575746859928232263633 : ℝ) / 62500000000000000000000 * v ^ 2
    - (13199473451022982342589633 : ℝ) / 562500000000000000000000 * v ^ 3
    + (8526076777472491 : ℝ) / 1125000000000000 * v ^ 4
    + (8637066931621 : ℝ) / 4687500000000 * v ^ 5 + (8092927 : ℝ) / 46875000 * v ^ 6
    + (1151123 : ℝ) / 164062500 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t22_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t22 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (12042503536238572187920180323752422265040799 : ℝ) /
          8000000000000000000000000000000000000000000 * u ^ 7
      + (8844800475805871335741917567337070915274700823 : ℝ) /
          840000000000000000000000000000000000000000000 * s * u ^ 6
      + (25189126325442779969291206175127345250433243143 : ℝ) /
          840000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (22373078525688074923284928774376827442002383817 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (6080449601961795726839823533797999384763841497 : ℝ) /
          168000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (2706542882091386383470113324458639244212133033 : ℝ) /
          168000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (10066260047809849666301142171668760476069805839 : ℝ) /
          2520000000000000000000000000000000000000000000 * s ^ 6 * u
      + (79087592513480426207203526915612447299856779 : ℝ) /
          120000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1336345321022551902693526515956279 : ℝ) / 160000000000000000000000000000000 * u ^ 7
      + (1265353503953767206440194010898028783 : ℝ) / 16800000000000000000000000000000000 * s * u ^
          6
      + (1607191209047166563450984204968192501 : ℝ) / 5600000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (6037964188960466898760038103275068657 : ℝ) / 10080000000000000000000000000000000 * s ^ 3 *
          u ^ 4
      + (7450466401592579794845538886765559811 : ℝ) / 10080000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (1809405290270142664598631070867210193 : ℝ) / 3360000000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (10786212937060308405666587894946542119 : ℝ) / 50400000000000000000000000000000000 * s ^ 6
          * u
      + (256700023838347745457337487705245577 : ℝ) / 7200000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t22; ring

private theorem st7F_t22_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) : 0 ≤ st7F_t22 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (79087592513480426207203526915612447299856779 : ℝ) /
          937500000000000000000000000000000000000000
      + (779808025835886493078888142463134638504570337 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (119668343198067981838266684179778691 : ℝ) / 625000000000000000000000000000000 * s ^ 2
      + (6756947109808249785297425802403908979 : ℝ) / 56250000000000000000000000000000000 * s ^ 3
      + (389842395457578382506133463 : ℝ) / 12500000000000000000000000 * s ^ 4
      + (658108786559492920690059 : ℝ) / 156250000000000000000000 * s ^ 5
      + (480998526596484101 : ℝ) / 1562500000000000000 * s ^ 6
      + (7752065516933531 : ℝ) / 781250000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (80111330930647781657410367 : ℝ) / 562500000000000000000000 * s ^ 3
      + (43119008453362891 : ℝ) / 1125000000000000 * s ^ 4
      + (21111274531621 : ℝ) / 4687500000000 * s ^ 5 + (4232473 : ℝ) / 15625000 * s ^ 6
      + (1151123 : ℝ) / 164062500 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (256700023838347745457337487705245577 : ℝ) / 56250000000000000000000000000000
      + (896044115509365560871474501305245577 : ℝ) / 393750000000000000000000000000000 * s
      + (3778696093509717076394033 : ℝ) / 37500000000000000000000 * s ^ 2
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t22; ring

theorem st7F_t22_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t22 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t22_nonneg_0 hv h0
  exact st7F_t22_nonneg_1 h0

/-- Condition polynomial: spin-2 tail, `p = 5 + v`, cubic Bernstein coefficient `B3`. -/
def st7F_t23 (v : ℝ) : ℝ :=
  (
    (106536387386895963719253142898528384111 : ℝ) / 187500000000000000000000000000000000
    + (13043745804677821926536018055863 : ℝ) / 28125000000000000000000000000 * v
    + (90750254789355705291281480399 : ℝ) / 937500000000000000000000000 * v ^ 2
    - (134194490112971969273 : ℝ) / 14062500000000000000 * v ^ 3
    - (2092246983887835581 : ℝ) / 312500000000000000 * v ^ 4
    - (16773267853 : ℝ) / 15625000000 * v ^ 5 - (474656649 : ℝ) / 7812500000 * v ^ 6
  ) + (
    (-1336345321022551902693526515956279 : ℝ) / 3750000000000000000000000000000
    - (128030657470613615992343960335081859 : ℝ) / 393750000000000000000000000000000 * v
    - (44349224067222911634595051 : ℝ) / 562500000000000000000000 * v ^ 2
    + (309625566019849258941127 : ℝ) / 56250000000000000000000 * v ^ 3
    + (1024723057838437 : ℝ) / 175781250000000 * v ^ 4
    + (558435497400283 : ℝ) / 468750000000000 * v ^ 5 + (929501 : ℝ) / 7812500 * v ^ 6
    + (81869 : ℝ) / 16406250 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t23_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) (h1 : v ≤ (2 : ℝ)) :
    0 ≤ st7F_t23 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = (2 : ℝ) - u := ⟨(2 : ℝ) - s, by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (12042503536238572187920180323752422265040799 : ℝ) /
          24000000000000000000000000000000000000000000 * u ^ 7
      + (9006215006147297051565148720990876934274700823 : ℝ) /
          2520000000000000000000000000000000000000000000 * s * u ^ 6
      + (26325892759818149375610212836307281118033243143 : ℝ) /
          2520000000000000000000000000000000000000000000 * s ^ 2 * u ^ 5
      + (8103103120504470310900110408855401945614127939 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 3 * u ^ 4
      + (7031835020878210888968092410316522918683841497 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 4 * u ^ 3
      + (3497795276469104642728635081785906734492133033 : ℝ) /
          504000000000000000000000000000000000000000000 * s ^ 5 * u ^ 2
      + (5254528019723748353432068446670088127623268613 : ℝ) /
          2520000000000000000000000000000000000000000000 * s ^ 6 * u
      + (48149314792576296404642194969360373433285593 : ℝ) /
          120000000000000000000000000000000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      0
    := by positivity
  have hm : (0 : ℝ) ≤
      (1336345321022551902693526515956279 : ℝ) / 480000000000000000000000000000000 * u ^ 7
      + (1238275125892802880464429909898028783 : ℝ) / 50400000000000000000000000000000000 * s * u ^
          6
      + (4607187149890314489924219634504577503 : ℝ) / 50400000000000000000000000000000000 * s ^ 2 *
          u ^ 5
      + (207900864091562131701170141293150691 : ℝ) / 1120000000000000000000000000000000 * s ^ 3 * u
          ^ 4
      + (2233598285256657718355663467908519937 : ℝ) / 10080000000000000000000000000000000 * s ^ 4 *
          u ^ 3
      + (1560023254264759849338797506747210193 : ℝ) / 10080000000000000000000000000000000 * s ^ 5 *
          u ^ 2
      + (325212977422998400994376419916538597 : ℝ) / 5600000000000000000000000000000000 * s ^ 6 * u
      + (64032835540436940960524462235081859 : ℝ) / 7200000000000000000000000000000000 * s ^ 7
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  subst hsu
  unfold st7F_t23; ring

private theorem st7F_t23_nonneg_1 {v : ℝ} (h0 : (2 : ℝ) ≤ v) : 0 ≤ st7F_t23 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (2 : ℝ) + s := ⟨v - (2 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (48149314792576296404642194969360373433285593 : ℝ) /
          937500000000000000000000000000000000000000
      + (911710627392483609025167106912943383534856779 : ℝ) /
          19687500000000000000000000000000000000000000 * s
      + (1713251449370214515466912063689120951 : ℝ) / 18750000000000000000000000000000000 * s ^ 2
      + (316340460136869840075906736317259099 : ℝ) / 5625000000000000000000000000000000 * s ^ 3
      + (377065847202321356554117447 : ℝ) / 23437500000000000000000000 * s ^ 4
      + (38970604476899589122538357 : ℝ) / 15625000000000000000000000 * s ^ 5
      + (161172460568760757 : ℝ) / 781250000000000000 * s ^ 6
      + (551334524465093 : ℝ) / 78125000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (124484887526387173501872569 : ℝ) / 562500000000000000000000 * s ^ 2
      + (6841380613607606378941127 : ℝ) / 56250000000000000000000 * s ^ 3
      + (18477158092357993 : ℝ) / 703125000000000 * s ^ 4
      + (1424161817400283 : ℝ) / 468750000000000 * s ^ 5 + (4425883 : ℝ) / 23437500 * s ^ 6
      + (81869 : ℝ) / 16406250 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (64032835540436940960524462235081859 : ℝ) / 56250000000000000000000000000000
      + (105346072337212249058155435135081859 : ℝ) / 393750000000000000000000000000000 * s
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t23; ring

theorem st7F_t23_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t23 v := by
  rcases le_total v ((2 : ℝ)) with h0 | h0
  · exact st7F_t23_nonneg_0 hv h0
  exact st7F_t23_nonneg_1 h0

/-- Condition polynomial: spin-4 tail, `p = 7 + v`, cubic Bernstein coefficient `B0`. -/
def st7F_t40 (v : ℝ) : ℝ :=
  (
    (-168001089497703990009035751186271615889 : ℝ) / 187500000000000000000000000000000000
    + (7196025233908691098717434819953 : ℝ) / 14062500000000000000000000000 * v
    + (3161334732182857588940401658093 : ℝ) / 9375000000000000000000000000 * v ^ 2
    + (1612173329954110576919 : ℝ) / 28125000000000000000 * v ^ 3
    + (519005651011230082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (82484335801 : ℝ) / 375000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (14231568171037397301848426388306047 : ℝ) / 18750000000000000000000000000000
    - (108895024806930766933329788635081859 : ℝ) / 393750000000000000000000000000000 * v
    - (114559008714200997199655633 : ℝ) / 562500000000000000000000 * v ^ 2
    - (8968927868532430771412173 : ℝ) / 562500000000000000000000 * v ^ 3
    + (3735838703993333 : ℝ) / 750000000000000 * v ^ 4
    + (10682076150282857 : ℝ) / 11250000000000000 * v ^ 5 + (64864303 : ℝ) / 1125000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t40_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t40 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (332636777150390409583651414975784604878265139 : ℝ) /
          1875000000000000000000000000000000000000000
      + (263821586620973995251546370098291368559428531 : ℝ) /
          2187500000000000000000000000000000000000000 * s
      + (1383459005726989989567535131570805673 : ℝ) / 28125000000000000000000000000000000 * s ^ 2
      + (325991452789928371909674322639552471 : ℝ) / 9375000000000000000000000000000000 * s ^ 3
      + (2622993430626700786831903763 : ℝ) / 225000000000000000000000000 * s ^ 4
      + (195347411555879274234569901 : ℝ) / 125000000000000000000000000 * s ^ 5
      + (9762371528777707811 : ℝ) / 112500000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (14231568171037397301848426388306047 : ℝ) / 18750000000000000000000000000000
      + (3735838703993333 : ℝ) / 750000000000000 * s ^ 4
      + (10682076150282857 : ℝ) / 11250000000000000 * s ^ 5 + (64864303 : ℝ) / 1125000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      (108895024806930766933329788635081859 : ℝ) / 393750000000000000000000000000000 * s
      + (114559008714200997199655633 : ℝ) / 562500000000000000000000 * s ^ 2
      + (8968927868532430771412173 : ℝ) / 562500000000000000000000 * s ^ 3
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t40; ring

theorem st7F_t40_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t40 v := by
  exact st7F_t40_nonneg_0 hv

/-- Condition polynomial: spin-4 tail, `p = 7 + v`, cubic Bernstein coefficient `B1`. -/
def st7F_t41 (v : ℝ) : ℝ :=
  (
    (-168001089497703990009035751186271615889 : ℝ) / 62500000000000000000000000000000000
    + (138289632919582235550302332237 : ℝ) / 1875000000000000000000000000 * v
    + (405280548374226113787287772533 : ℝ) / 1757812500000000000000000000 * v ^ 2
    + (427766363499960127307 : ℝ) / 18750000000000000000 * v ^ 3
    + (9548803849551705077 : ℝ) / 22500000000000000000 * v ^ 4
    - (12415408019 : ℝ) / 750000000000 * v ^ 5 - (225951771 : ℝ) / 62500000000 * v ^ 6
  ) + (
    (14231568171037397301848426388306047 : ℝ) / 6250000000000000000000000000000
    + (32861142740523569547084909664918141 : ℝ) / 131250000000000000000000000000000 * v
    + (14683209086473021352561303 : ℝ) / 562500000000000000000000 * v ^ 2
    + (10544905744814446024146731 : ℝ) / 140625000000000000000000 * v ^ 3
    + (239194034415801017 : ℝ) / 11250000000000000 * v ^ 4
    + (5017908549713293 : ℝ) / 2250000000000000 * v ^ 5 + (7546973 : ℝ) / 75000000 * v ^ 6
    + (1186189 : ℝ) / 656250000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t41_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t41 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (332636777150390409583651414975784604878265139 : ℝ) /
          625000000000000000000000000000000000000000
      + (802184972042795119095036582895478959972113631 : ℝ) /
          1875000000000000000000000000000000000000000 * s
      + (15045496890895692131783488324999896811 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (604033214815987227374971049570003749 : ℝ) / 4687500000000000000000000000000000 * s ^ 3
      + (34304584943359819060713893029 : ℝ) / 1125000000000000000000000000 * s ^ 4
      + (235304936722663877855786147 : ℝ) / 75000000000000000000000000 * s ^ 5
      + (346729648208006867 : ℝ) / 2500000000000000000 * s ^ 6
      + (7988212244448133 : ℝ) / 3125000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (14231568171037397301848426388306047 : ℝ) / 6250000000000000000000000000000
      + (32861142740523569547084909664918141 : ℝ) / 131250000000000000000000000000000 * s
      + (14683209086473021352561303 : ℝ) / 562500000000000000000000 * s ^ 2
      + (10544905744814446024146731 : ℝ) / 140625000000000000000000 * s ^ 3
      + (239194034415801017 : ℝ) / 11250000000000000 * s ^ 4
      + (5017908549713293 : ℝ) / 2250000000000000 * s ^ 5 + (7546973 : ℝ) / 75000000 * s ^ 6
      + (1186189 : ℝ) / 656250000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t41; ring

theorem st7F_t41_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t41 v := by
  exact st7F_t41_nonneg_0 hv

/-- Condition polynomial: spin-4 tail, `p = 7 + v`, cubic Bernstein coefficient `B2`. -/
def st7F_t42 (v : ℝ) : ℝ :=
  (
    (-168001089497703990009035751186271615889 : ℝ) / 62500000000000000000000000000000000
    - (135512022277307915020123399141 : ℝ) / 97656250000000000000000000 * v
    - (17944596748094642488230156201781 : ℝ) / 28125000000000000000000000000 * v ^ 2
    - (10531132687870786885649 : ℝ) / 56250000000000000000 * v ^ 3
    - (64665863362963382629 : ℝ) / 2343750000000000000 * v ^ 4
    - (13483449553 : ℝ) / 6250000000 * v ^ 5 - (1175635453 : ℝ) / 15625000000 * v ^ 6
  ) + (
    (14231568171037397301848426388306047 : ℝ) / 6250000000000000000000000000000
    + (174617310287977906027499607964918141 : ℝ) / 131250000000000000000000000000000 * v
    + (81243727303958527490817901 : ℝ) / 112500000000000000000000 * v ^ 2
    + (144206402845217261857410367 : ℝ) / 562500000000000000000000 * v ^ 3
    + (53812234913362891 : ℝ) / 1125000000000000 * v ^ 4
    + (7563251977207 : ℝ) / 1562500000000 * v ^ 5 + (4232473 : ℝ) / 15625000 * v ^ 6
    + (1151123 : ℝ) / 164062500 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t42_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t42 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (332636777150390409583651414975784604878265139 : ℝ) /
          625000000000000000000000000000000000000000
      + (308657192824414510856940320563530048424037877 : ℝ) /
          625000000000000000000000000000000000000000 * s
      + (4311759401836945501260853643105198537 : ℝ) / 11250000000000000000000000000000000 * s ^ 2
      + (9862732380559013875149543809803908979 : ℝ) / 56250000000000000000000000000000000 * s ^ 3
      + (500693089129953319286133463 : ℝ) / 12500000000000000000000000 * s ^ 4
      + (732519113353785751290059 : ℝ) / 156250000000000000000000 * s ^ 5
      + (480998526596484101 : ℝ) / 1562500000000000000 * s ^ 6
      + (7752065516933531 : ℝ) / 781250000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (14231568171037397301848426388306047 : ℝ) / 6250000000000000000000000000000
      + (174617310287977906027499607964918141 : ℝ) / 131250000000000000000000000000000 * s
      + (81243727303958527490817901 : ℝ) / 112500000000000000000000 * s ^ 2
      + (144206402845217261857410367 : ℝ) / 562500000000000000000000 * s ^ 3
      + (53812234913362891 : ℝ) / 1125000000000000 * s ^ 4
      + (7563251977207 : ℝ) / 1562500000000 * s ^ 5 + (4232473 : ℝ) / 15625000 * s ^ 6
      + (1151123 : ℝ) / 164062500 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t42; ring

theorem st7F_t42_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t42 v := by
  exact st7F_t42_nonneg_0 hv

/-- Condition polynomial: spin-4 tail, `p = 7 + v`, cubic Bernstein coefficient `B3`. -/
def st7F_t43 (v : ℝ) : ℝ :=
  (
    (-168001089497703990009035751186271615889 : ℝ) / 187500000000000000000000000000000000
    - (26709756441841030861615204296257 : ℝ) / 28125000000000000000000000000 * v
    - (498169377517789584733518519601 : ℝ) / 937500000000000000000000000 * v ^ 2
    - (2120354286133092778433 : ℝ) / 14062500000000000000 * v ^ 3
    - (7054321755567835581 : ℝ) / 312500000000000000 * v ^ 4
    - (28165027429 : ℝ) / 15625000000 * v ^ 5 - (474656649 : ℝ) / 7812500000 * v ^ 6
  ) + (
    (14231568171037397301848426388306047 : ℝ) / 18750000000000000000000000000000
    + (316373477835432242507914306264918141 : ℝ) / 393750000000000000000000000000000 * v
    + (276976418719118618901872569 : ℝ) / 562500000000000000000000 * v ^ 2
    + (9117326507992704698941127 : ℝ) / 56250000000000000000000 * v ^ 3
    + (20839234942357993 : ℝ) / 703125000000000 * v ^ 4
    + (1476359697400283 : ℝ) / 468750000000000 * v ^ 5 + (4425883 : ℝ) / 23437500 * v ^ 6
    + (81869 : ℝ) / 16406250 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t43_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t43 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (332636777150390409583651414975784604878265139 : ℝ) /
          1875000000000000000000000000000000000000000
      + (1049758184903691946046605340485701330572113631 : ℝ) /
          5625000000000000000000000000000000000000000 * s
      + (3093406043285858120790017050289120951 : ℝ) / 18750000000000000000000000000000000 * s ^ 2
      + (441242965562642407652896958157259099 : ℝ) / 5625000000000000000000000000000000 * s ^ 3
      + (453296824495661627704117447 : ℝ) / 23437500000000000000000000 * s ^ 4
      + (41431236137664981642538357 : ℝ) / 15625000000000000000000000 * s ^ 5
      + (161172460568760757 : ℝ) / 781250000000000000 * s ^ 6
      + (551334524465093 : ℝ) / 78125000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (14231568171037397301848426388306047 : ℝ) / 18750000000000000000000000000000
      + (316373477835432242507914306264918141 : ℝ) / 393750000000000000000000000000000 * s
      + (276976418719118618901872569 : ℝ) / 562500000000000000000000 * s ^ 2
      + (9117326507992704698941127 : ℝ) / 56250000000000000000000 * s ^ 3
      + (20839234942357993 : ℝ) / 703125000000000 * s ^ 4
      + (1476359697400283 : ℝ) / 468750000000000 * s ^ 5 + (4425883 : ℝ) / 23437500 * s ^ 6
      + (81869 : ℝ) / 16406250 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t43; ring

theorem st7F_t43_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t43 v := by
  exact st7F_t43_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` tail, `p = 9 + v`, cubic Bernstein coefficient `B0`. -/
def st7F_t60 (v : ℝ) : ℝ :=
  (
    (-11124241122204973774834024519867454847667 : ℝ) / 562500000000000000000000000000000000
    - (6073058430091537171599795025721 : ℝ) / 1562500000000000000000000000 * v
    + (5442123613866299504177204974279 : ℝ) / 28125000000000000000000000000 * v ^ 2
    + (237608901281730082417 : ℝ) / 3125000000000000000 * v ^ 3
    + (714839701273230082417 : ℝ) / 112500000000000000000 * v ^ 4
    + (35350429629 : ℝ) / 125000000000 * v ^ 5 + (11783476543 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (106627736158677463561281286852131163 : ℝ) / 6250000000000000000000000000000
    + (2013816406963536820330828589764918141 : ℝ) / 393750000000000000000000000000000 * v
    + (25465096697375790685763481 : ℝ) / 62500000000000000000000 * v ^ 2
    + (29788169151429069228587827 : ℝ) / 562500000000000000000000 * v ^ 3
    + (3791172210282857 : ℝ) / 250000000000000 * v ^ 4
    + (18802625190282857 : ℝ) / 11250000000000000 * v ^ 5 + (9266329 : ℝ) / 125000000 * v ^ 6
    + (9266329 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t60_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t60 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (24472540318320806049411682734018681430779022679 : ℝ) /
          5625000000000000000000000000000000000000000
      + (6274075002228522448245597120874267643024037877 : ℝ) /
          1875000000000000000000000000000000000000000 * s
      + (43296023832575703907032543885993628973 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (2829881168094468626839817955536242333 : ℝ) / 18750000000000000000000000000000000 * s ^ 3
      + (6255053843902499513814161981 : ℝ) / 225000000000000000000000000 * s ^ 4
      + (992415540628927276863709703 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (12383285157814195757 : ℝ) / 112500000000000000000 * s ^ 6
      + (62402705453249713 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (106627736158677463561281286852131163 : ℝ) / 6250000000000000000000000000000
      + (2013816406963536820330828589764918141 : ℝ) / 393750000000000000000000000000000 * s
      + (25465096697375790685763481 : ℝ) / 62500000000000000000000 * s ^ 2
      + (29788169151429069228587827 : ℝ) / 562500000000000000000000 * s ^ 3
      + (3791172210282857 : ℝ) / 250000000000000 * s ^ 4
      + (18802625190282857 : ℝ) / 11250000000000000 * s ^ 5 + (9266329 : ℝ) / 125000000 * s ^ 6
      + (9266329 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t60; ring

theorem st7F_t60_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t60 v := by
  exact st7F_t60_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` tail, `p = 9 + v`, cubic Bernstein coefficient `B1`. -/
def st7F_t61 (v : ℝ) : ℝ :=
  (
    (-11124241122204973774834024519867454847667 : ℝ) / 187500000000000000000000000000000000
    - (5179599133595451055903607899229 : ℝ) / 187500000000000000000000000 * v
    - (157905784093612948375592406201781 : ℝ) / 28125000000000000000000000000 * v ^ 2
    - (5604494727318087867577 : ℝ) / 9375000000000000000 * v ^ 3
    - (3676552025358173196481 : ℝ) / 112500000000000000000 * v ^ 4
    - (125867075833 : ℝ) / 125000000000 * v ^ 5 - (17206319047 : ℝ) / 750000000000 * v ^ 6
  ) + (
    (319883208476032390683843860556393489 : ℝ) / 6250000000000000000000000000000
    + (3726260201433353753596330116964918141 : ℝ) / 131250000000000000000000000000000 * v
    + (1377826809533673017723399531 : ℝ) / 187500000000000000000000 * v ^ 2
    + (594232114413544194707410367 : ℝ) / 562500000000000000000000 * v ^ 3
    + (302490814103393809 : ℝ) / 3750000000000000 * v ^ 4
    + (31135779066284359 : ℝ) / 11250000000000000 * v ^ 5 + (650661 : ℝ) / 25000000 * v ^ 6
    + (223183 : ℝ) / 2625000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t61_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t61 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (24472540318320806049411682734018681430779022679 : ℝ) /
          1875000000000000000000000000000000000000000
      + (23485833146711446469676452631588223664272113631 : ℝ) /
          1875000000000000000000000000000000000000000 * s
      + (268750840004626262308422287009127174541 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (5601127019559449854666441277250434331 : ℝ) / 6250000000000000000000000000000000 * s ^ 3
      + (91570463285626866875058010199 : ℝ) / 1125000000000000000000000000 * s ^ 4
      + (1090153473517509190026732361 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (103988892741567971 : ℝ) / 7500000000000000000 * s ^ 6
      + (1502992502335351 : ℝ) / 12500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (319883208476032390683843860556393489 : ℝ) / 6250000000000000000000000000000
      + (3726260201433353753596330116964918141 : ℝ) / 131250000000000000000000000000000 * s
      + (1377826809533673017723399531 : ℝ) / 187500000000000000000000 * s ^ 2
      + (594232114413544194707410367 : ℝ) / 562500000000000000000000 * s ^ 3
      + (302490814103393809 : ℝ) / 3750000000000000 * s ^ 4
      + (31135779066284359 : ℝ) / 11250000000000000 * s ^ 5 + (650661 : ℝ) / 25000000 * s ^ 6
      + (223183 : ℝ) / 2625000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t61; ring

theorem st7F_t61_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t61 v := by
  exact st7F_t61_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` tail, `p = 9 + v`, cubic Bernstein coefficient `B2`. -/
def st7F_t62 (v : ℝ) : ℝ :=
  (
    (-11124241122204973774834024519867454847667 : ℝ) / 187500000000000000000000000000000000
    - (204322430808948718250782239729961 : ℝ) / 4687500000000000000000000000 * v
    - (377236433529629155702100427326399 : ℝ) / 28125000000000000000000000000 * v ^ 2
    - (1395759704027619988973 : ℝ) / 625000000000000000 * v ^ 3
    - (24306236652974913319057 : ℝ) / 112500000000000000000 * v ^ 4
    - (1456062556069 : ℝ) / 125000000000 * v ^ 5 - (8123713817 : ℝ) / 30000000000 * v ^ 6
  ) + (
    (319883208476032390683843860556393489 : ℝ) / 6250000000000000000000000000000
    + (5438703995903170686861831644164918141 : ℝ) / 131250000000000000000000000000000 * v
    + (2746433192532925861674927733 : ℝ) / 187500000000000000000000 * v ^ 2
    + (1646216781664436133729057253 : ℝ) / 562500000000000000000000 * v ^ 3
    + (451623530962241619 : ℝ) / 1250000000000000 * v ^ 4
    + (313609980320144311 : ℝ) / 11250000000000000 * v ^ 5 + (155456963 : ℝ) / 125000000 * v ^ 6
    + (63959177 : ℝ) / 2625000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t62_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t62 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (24472540318320806049411682734018681430779022679 : ℝ) /
          1875000000000000000000000000000000000000000
      + (28149441286737325594616113900553644399472113631 : ℝ) /
          1875000000000000000000000000000000000000000 * s
      + (410740053647702038503319566606673462163 : ℝ) / 56250000000000000000000000000000000 * s ^ 2
      + (35730612186869357751420659004893878987 : ℝ) / 18750000000000000000000000000000000 * s ^ 3
      + (331760543785257609379429649327 : ℝ) / 1125000000000000000000000000 * s ^ 4
      + (10415528580570895971059972569 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (55800161360585384693 : ℝ) / 37500000000000000000 * s ^ 6
      + (430723502625825569 : ℝ) / 12500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (319883208476032390683843860556393489 : ℝ) / 6250000000000000000000000000000
      + (5438703995903170686861831644164918141 : ℝ) / 131250000000000000000000000000000 * s
      + (2746433192532925861674927733 : ℝ) / 187500000000000000000000 * s ^ 2
      + (1646216781664436133729057253 : ℝ) / 562500000000000000000000 * s ^ 3
      + (451623530962241619 : ℝ) / 1250000000000000 * s ^ 4
      + (313609980320144311 : ℝ) / 11250000000000000 * s ^ 5 + (155456963 : ℝ) / 125000000 * s ^ 6
      + (63959177 : ℝ) / 2625000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t62; ring

theorem st7F_t62_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t62 v := by
  exact st7F_t62_nonneg_0 hv

/-- Condition polynomial: spins `ℓ ≥ 6` tail, `p = 9 + v`, cubic Bernstein coefficient `B3`. -/
def st7F_t63 (v : ℝ) : ℝ :=
  (
    (-11124241122204973774834024519867454847667 : ℝ) / 562500000000000000000000000000000000
    - (93051627759337053367991427326399 : ℝ) / 4687500000000000000000000000 * v
    - (71296175274049969274110272050113 : ℝ) / 9375000000000000000000000000 * v ^ 2
    - (13889129488041421719767 : ℝ) / 9375000000000000000 * v ^ 3
    - (17725011002714710040159 : ℝ) / 112500000000000000000 * v ^ 4
    - (1092082650271 : ℝ) / 125000000000 * v ^ 5 - (444494902423 : ℝ) / 2250000000000 * v ^ 6
  ) + (
    (106627736158677463561281286852131163 : ℝ) / 6250000000000000000000000000000
    + (7151147790372987620127333171364918141 : ℝ) / 393750000000000000000000000000000 * v
    + (289000334618276043201763729 : ℝ) / 37500000000000000000000 * v ^ 2
    + (109346282302480112027803857 : ℝ) / 62500000000000000000000 * v ^ 3
    + (874148872337573903 : ℝ) / 3750000000000000 * v ^ 4
    + (206333205644142809 : ℝ) / 11250000000000000 * v ^ 5 + (98676587 : ℝ) / 125000000 * v ^ 6
    + (112563551 : ℝ) / 7875000000 * v ^ 7
  ) * Real.sqrt 2

private theorem st7F_t63_nonneg_0 {v : ℝ} (h0 : (0 : ℝ) ≤ v) : 0 ≤ st7F_t63 v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ v = (0 : ℝ) + s := ⟨v - (0 : ℝ), by linarith, by ring⟩
  have h0 : (0 : ℝ) ≤
      (24472540318320806049411682734018681430779022679 : ℝ) /
          5625000000000000000000000000000000000000000
      + (10937683142254401573185258389839688378224037877 : ℝ) /
          1875000000000000000000000000000000000000000 * s
      + (12352349165043432006795321565569327773 : ℝ) / 3750000000000000000000000000000000 * s ^ 2
      + (18613439651988982095541153128678818327 : ℝ) / 18750000000000000000000000000000000 * s ^ 3
      + (193619847209924521167842449033 : ℝ) / 1125000000000000000000000000 * s ^ 4
      + (6450392642161166414696949911 : ℝ) / 375000000000000000000000000 * s ^ 5
      + (103370045740254908071 : ℝ) / 112500000000000000000 * s ^ 6
      + (758042383108224647 : ℝ) / 37500000000000000000 * s ^ 7
    := by positivity
  have hp : (0 : ℝ) ≤
      (106627736158677463561281286852131163 : ℝ) / 6250000000000000000000000000000
      + (7151147790372987620127333171364918141 : ℝ) / 393750000000000000000000000000000 * s
      + (289000334618276043201763729 : ℝ) / 37500000000000000000000 * s ^ 2
      + (109346282302480112027803857 : ℝ) / 62500000000000000000000 * s ^ 3
      + (874148872337573903 : ℝ) / 3750000000000000 * s ^ 4
      + (206333205644142809 : ℝ) / 11250000000000000 * s ^ 5 + (98676587 : ℝ) / 125000000 * s ^ 6
      + (112563551 : ℝ) / 7875000000 * s ^ 7
    := by positivity
  have hm : (0 : ℝ) ≤
      0
    := by positivity
  refine le_of_le_of_eq (st7_qsqrt2_nonneg h0 hp hm) ?_
  unfold st7F_t63; ring

theorem st7F_t63_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ st7F_t63 v := by
  exact st7F_t63_nonneg_0 hv


end St7Conditions

/-! ## E. Positivity of `st7Alpha` on every unitary block -/

section St7Positivity

private lemma st7_hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- Reduction of a paired condition with an exact rational `b_2 = N / D_n` to its cleared form. -/
theorem st7_pair_of_scaled {X R Z b Dn N : ℝ} (hDn : 0 < Dn) (hb : b * Dn = N)
    (h : 0 ≤ Dn * X + N * (R * Z)) : 0 ≤ X + b * R * Z := by
  have e : Dn * (X + b * R * Z) = Dn * X + N * (R * Z) := by rw [← hb]; ring
  exact nonneg_of_mul_nonneg_right (by rw [e]; exact h) hDn

/-- Scalars: paired leading term with the exact `b_2(Δ, 0)`, for every `Δ > 1/2`. -/
theorem st7_scalar_pair {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    0 ≤ (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) Δ j) +
      casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 2)
            j) := by
  have hDn : 0 < (Δ + 1) * (2 * Δ - 1) := by nlinarith
  refine st7_pair_of_scaled (Dn := (Δ + 1) * (2 * Δ - 1))
    (N := (Δ + 1) * (2 * Δ - 1) + (Δ - 1) ^ 2) hDn ?_ ?_
  · rw [casimir3d_b2_scalar_exact hΔ, add_mul, one_mul, div_mul_cancel₀ _ hDn.ne']
  · obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Δ = 1 / 2 + v := ⟨Δ - 1 / 2, by linarith, by ring⟩
    refine le_of_le_of_eq (st7F_scP_nonneg hv) ?_
    rw [st7_dot_eq, st7_dot_eq, rhoCoord_half_sq_eq]
    simp only [casimir3d, Nat.cast_zero, zero_mul, add_zero]
    linear_combination (norm := skip)
      (12 * ((1 / 2 + v + 1) * (2 * (1 / 2 + v) - 1) + (1 / 2 + v - 1) ^ 2) *
        (st7PhiB_c0 (1 / 2 + v + 2) + st7PhiB_c1 (1 / 2 + v + 2) * ((1 / 2 + v) * (1 / 2 + v - 3)) +
          st7PhiB_c2 (1 / 2 + v + 2) * ((1 / 2 + v) * (1 / 2 + v - 3)) ^ 2 +
          st7PhiB_c3 (1 / 2 + v + 2) * ((1 / 2 + v) * (1 / 2 + v - 3)) ^ 3)) * st7_hs2
    unfold st7F_scP st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
      st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
    ring

/-- Spin `2`: paired leading term with the exact `b_2(Δ, 2)`, for every `Δ ≥ 3`. -/
theorem st7_spin2_pair {Δ : ℝ} (hΔ : 3 ≤ Δ) :
    0 ≤ (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) Δ j) +
      casimir3d_b2 Δ 2 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) (Δ + 2)
            j) := by
  have hDn : 0 < (Δ + 2 + 1) * (2 * Δ - 1) * (Δ - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine st7_pair_of_scaled (Dn := (Δ + 2 + 1) * (2 * Δ - 1) * (Δ - 2))
    (N := (Δ + 2 + 1) * (2 * Δ - 1) * (Δ - 2) + (Δ - 2 - 1) * (Δ - 1) * (Δ + 2)) hDn ?_ ?_
  · rw [casimir3d_b2_closed_form Δ 2 (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)]
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ hDn.ne']
  · obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Δ = 3 + v := ⟨Δ - 3, by linarith, by ring⟩
    refine le_of_le_of_eq (st7F_s2P_nonneg hv) ?_
    rw [st7_dot_eq, st7_dot_eq, rhoCoord_half_sq_eq]
    simp only [casimir3d, Nat.cast_ofNat]
    linear_combination (norm := skip)
      (12 * ((3 + v + 2 + 1) * (2 * (3 + v) - 1) * (3 + v - 2) +
          (3 + v - 2 - 1) * (3 + v - 1) * (3 + v + 2)) *
        (st7PhiB_c0 (3 + v + 2) +
          st7PhiB_c1 (3 + v + 2) * ((3 + v) * (3 + v - 3) + 2 * (2 + 1)) +
          st7PhiB_c2 (3 + v + 2) * ((3 + v) * (3 + v - 3) + 2 * (2 + 1)) ^ 2 +
          st7PhiB_c3 (3 + v + 2) * ((3 + v) * (3 + v - 3) + 2 * (2 + 1)) ^ 3)) * st7_hs2
    unfold st7F_s2P st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
      st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
    ring

/-- Spin `4`: paired leading term with the exact `b_2(Δ, 4)`, for every `Δ ≥ 5`. -/
theorem st7_spin4_pair {Δ : ℝ} (hΔ : 5 ≤ Δ) :
    0 ≤ (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) Δ j) +
      casimir3d_b2 Δ 4 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) (Δ + 2)
            j) := by
  have hDn : 0 < (Δ + 4 + 1) * (2 * Δ - 1) * (Δ - 4) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine st7_pair_of_scaled (Dn := (Δ + 4 + 1) * (2 * Δ - 1) * (Δ - 4))
    (N := (Δ + 4 + 1) * (2 * Δ - 1) * (Δ - 4) + (Δ - 4 - 1) * (Δ - 1) * (Δ + 4)) hDn ?_ ?_
  · rw [casimir3d_b2_closed_form Δ 4 (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)]
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ hDn.ne']
  · obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ Δ = 5 + v := ⟨Δ - 5, by linarith, by ring⟩
    refine le_of_le_of_eq (st7F_s4P_nonneg hv) ?_
    rw [st7_dot_eq, st7_dot_eq, rhoCoord_half_sq_eq]
    simp only [casimir3d, Nat.cast_ofNat]
    linear_combination (norm := skip)
      (12 * ((5 + v + 4 + 1) * (2 * (5 + v) - 1) * (5 + v - 4) +
          (5 + v - 4 - 1) * (5 + v - 1) * (5 + v + 4)) *
        (st7PhiB_c0 (5 + v + 2) +
          st7PhiB_c1 (5 + v + 2) * ((5 + v) * (5 + v - 3) + 4 * (4 + 1)) +
          st7PhiB_c2 (5 + v + 2) * ((5 + v) * (5 + v - 3) + 4 * (4 + 1)) ^ 2 +
          st7PhiB_c3 (5 + v + 2) * ((5 + v) * (5 + v - 3) + 4 * (4 + 1)) ^ 3)) * st7_hs2
    unfold st7F_s4P st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
      st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
    ring

/-- Scalars: every tail term is nonnegative, for every `Δ > 1/2`. -/
theorem st7_scalar_tail {Δ t : ℝ} (hΔ : 1 / 2 < Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 2 + t)
        j := by
  rw [st7_dot_eq]
  have hC : casimir3d Δ 0 = Δ * (Δ - 3) := by simp [casimir3d]
  rw [hC]
  rcases le_total Δ (3 / 2) with h | h
  · obtain ⟨q, hq, hp⟩ : ∃ q : ℝ, 0 ≤ q ∧ Δ + 2 + t = 5 / 2 + q :=
      ⟨Δ - 1 / 2 + t, by linarith, by ring⟩
    rw [hp]
    refine cubic_bernstein_nonneg (L := -9 / 4) (U := -5 / 4)
      (by nlinarith [sq_nonneg (Δ - 3 / 2)])
      (by nlinarith [mul_nonneg (sub_nonneg.2 hΔ.le) (sub_nonneg.2 h)]) ?_ ?_ ?_ ?_
    · exact le_of_le_of_eq (st7F_t0a0_nonneg hq) (by
        unfold st7F_t0a0 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0a1_nonneg hq) (by
        unfold st7F_t0a1 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0a2_nonneg hq) (by
        unfold st7F_t0a2 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0a3_nonneg hq) (by
        unfold st7F_t0a3 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
  · obtain ⟨q, hq, hp, hqd⟩ : ∃ q : ℝ, 0 ≤ q ∧ Δ + 2 + t = 7 / 2 + q ∧ q = Δ - 3 / 2 + t :=
      ⟨Δ - 3 / 2 + t, by linarith, by ring, rfl⟩
    rw [hp]
    refine cubic_bernstein_nonneg (L := -9 / 4) (U := q ^ 2 - 9 / 4)
      (by nlinarith [sq_nonneg (Δ - 3 / 2)])
      (by rw [hqd]; nlinarith [mul_nonneg (sub_nonneg.2 h) ht, sq_nonneg t]) ?_ ?_ ?_ ?_
    · exact le_of_le_of_eq (st7F_t0b0_nonneg hq) (by
        unfold st7F_t0b0 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0b1_nonneg hq) (by
        unfold st7F_t0b1 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0b2_nonneg hq) (by
        unfold st7F_t0b2 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)
    · exact le_of_le_of_eq (st7F_t0b3_nonneg hq) (by
        unfold st7F_t0b3 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
          st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
        ring)

/-- Spin `2`: every tail term is nonnegative, for every `Δ ≥ 3`. -/
theorem st7_spin2_tail {Δ t : ℝ} (hΔ : 3 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) (Δ + 2 + t)
        j := by
  rw [st7_dot_eq]
  have hC : casimir3d Δ 2 = Δ * (Δ - 3) + 6 := by unfold casimir3d; push_cast; ring
  rw [hC]
  obtain ⟨q, hq, hp, hqd⟩ : ∃ q : ℝ, 0 ≤ q ∧ Δ + 2 + t = 5 + q ∧ q = Δ - 3 + t :=
    ⟨Δ - 3 + t, by linarith, by ring, rfl⟩
  rw [hp]
  refine cubic_bernstein_nonneg (L := 6) (U := (3 + q) * (3 + q - 3) + 6)
    (by nlinarith) (by rw [hqd]; nlinarith [mul_nonneg (sub_nonneg.2 hΔ) ht, sq_nonneg t])
    ?_ ?_ ?_ ?_
  · exact le_of_le_of_eq (st7F_t20_nonneg hq) (by
      unfold st7F_t20 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t21_nonneg hq) (by
      unfold st7F_t21 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t22_nonneg hq) (by
      unfold st7F_t22 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t23_nonneg hq) (by
      unfold st7F_t23 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)

/-- Spin `4`: every tail term is nonnegative, for every `Δ ≥ 5`. -/
theorem st7_spin4_tail {Δ t : ℝ} (hΔ : 5 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) (Δ + 2 + t)
        j := by
  rw [st7_dot_eq]
  have hC : casimir3d Δ 4 = Δ * (Δ - 3) + 20 := by unfold casimir3d; push_cast; ring
  rw [hC]
  obtain ⟨q, hq, hp, hqd⟩ : ∃ q : ℝ, 0 ≤ q ∧ Δ + 2 + t = 7 + q ∧ q = Δ - 5 + t :=
    ⟨Δ - 5 + t, by linarith, by ring, rfl⟩
  rw [hp]
  refine cubic_bernstein_nonneg (L := 30) (U := (5 + q) * (5 + q - 3) + 20)
    (by nlinarith) (by rw [hqd]; nlinarith [mul_nonneg (sub_nonneg.2 hΔ) ht, sq_nonneg t])
    ?_ ?_ ?_ ?_
  · exact le_of_le_of_eq (st7F_t40_nonneg hq) (by
      unfold st7F_t40 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t41_nonneg hq) (by
      unfold st7F_t41 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t42_nonneg hq) (by
      unfold st7F_t42 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t43_nonneg hq) (by
      unfold st7F_t43 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
/-- Spins `ℓ ≥ 6`: paired leading term with `b_2 ≥ 1`, all such spins at once. -/
theorem st7_spin6_pair {Δ : ℝ} {ℓ : ℕ} (hℓ : 6 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    0 ≤ (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ ℓ) Δ j) +
      1 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ ℓ) (Δ + 2)
            j) := by
  have hℓr : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [st7_pair_one_eq]
  set m : ℝ := (ℓ : ℝ) - 6 with hm_def
  set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
  set x : ℝ := m + s with hx_def
  have hm : 0 ≤ m := by linarith
  have hs : 0 ≤ s := by linarith
  have hx : 0 ≤ x := by linarith
  have hDx : Δ = 7 + x := by linarith
  have hℓm : (ℓ : ℝ) = 6 + m := by linarith
  have hC_lo : (7 + x) * (4 + x) + 42 ≤ casimir3d (7 + x) ℓ := by
    unfold casimir3d; rw [hℓm]; nlinarith
  have hC_hi : casimir3d (7 + x) ℓ ≤ (7 + x) * (4 + x) + (6 + x) * (7 + x) := by
    unfold casimir3d; rw [hℓm]; nlinarith
  rw [hDx]
  refine cubic_bernstein_nonneg (L := (7 + x) * (4 + x) + 42)
    (U := (7 + x) * (4 + x) + (6 + x) * (7 + x)) hC_lo hC_hi ?_ ?_ ?_ ?_
  · exact le_of_le_of_eq (st7F_r6P0_nonneg hx) (by
      unfold st7F_r6P0 st7Pc0 st7Pc1 st7Pc2 st7Pc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_r6P1_nonneg hx) (by
      unfold st7F_r6P1 st7Pc0 st7Pc1 st7Pc2 st7Pc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_r6P2_nonneg hx) (by
      unfold st7F_r6P2 st7Pc0 st7Pc1 st7Pc2 st7Pc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_r6P3_nonneg hx) (by
      unfold st7F_r6P3 st7Pc0 st7Pc1 st7Pc2 st7Pc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)

/-- Spins `ℓ ≥ 6`: every tail term is nonnegative, all such spins at once. -/
theorem st7_spin6_tail {Δ t : ℝ} {ℓ : ℕ} (hℓ : 6 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ ℓ) (Δ + 2 + t)
        j := by
  have hℓr : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [st7_dot_eq]
  set m : ℝ := (ℓ : ℝ) - 6 with hm_def
  set s : ℝ := Δ - ((ℓ : ℝ) + 1) with hs_def
  set q : ℝ := m + s + t with hq_def
  have hm : 0 ≤ m := by linarith
  have hs : 0 ≤ s := by linarith
  have hq : 0 ≤ q := by linarith
  have hp : Δ + 2 + t = 9 + q := by linarith
  have hℓm : (ℓ : ℝ) = 6 + m := by linarith
  have hΔms : Δ = 7 + m + s := by linarith
  have hC_lo : (70 : ℝ) ≤ casimir3d Δ ℓ := by
    unfold casimir3d; rw [hℓm, hΔms]; nlinarith
  have hC_hi : casimir3d Δ ℓ ≤ (7 + q) * (4 + q) + (6 + q) * (7 + q) := by
    unfold casimir3d; rw [hℓm, hΔms, hq_def]; nlinarith [mul_nonneg hm hs, mul_nonneg hm ht,
      mul_nonneg hs ht]
  rw [hp]
  refine cubic_bernstein_nonneg (L := (70 : ℝ)) (U := (7 + q) * (4 + q) + (6 + q) * (7 + q))
    hC_lo hC_hi ?_ ?_ ?_ ?_
  · exact le_of_le_of_eq (st7F_t60_nonneg hq) (by
      unfold st7F_t60 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t61_nonneg hq) (by
      unfold st7F_t61 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t62_nonneg hq) (by
      unfold st7F_t62 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)
  · exact le_of_le_of_eq (st7F_t63_nonneg hq) (by
      unfold st7F_t63 st7Tc0 st7Tc1 st7Tc2 st7Tc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
        st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
      ring)

/-- `st7Alpha` is nonnegative on every unitary scalar block (`Δ > 1/2`, no gap). -/
theorem st7Alpha_scalar_nonneg {Δ : ℝ} (B : Unitary3DBlockData7 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * B.crossingVec j := by
  have hΔ : 1 / 2 < Δ := by
    rcases B.hunit with ⟨_, h⟩ | ⟨h, _, _⟩
    · exact h
    · omega
  exact B.functional_nonneg_of_pair_and_tail st7Alpha le_rfl (st7_scalar_pair hΔ)
    (fun t ht => st7_scalar_tail hΔ ht)

/-- `st7Alpha` is nonnegative on every unitary spinning block (`ℓ ≥ 2` even, `Δ ≥ ℓ + 1`). -/
theorem st7Alpha_spinning_nonneg {Δ : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hev : Even ℓ)
    (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * B.crossingVec j := by
  rcases (show ℓ = 2 ∨ ℓ = 4 ∨ 6 ≤ ℓ by obtain ⟨k, rfl⟩ := hev; omega) with rfl | rfl | h6
  · have h3 : (3 : ℝ) ≤ Δ := by norm_num at hΔ; linarith
    exact B.functional_nonneg_of_pair_and_tail st7Alpha le_rfl (st7_spin2_pair h3)
      (fun t ht => st7_spin2_tail h3 ht)
  · have h5 : (5 : ℝ) ≤ Δ := by norm_num at hΔ; linarith
    exact B.functional_nonneg_of_pair_and_tail st7Alpha le_rfl (st7_spin4_pair h5)
      (fun t ht => st7_spin4_tail h5 ht)
  · exact B.functional_nonneg_of_pair_and_tail st7Alpha (b2_lo := 1)
      (casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)) (st7_spin6_pair h6 hΔ)
      (fun t ht => st7_spin6_tail h6 hΔ ht)

/-- `st7Alpha` is nonnegative on every unitary `Λ = 7` block. -/
theorem st7Alpha_block_nonneg {Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, st7Alpha j * B.crossingVec j := by
  rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
  · exact st7Alpha_scalar_nonneg B
  · exact st7Alpha_spinning_nonneg hl2 hev hΔ B

end St7Positivity

/-! ## F. The stress-tensor bound -/

section St7StressTensor

/-- **Quantitative pair-and-tail bound at `Λ = 7`:** under the hypotheses of
`functional_nonneg_of_pair_and_tail`, `α · V` is at least `c_0 · ρ(1/2)^Δ` times the paired
leading term. -/
theorem Unitary3DBlockData7.functional_ge_of_pair_and_tail {a Δ b2_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7 a Δ ℓ) (α : Fin 10 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ ℓ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 + t) j) :
    B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j)) ≤
      ∑ j : Fin 10, α j * B.crossingVec j := by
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
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    have h1 := hsumm_f.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    linarith
  rw [hsplit]
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
  have hr0_pos : 0 < radialPow Δ 0 := by
    unfold radialPow; rw [add_zero]; exact Real.rpow_pos_of_pos hrho_pos Δ
  have hr2_eq : radialPow (Δ + 2) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ 2 := by
    unfold radialPow
    rw [add_zero, Real.rpow_add hrho_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hf01 : B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j)) ≤
      f 0 + f 1 := by
    simp only [f, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, B.hc1_eq, hr2_eq]
    have hphi2_nn : 0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j := by
      simpa using htail 0 le_rfl
    have hterm2 : 0 ≤ (casimir3d_b2 Δ ℓ - b2_lo) * B.c 0 *
        (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j) := by
      have hdiff : 0 ≤ casimir3d_b2 Δ ℓ - b2_lo := sub_nonneg.mpr hb2
      exact mul_nonneg (mul_nonneg (mul_nonneg hdiff B.hc0_pos.le)
        (mul_nonneg hr0_pos.le (sq_nonneg _))) hphi2_nn
    linarith
  have htail_nn : 0 ≤ ∑' k : ℕ, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    simp only [f]
    have hck : 0 ≤ B.c (k + 2) := B.hck_nonneg (k + 2) (by omega)
    have hrk : 0 ≤ radialPow (Δ + 2 * ((k + 2 : ℕ) : ℝ)) 0 := by
      unfold radialPow; rw [add_zero]; exact (Real.rpow_pos_of_pos hrho_pos _).le
    have hphik : 0 ≤ ∑ j : Fin 10, α j *
        radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2 * ((k + 2 : ℕ) : ℝ)) j := by
      have hrew : Δ + 2 * ((k + 2 : ℕ) : ℝ) = Δ + 2 + (2 * (k : ℝ) + 2) := by push_cast; ring
      rw [hrew]
      exact htail (2 * (k : ℝ) + 2) (by positivity)
    exact mul_nonneg (mul_nonneg hck hrk) hphik
  linarith

/-- `ρ(1/2)³ = 99 - 70 √2 ≥ 50506334 / 10¹⁰`, as the radial factor `radialPow 3 0`. -/
theorem st7_radialPow_three_zero_ge : (50506334 : ℝ) / 10000000000 ≤ radialPow 3 0 := by
  have h : radialPow 3 0 = (3 - 2 * Real.sqrt 2) ^ 3 := by
    unfold radialPow
    rw [add_zero, rhoCoord_half_eq]
    exact_mod_cast Real.rpow_natCast (3 - 2 * Real.sqrt 2) 3
  have h99 : (3 - 2 * Real.sqrt 2) ^ 3 = 99 - 70 * Real.sqrt 2 := by
    linear_combination (36 - 8 * Real.sqrt 2) * st7_hs2
  rw [h, h99]
  linarith [st7_sqrt_two_lt]

/-- Paired leading term of the stress-tensor block (`ℓ = 2`, `Δ = 3`, `b_2 = 1`) is at least
`266339 / 10000`. -/
theorem st7Alpha_T_pair_ge :
    (266339 : ℝ) / 10000 ≤ (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma
        (casimir3d 3 2) 3 j) +
      1 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, st7Alpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 2)
            j) := by
  rw [st7_pair_one_eq]
  have hC : casimir3d 3 2 = 6 := by unfold casimir3d; norm_num
  rw [hC]
  unfold st7Pc0 st7Pc1 st7Pc2 st7Pc3 st7PhiA_c0 st7PhiA_c1 st7PhiA_c2 st7PhiA_c3
      st7PhiB_c0 st7PhiB_c1 st7PhiB_c2 st7PhiB_c3
  norm_num
  linarith [st7_sqrt_two_lt, st7_sqrt_two_gt]

/-- Exact value of `st7Alpha` on the identity block. -/
theorem st7Alpha_identity_eq :
    (∑ j : Fin 10, st7Alpha j * identity3dCrossingVec7 ising3dDeltaSigma j) =
        (-160157105582475261784087885203871963 : ℝ) / 62500000000000000000000000000000000 := by
  rw [st7_identity_eq]
  unfold st7PhiA_c0
  norm_num

/-- **Upper bound on the stress-tensor OPE coefficient at `Λ = 7`**, `Δ_σ = 51815 / 100000`: in
every unitary `Λ = 7` crossing solution, an operator of spin `2` and dimension `3` has
`p_T · c_0(T) ≤ 1905 / 100`, with no assumption on the rest of the spectrum. -/
theorem bootstrap3d_lambda7_stress_tensor_ope_bound
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma)
    (iT : S.ι) (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) :
    S.weight iT * (S.block iT).c 0 ≤ 1905 / 100 := by
  set V : S.ι → ℝ := fun i => ∑ j : Fin 10, st7Alpha j * (S.block i).crossingVec j with hV
  have hpos : ∀ i, 0 ≤ V i := fun i => st7Alpha_block_nonneg (S.block i)
  have hsumm_term : ∀ k : Fin 10,
      Summable (fun i => st7Alpha k * (S.weight i * (S.block i).crossingVec k)) :=
    fun k => (S.hsumm k).mul_left (st7Alpha k)
  have hsummV : Summable (fun i => S.weight i * V i) := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 10))) fun k _ => hsumm_term k
    refine hsum.congr fun i => ?_
    simp only [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hzero : (∑ k : Fin 10, st7Alpha k * identity3dCrossingVec7 ising3dDeltaSigma k) +
      ∑' i, S.weight i * V i = 0 := by
    have h1 : ∑ k : Fin 10, st7Alpha k *
        (identity3dCrossingVec7 ising3dDeltaSigma k +
          ∑' i, S.weight i * (S.block i).crossingVec k) = 0 := by
      simp [S.hcrossing]
    have h2 : ∑ k : Fin 10, st7Alpha k *
        (identity3dCrossingVec7 ising3dDeltaSigma k +
          ∑' i, S.weight i * (S.block i).crossingVec k) =
        (∑ k : Fin 10, st7Alpha k * identity3dCrossingVec7 ising3dDeltaSigma k) +
          ∑ k : Fin 10, ∑' i, st7Alpha k * (S.weight i * (S.block i).crossingVec k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, tsum_mul_left]
    have h3 : (∑ k : Fin 10, ∑' i, st7Alpha k * (S.weight i * (S.block i).crossingVec k)) =
        ∑' i, S.weight i * V i := by
      rw [← Summable.tsum_finsetSum fun k _ => hsumm_term k]
      congr 1; ext i
      simp only [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    linarith
  have hid := st7Alpha_identity_eq
  have hsingle : S.weight iT * V iT ≤ ∑' i, S.weight i * V i :=
    hsummV.le_tsum iT fun i _ => mul_nonneg (S.hweight_nonneg i) (hpos i)
  have hρ := st7_radialPow_three_zero_ge
  -- quantitative bound on the stress-tensor block
  have hT : (S.block iT).c 0 * radialPow 3 0 * (266339 / 10000) ≤ V iT := by
    have key : ∀ (Δ : ℝ) (ℓ : ℕ) (Bk : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ),
        Δ = 3 → ℓ = 2 →
        Bk.c 0 * radialPow 3 0 * (266339 / 10000) ≤
          ∑ j : Fin 10, st7Alpha j * Bk.crossingVec j := by
      intro Δ ℓ Bk hΔ' hℓ'
      subst hΔ' hℓ'
      have hge := Bk.functional_ge_of_pair_and_tail st7Alpha
        (b2_lo := 1) (by rw [casimir3d_b2_three_two])
        (fun t ht => st7_spin2_tail (Δ := 3) le_rfl ht)
      have hc0 : 0 ≤ Bk.c 0 * radialPow 3 0 :=
        mul_nonneg Bk.hc0_pos.le (by linarith)
      have hp := st7Alpha_T_pair_ge
      have := mul_le_mul_of_nonneg_left hp hc0
      linarith
    exact key (S.dim iT) (S.spin iT) (S.block iT) hΔ hℓ
  have hc0 : 0 < (S.block iT).c 0 := (S.block iT).hc0_pos
  have hp := S.hweight_nonneg iT
  have hchain : S.weight iT * ((S.block iT).c 0 * radialPow 3 0 * (266339 / 10000)) ≤
      (160157105582475261784087885203871963 : ℝ) / 62500000000000000000000000000000000 := by
    have := mul_le_mul_of_nonneg_left hT hp
    linarith
  have hpc : 0 ≤ S.weight iT * (S.block iT).c 0 := mul_nonneg hp hc0.le
  have hlow : S.weight iT * (S.block iT).c 0 * ((50506334 : ℝ) / 10000000000 * (266339 / 10000)) ≤
      S.weight iT * ((S.block iT).c 0 * radialPow 3 0 * (266339 / 10000)) := by
    have := mul_le_mul_of_nonneg_left hρ hpc
    nlinarith
  nlinarith

/-- **`Λ = 7` lower bound on `c_T`** at `Δ_σ = 51815 / 100000`: if a unitary `Λ = 7` crossing
solution contains a spin-2, dimension-3 operator with `p_T > 0`, then
`c_T / c_T^{free} ≥ 9 / 10` (improving `13 / 25` of `bootstrap3d_stress_tensor_cT_ratio_bound`). -/
theorem bootstrap3d_lambda7_stress_tensor_cT_ratio_bound
    (S : Unitary3DCrossingSolution7 ising3dDeltaSigma)
    (iT : S.ι) (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hpT : 0 < S.weight iT) :
    (9 : ℝ) / 10 ≤ cTRatioOverFree (51815 / 100000) (S.weight iT * (S.block iT).c 0) := by
  have hb := bootstrap3d_lambda7_stress_tensor_ope_bound S iT hℓ hΔ
  have hpos : 0 < S.weight iT * (S.block iT).c 0 := mul_pos hpT (S.block iT).hc0_pos
  unfold cTRatioOverFree
  rw [le_div_iff₀ hpos]
  nlinarith

end St7StressTensor

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
