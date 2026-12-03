/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor

/-!
# 3D bootstrap at `Λ = 7` with exact `b_4`: `c_T / c_T^{free} ≥ 913/1000`

`Bootstrap3DStressTensorLambda7` bounds the stress-tensor OPE coefficient at `Λ = 7` and gets
`c_T / c_T^{free} ≥ 9/10`, using blocks that carry the exact first radial ratio
`c_1 = b_2(Δ, ℓ) c_0`. `Bootstrap3DHighOrderB4` adds the exact second ratio
`c_2 = b_4(Δ, ℓ) c_0` (`Unitary3DCrossingSolution7B4`). This module uses it for the stress tensor:
for every `Unitary3DCrossingSolution7B4` at `Δ_σ = 51815 / 100000` and every operator of spin `2`
and dimension `3` in it,

* `p_T · c_0(T) ≤ 188 / 10` (`bootstrap3d_lambda7_b4_stress_tensor_ope_bound`),
* `c_T / c_T^{free} ≥ 913 / 1000` (`bootstrap3d_lambda7_b4_stress_tensor_cT_ratio_bound`).

There is no gap assumption: scalars are only assumed to satisfy `Δ > 1/2`, spinning operators
`Δ ≥ ℓ + 1`. The ratio is `cTRatioOverFree` of `Bootstrap3DStressTensor`, unchanged.

## Comparison

| result | hypotheses | `c_T / c_T^{free}` lower bound |
| --- | --- | --- |
| `bootstrap3d_stress_tensor_cT_ratio_bound` | `Λ = 3` | `13/25 = 0.52` |
| `bootstrap3d_lambda7_stress_tensor_cT_ratio_bound` | `Λ = 7`, `b_2` | `9/10 = 0.90` |
| float LP optimum for the `Λ = 7`, `b_2` reductions (not a proof) | `Λ = 7`, `b_2` | `≈ 0.907` |
| this module | `Λ = 7`, `b_2`, `b_4` | `913/1000 = 0.913` |
| float LP optimum for this module's reductions (not a proof) | `Λ = 7`, `b_2`, `b_4` | `≈ 0.9168` |
| numerical bootstrap estimate for 3D Ising (high `Λ`, true blocks) | — | `≈ 0.9466` |

The `b_2`-only float optimum `≈ 0.907` is the same program as this module's with the triples
replaced by pairs; it is below `0.913`, so the gain comes from `b_4`, not from a better search.

## Method

`stbAlpha · radialBasisVec3D7 a C_2 p` is an exact polynomial in `ℚ(√2)[C_2, p]`, cubic in `C_2`
(`stbRadialBasisVec3D7_dot_eq`). Positivity on every unitary block is reduced to `23`
univariate test polynomials in one variable `s ≥ 0`:

* scalars (`Δ > 1/2`) and spins `2` and `4` use the exact `(k = 0, 1, 2)` triple
  `Φ(Δ) + b_2 ρ(1/2)² Φ(Δ + 2) + b_4 ρ(1/2)⁴ Φ(Δ + 4)` with denominators cleared
  (`Unitary3DBlockData7B4.functional_nonneg_of_triple_and_tail`), and the tail from `Δ + 6` by the
  cubic Bernstein reduction in `C_2`;
* spins `ℓ ≥ 6` keep the paired `(k = 0, 1)` reduction with `b_2 ≥ 1` and the tail from `Δ + 2`,
  as in `Bootstrap3DHighOrderB4`.

Each test polynomial is certified as in the earlier `Λ = 7` modules: replace `√2` coefficientwise
by a twelve-digit rational bound, then show the rational polynomial is nonnegative on explicit
subintervals (all Bernstein coefficients nonnegative, `31` subintervals in total) and on a final
ray (all coefficients of the expansion about its left end nonnegative). No grid is used. The
stress tensor has `b_2(3, 2) = b_4(3, 2) = 1`, so the quantitative bound
`Unitary3DBlockData7B4.functional_ge_of_triple_and_tail` gives
`α · V_T ≥ c_0 · ρ(1/2)³ · m` with `m ≥ 292559 / 10000`, and crossing gives
`p_T · c_0 · ρ(1/2)³ · m ≤ -α · V_id`.

The functional was found by a floating-point linear program over exactly these reductions (the
program is not part of the proof).

## Scope

Every theorem is conditional on the unitary `Λ = 7` crossing-solution hypotheses packaged in
`Unitary3DCrossingSolution7B4`, exactly as in `Bootstrap3DHighOrderB4`; `casimir3d_b4` enters
only through its hypothesis `hc2_eq`. Nothing here derives conformal invariance or the scaling
limit of the lattice Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. The functional `stbAlpha` as an exact element of `ℚ(√2)[C_2, p]` -/

section StbPhi

/-- The `Λ = 7` stress-tensor functional of this module (six-decimal rational entries). -/
def stbAlpha : Fin 10 → ℝ
  | ⟨0, _⟩ => (1 : ℝ)
  | ⟨1, _⟩ => (1016221 : ℝ) / 1000000
  | ⟨2, _⟩ => (-161843 : ℝ) / 1000000
  | ⟨3, _⟩ => (9029 : ℝ) / 500000
  | ⟨4, _⟩ => (66199 : ℝ) / 125000
  | ⟨5, _⟩ => (-65423 : ℝ) / 1000000
  | ⟨6, _⟩ => (3539 : ℝ) / 1000000
  | ⟨7, _⟩ => (-35349 : ℝ) / 500000
  | ⟨8, _⟩ => (157 : ℝ) / 100000
  | ⟨9, _⟩ => (117 : ℝ) / 200000

/-- Exact `C_2^0` coefficient of `stbPhiA` at `Δ_σ = 51815 / 100000`. -/
def stbPhiA_c0 (p : ℝ) : ℝ :=
  (-8680662928141613475241639902358761 : ℝ) / 3125000000000000000000000000000000
    - (3406049071848165060240745433 : ℝ) / 562500000000000000000000000 * p ^ 2
    + (510497179072235507 : ℝ) / 1125000000000000000 * p ^ 4 + (1437132851 : ℝ) / 112500000000
    * p ^ 6

/-- Exact `C_2^0` coefficient of `stbPhiB` at `Δ_σ = 51815 / 100000`. -/
def stbPhiB_c0 (p : ℝ) : ℝ :=
  (26506065886562723435814730767959 : ℝ) / 6562500000000000000000000000000 * p
    + (15658974092026242621139 : ℝ) / 11250000000000000000000 * p ^ 3 - (71201925153061 : ℝ)
    / 562500000000000 * p ^ 5 + (3601 : ℝ) / 78750000 * p ^ 7

/-- Exact `C_2^1` coefficient of `stbPhiA` at `Δ_σ = 51815 / 100000`. -/
def stbPhiA_c1 (p : ℝ) : ℝ :=
  (-34249507639236628389698059 : ℝ) / 62500000000000000000000000 - (43862239855916071 : ℝ)
    / 187500000000000000 * p ^ 2 - (77560691 : ℝ) / 7500000000 * p ^ 4

/-- Exact `C_2^1` coefficient of `stbPhiB` at `Δ_σ = 51815 / 100000`. -/
def stbPhiB_c1 (p : ℝ) : ℝ :=
  (1696575533753042183579 : ℝ) / 3750000000000000000000 * p + (2058401356237 : ℝ) / 18750000000000
    * p ^ 3 - (163 : ℝ) / 3750000 * p ^ 5

/-- Exact `C_2^2` coefficient of `stbPhiA` at `Δ_σ = 51815 / 100000`. -/
def stbPhiA_c2 (p : ℝ) : ℝ :=
  (6079848321989307 : ℝ) / 25000000000000000 - (20048807 : ℝ) / 500000000 * p ^ 2

/-- Exact `C_2^2` coefficient of `stbPhiB` at `Δ_σ = 51815 / 100000`. -/
def stbPhiB_c2 (p : ℝ) : ℝ :=
  (-265269503051 : ℝ) / 7500000000000 * p + (511 : ℝ) / 150000 * p ^ 3

/-- Exact `C_2^3` coefficient of `stbPhiA` at `Δ_σ = 51815 / 100000`. -/
def stbPhiA_c3 (_p : ℝ) : ℝ :=
  (-524719 : ℝ) / 500000000

/-- Exact `C_2^3` coefficient of `stbPhiB` at `Δ_σ = 51815 / 100000`. -/
def stbPhiB_c3 (p : ℝ) : ℝ :=
  (13 : ℝ) / 50000 * p

/-- Rational part `A(C_2, p)` of `stbAlpha · radialBasisVec3D7 = A + B √2`. -/
def stbPhiA (C2 p : ℝ) : ℝ :=
  stbPhiA_c0 p + stbPhiA_c1 p * C2 + stbPhiA_c2 p * C2 ^ 2 + stbPhiA_c3 p * C2 ^ 3

/-- `√2` part `B(C_2, p)` of `stbAlpha · radialBasisVec3D7 = A + B √2`. -/
def stbPhiB (C2 p : ℝ) : ℝ :=
  stbPhiB_c0 p + stbPhiB_c1 p * C2 + stbPhiB_c2 p * C2 ^ 2 + stbPhiB_c3 p * C2 ^ 3

private lemma stbSum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  rw [Fin.sum_univ_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- Exact `ℚ(√2)` decomposition of `stbAlpha · radialBasisVec3D7` at
`Δ_σ = 51815 / 100000`. -/
theorem stbRadialBasisVec3D7_dot_eq (C2 p : ℝ) :
    (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      stbPhiA C2 p + stbPhiB C2 p * Real.sqrt 2 := by
  rw [stbSum_fin10]
  rw [hbRadialBasisVec3D7_eq_0, hbRadialBasisVec3D7_eq_1, hbRadialBasisVec3D7_eq_2,
    hbRadialBasisVec3D7_eq_3, hbRadialBasisVec3D7_eq_4, hbRadialBasisVec3D7_eq_5,
    hbRadialBasisVec3D7_eq_6, hbRadialBasisVec3D7_eq_7, hbRadialBasisVec3D7_eq_8,
    hbRadialBasisVec3D7_eq_9]
  simp only [stbAlpha, ising3dDeltaSigma, stbPhiA, stbPhiB,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3,
    hbBasisA_0, hbBasisA_1, hbBasisA_2, hbBasisA_3, hbBasisA_4,
    hbBasisA_5, hbBasisA_6, hbBasisA_7, hbBasisA_8, hbBasisA_9,
    hbBasisB_0, hbBasisB_1, hbBasisB_2, hbBasisB_3, hbBasisB_4,
    hbBasisB_5, hbBasisB_6, hbBasisB_7, hbBasisB_8, hbBasisB_9]
  ring

/-- Paired `C_2^0` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def stbPair_c0 (D b2_lo : ℝ) : ℝ :=
  (stbPhiA_c0 D + b2_lo * (17 * stbPhiA_c0 (D + 2) - 24 * stbPhiB_c0 (D + 2))) +
  (stbPhiB_c0 D + b2_lo * (17 * stbPhiB_c0 (D + 2) - 12 * stbPhiA_c0 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^1` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def stbPair_c1 (D b2_lo : ℝ) : ℝ :=
  (stbPhiA_c1 D + b2_lo * (17 * stbPhiA_c1 (D + 2) - 24 * stbPhiB_c1 (D + 2))) +
  (stbPhiB_c1 D + b2_lo * (17 * stbPhiB_c1 (D + 2) - 12 * stbPhiA_c1 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^2` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def stbPair_c2 (D b2_lo : ℝ) : ℝ :=
  (stbPhiA_c2 D + b2_lo * (17 * stbPhiA_c2 (D + 2) - 24 * stbPhiB_c2 (D + 2))) +
  (stbPhiB_c2 D + b2_lo * (17 * stbPhiB_c2 (D + 2) - 12 * stbPhiA_c2 (D + 2))) * Real.sqrt 2

/-- Paired `C_2^3` coefficient of `Φ(C_2, D) + b2_lo · ρ(1/2)² · Φ(C_2, D + 2)`. -/
def stbPair_c3 (D b2_lo : ℝ) : ℝ :=
  (stbPhiA_c3 D + b2_lo * (17 * stbPhiA_c3 (D + 2) - 24 * stbPhiB_c3 (D + 2))) +
  (stbPhiB_c3 D + b2_lo * (17 * stbPhiB_c3 (D + 2) - 12 * stbPhiA_c3 (D + 2))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the paired leading radial functional. -/
theorem stbRadialBasisVec3D7_pair_eq (C2 D b2_lo : ℝ) :
    (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      b2_lo * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) =
    stbPair_c0 D b2_lo + stbPair_c1 D b2_lo * C2 +
      stbPair_c2 D b2_lo * C2 ^ 2 + stbPair_c3 D b2_lo * C2 ^ 3 := by
  rw [stbRadialBasisVec3D7_dot_eq, stbRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold stbPhiA stbPhiB stbPair_c0 stbPair_c1 stbPair_c2 stbPair_c3
  linear_combination
    -12 * b2_lo * (stbPhiB_c0 (D + 2) + stbPhiB_c1 (D + 2) * C2 +
      stbPhiB_c2 (D + 2) * C2 ^ 2 + stbPhiB_c3 (D + 2) * C2 ^ 3) * hs2

/-- `C_2^0` coefficient of a single tail term. -/
def stbTail_c0 (p : ℝ) : ℝ := stbPhiA_c0 p + stbPhiB_c0 p * Real.sqrt 2

/-- `C_2^1` coefficient of a single tail term. -/
def stbTail_c1 (p : ℝ) : ℝ := stbPhiA_c1 p + stbPhiB_c1 p * Real.sqrt 2

/-- `C_2^2` coefficient of a single tail term. -/
def stbTail_c2 (p : ℝ) : ℝ := stbPhiA_c2 p + stbPhiB_c2 p * Real.sqrt 2

/-- `C_2^3` coefficient of a single tail term. -/
def stbTail_c3 (p : ℝ) : ℝ := stbPhiA_c3 p + stbPhiB_c3 p * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of a single tail term. -/
theorem stbRadialBasisVec3D7_tail_eq (C2 p : ℝ) :
    (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 p j) =
      stbTail_c0 p + stbTail_c1 p * C2 + stbTail_c2 p * C2 ^ 2 + stbTail_c3 p * C2 ^ 3 := by
  rw [stbRadialBasisVec3D7_dot_eq]
  unfold stbPhiA stbPhiB stbTail_c0 stbTail_c1 stbTail_c2 stbTail_c3
  ring


/-- Exact `ρ(1/2)⁴ = 577 - 408 √2` weighted `C_2^0` coefficient of
`q0 Φ(C_2, D) + q2 ρ(1/2)² Φ(C_2, D + 2) + q4 ρ(1/2)⁴ Φ(C_2, D + 4)`. -/
def stbTriple_c0 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * stbPhiA_c0 D + q2 * (17 * stbPhiA_c0 (D + 2) - 24 * stbPhiB_c0 (D + 2)) +
    q4 * (577 * stbPhiA_c0 (D + 4) - 816 * stbPhiB_c0 (D + 4))) +
  (q0 * stbPhiB_c0 D + q2 * (17 * stbPhiB_c0 (D + 2) - 12 * stbPhiA_c0 (D + 2)) +
    q4 * (577 * stbPhiB_c0 (D + 4) - 408 * stbPhiA_c0 (D + 4))) * Real.sqrt 2

/-- `C_2^1` coefficient of the weighted triple (see `stbTriple_c0`). -/
def stbTriple_c1 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * stbPhiA_c1 D + q2 * (17 * stbPhiA_c1 (D + 2) - 24 * stbPhiB_c1 (D + 2)) +
    q4 * (577 * stbPhiA_c1 (D + 4) - 816 * stbPhiB_c1 (D + 4))) +
  (q0 * stbPhiB_c1 D + q2 * (17 * stbPhiB_c1 (D + 2) - 12 * stbPhiA_c1 (D + 2)) +
    q4 * (577 * stbPhiB_c1 (D + 4) - 408 * stbPhiA_c1 (D + 4))) * Real.sqrt 2

/-- `C_2^2` coefficient of the weighted triple (see `stbTriple_c0`). -/
def stbTriple_c2 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * stbPhiA_c2 D + q2 * (17 * stbPhiA_c2 (D + 2) - 24 * stbPhiB_c2 (D + 2)) +
    q4 * (577 * stbPhiA_c2 (D + 4) - 816 * stbPhiB_c2 (D + 4))) +
  (q0 * stbPhiB_c2 D + q2 * (17 * stbPhiB_c2 (D + 2) - 12 * stbPhiA_c2 (D + 2)) +
    q4 * (577 * stbPhiB_c2 (D + 4) - 408 * stbPhiA_c2 (D + 4))) * Real.sqrt 2

/-- `C_2^3` coefficient of the weighted triple (see `stbTriple_c0`). -/
def stbTriple_c3 (D q0 q2 q4 : ℝ) : ℝ :=
  (q0 * stbPhiA_c3 D + q2 * (17 * stbPhiA_c3 (D + 2) - 24 * stbPhiB_c3 (D + 2)) +
    q4 * (577 * stbPhiA_c3 (D + 4) - 816 * stbPhiB_c3 (D + 4))) +
  (q0 * stbPhiB_c3 D + q2 * (17 * stbPhiB_c3 (D + 2) - 12 * stbPhiA_c3 (D + 2)) +
    q4 * (577 * stbPhiB_c3 (D + 4) - 408 * stbPhiA_c3 (D + 4))) * Real.sqrt 2

/-- Exact cubic-in-`C_2` decomposition of the weighted `(k = 0, 1, 2)` radial functional. -/
theorem stbRadialBasisVec3D7_triple_eq (C2 D q0 q2 q4 : ℝ) :
    q0 * (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 D j) +
      q2 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10,
          stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 2) j) +
      q4 * rhoCoord (1 / 2) ^ 4 *
        (∑ j : Fin 10,
          stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma C2 (D + 4) j) =
    stbTriple_c0 D q0 q2 q4 + stbTriple_c1 D q0 q2 q4 * C2 +
      stbTriple_c2 D q0 q2 q4 * C2 ^ 2 + stbTriple_c3 D q0 q2 q4 * C2 ^ 3 := by
  simp only [stbRadialBasisVec3D7_dot_eq, rhoCoord_half_sq_eq, rhoCoord_half_pow_four_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold stbPhiA stbPhiB stbTriple_c0 stbTriple_c1 stbTriple_c2 stbTriple_c3
  linear_combination
    (-12 * q2 * (stbPhiB_c0 (D + 2) + stbPhiB_c1 (D + 2) * C2 +
      stbPhiB_c2 (D + 2) * C2 ^ 2 + stbPhiB_c3 (D + 2) * C2 ^ 3) -
     408 * q4 * (stbPhiB_c0 (D + 4) + stbPhiB_c1 (D + 4) * C2 +
      stbPhiB_c2 (D + 4) * C2 ^ 2 + stbPhiB_c3 (D + 4) * C2 ^ 3)) * hs2


end StbPhi


/-! ## B. The identity block -/

section StbIdentity

/-- Exact value of `stbAlpha` on the identity block: an explicit negative rational
at `Δ_σ = 51815 / 100000`. -/
theorem stbAlpha_identity_eq :
    (∑ j : Fin 10, stbAlpha j * identity3dCrossingVec7 ising3dDeltaSigma j) =
      (-8680662928141613475241639902358761 : ℝ) / 3125000000000000000000000000000000 := by
  have hid_eq : identity3dCrossingVec7 ising3dDeltaSigma =
      radialBasisVec3D7 ising3dDeltaSigma 0 0 := by
    ext j
    unfold identity3dCrossingVec7 radialBasisVec3D7
    congr 1
    ext r
    fin_cases r <;> simp [radialPowDerivCoeff]
  rw [hid_eq, stbRadialBasisVec3D7_dot_eq]
  unfold stbPhiA stbPhiB stbPhiA_c0 stbPhiA_c1 stbPhiA_c2 stbPhiA_c3
    stbPhiB_c0 stbPhiB_c1 stbPhiB_c2 stbPhiB_c3
  norm_num

end StbIdentity

/-! ## C. Cleared denominators of `b_2` and `b_4` for spinning blocks -/

section StbSpinDenominators

/-- Common positive denominator `2 (D + ℓ + 1)(D + ℓ + 3)(2D - 1)(2D + 1)(D - ℓ)(D - ℓ + 2)` of
`b_2(D, ℓ)` and `b_4(D, ℓ)`. -/
def stbQsp (D l : ℝ) : ℝ :=
  2 * (D + l + 1) * (D + l + 3) * (2 * D - 1) * (2 * D + 1) * (D - l) * (D - l + 2)

/-- `stbQsp · b_2` as a polynomial. -/
def stbQspB2 (D l : ℝ) : ℝ :=
  stbQsp D l + 2 * (D + l + 3) * (2 * D + 1) * (D - l + 2) * ((D - l - 1) * (D - 1) * (D + l))

/-- `stbQsp · b_4` as a polynomial. -/
def stbQspB4 (D l : ℝ) : ℝ :=
  stbQsp D l + (D - 1) * (D + l) * (D - l - 1) *
    ((D + 2) ^ 2 * (7 * D + 3) - (7 * D + 2) * l * (l + 1))

theorem stbQsp_pos {D : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hD : (ℓ : ℝ) + 1 ≤ D) :
    0 < stbQsp D ℓ := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  unfold stbQsp
  have h1 : 0 < D + ℓ + 1 := by linarith
  have h2 : 0 < D + ℓ + 3 := by linarith
  have h3 : 0 < 2 * D - 1 := by linarith
  have h4 : 0 < 2 * D + 1 := by linarith
  have h5 : 0 < D - ℓ := by linarith
  have h6 : 0 < D - ℓ + 2 := by linarith
  positivity

theorem casimir3d_b2_mul_stbQsp {D : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hD : (ℓ : ℝ) + 1 ≤ D) :
    casimir3d_b2 D ℓ * stbQsp D ℓ = stbQspB2 D ℓ := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : 0 < D + ℓ + 1 := by linarith
  have h3 : 0 < 2 * D - 1 := by linarith
  have h5 : 0 < D - ℓ := by linarith
  have hden : (D + ℓ + 1) * (2 * D - 1) * (D - ℓ) ≠ 0 := by positivity
  have hQ : stbQsp D ℓ = (D + ℓ + 1) * (2 * D - 1) * (D - ℓ) *
      (2 * (D + ℓ + 3) * (2 * D + 1) * (D - ℓ + 2)) := by
    unfold stbQsp; ring
  have key : ∀ N E : ℝ, N / ((D + ℓ + 1) * (2 * D - 1) * (D - ℓ)) *
      ((D + ℓ + 1) * (2 * D - 1) * (D - ℓ) * E) = N * E := fun N E => by
    rw [← mul_assoc, div_mul_cancel₀ _ hden]
  rw [casimir3d_b2_closed_form D ℓ h3.ne' h1.ne' h5.ne', hQ, add_mul, one_mul, key]
  unfold stbQspB2 stbQsp
  ring

theorem casimir3d_b4_mul_stbQsp {D : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hD : (ℓ : ℝ) + 1 ≤ D) :
    casimir3d_b4 D ℓ * stbQsp D ℓ = stbQspB4 D ℓ := by
  have hQ := (stbQsp_pos hℓ hD).ne'
  unfold casimir3d_b4
  unfold stbQsp at hQ
  rw [add_mul, one_mul]
  unfold stbQspB4 stbQsp
  rw [div_mul_cancel₀ _ hQ]

end StbSpinDenominators

/-! ## D. The `23` test polynomials and their certificates -/

section StbCases

private def stbScTripleVal (s : ℝ) : ℝ :=
  let D := (1 : ℝ) / 2 + s
  let C2 := D * (D - 3)
  stbTriple_c0 D (hbQ D) (hbQb2 D) (hbQb4 D) +
    stbTriple_c1 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 +
    stbTriple_c2 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 ^ 2 +
    stbTriple_c3 D (hbQ D) (hbQb2 D) (hbQb4 D) * C2 ^ 3

private def stbScTripleExact (s : ℝ) : ℝ :=
  ((37554856192484371993914407072236532528223 : ℝ) / 50000000000000000000000000000000000
    + (-1659704274559499358028546752341712037243 : ℝ) / 3125000000000000000000000000000000
    * Real.sqrt 2) + ((627890246447831155666443675974680322833161 : ℝ)
    / 87500000000000000000000000000000000 + (-332989738576192575253939671401202653879411 : ℝ)
    / 65625000000000000000000000000000000 * Real.sqrt 2) * s + (
    (1634351376679209719915053281682823904942263 : ℝ) / 65625000000000000000000000000000000
    + (-433371634785261295726106351564976308976499 : ℝ) / 24609375000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((2727390291691885947326692546417992094515533 : ℝ)
    / 65625000000000000000000000000000000 + (-723208417245251496894048362257168053510131 : ℝ)
    / 24609375000000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (7199946449891676854940896460799084255011419 : ℝ) / 196875000000000000000000000000000000
    + (-318196952201700276230759759429243658855253 : ℝ) / 12304687500000000000000000000000000
    * Real.sqrt 2) * s ^ 4 + ((14421748414533713012213466032227715581 : ℝ)
    / 820312500000000000000000000000 + (-244745457758980504600309621163268042641 : ℝ)
    / 19687500000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (225652496406983506366380388603601 : ℝ) / 46875000000000000000000000
    + (-39889441860341195588345564803823 : ℝ) / 11718750000000000000000000 * Real.sqrt 2) * s ^ 6
    + ((156051598593701334227430631 : ℝ) / 205078125000000000000
    + (-3530890008021221010339755713 : ℝ) / 6562500000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (6069579646159383585817 : ℝ) / 109375000000000000 + (-4828141858331916350497 : ℝ)
    / 123046875000000000 * Real.sqrt 2) * s ^ 8 + ((-22960716458769729 : ℝ) / 6835937500000
    + (1168433611796701057 : ℝ) / 492187500000000 * Real.sqrt 2) * s ^ 9 + (
    (-23248089294613 : ℝ) / 24609375000 + (4108981832849 : ℝ) / 6152343750 * Real.sqrt 2) * s ^ 10
    + ((-25136736 : ℝ) / 546875 + (160120286 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 11

private theorem stbScTriple_eq (s : ℝ) : stbScTripleVal s = stbScTripleExact s := by
  simp only [stbScTripleVal, stbScTripleExact, stbTriple_c0, stbTriple_c1, stbTriple_c2,
    stbTriple_c3, hbQ, hbQb2, hbQb4, stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0,
    stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbScTripleLow (s : ℝ) : ℝ :=
  (110870408502861638814282561554787819361814083 : ℝ)
    / 156250000000000000000000000000000000000000000
    - (45979597442207847374942044558461712060362307909 : ℝ)
    / 3281250000000000000000000000000000000000000000 * s
    + (86139529747081009672420880456519769520125474619 : ℝ)
    / 1230468750000000000000000000000000000000000000 * s ^ 2
    + (10364442434234297503254951633239921602503476411 : ℝ)
    / 1230468750000000000000000000000000000000000000 * s ^ 3
    - (89609669766425376338475821985220024954520309107 : ℝ)
    / 615234375000000000000000000000000000000000000 * s ^ 4
    - (19187242125927732533131141418212106917672279 : ℝ)
    / 984375000000000000000000000000000000000000 * s ^ 5
    + (15573784714332272209598986876322117021 : ℝ) / 195312500000000000000000000000000000 * s ^ 6
    + (10930919140247780394572548965656153 : ℝ) / 328125000000000000000000000000000 * s ^ 7
    + (12670239086691377779697324857 : ℝ) / 6152343750000000000000000000 * s ^ 8
    - (25230816652074332202852497 : ℝ) / 16406250000000000000000000 * s ^ 9
    - (104448810625382370787 : ℝ) / 615234375000000000000 * s ^ 10 + (3560934529387297 : ℝ)
    / 82031250000000000 * s ^ 11

private theorem stbScTriple_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbScTripleLow s ≤ stbScTripleExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbScTripleExact s - stbScTripleLow s =
      (1659704274559499358028546752341712037243 : ℝ) / 3125000000000000000000000000000000 * hbGapHi
      + (332989738576192575253939671401202653879411 : ℝ) / 65625000000000000000000000000000000
      * hbGapHi * s + (433371634785261295726106351564976308976499 : ℝ)
      / 24609375000000000000000000000000000 * hbGapHi * s ^ 2
      + (723208417245251496894048362257168053510131 : ℝ) / 24609375000000000000000000000000000
      * hbGapHi * s ^ 3 + (318196952201700276230759759429243658855253 : ℝ)
      / 12304687500000000000000000000000000 * hbGapHi * s ^ 4
      + (244745457758980504600309621163268042641 : ℝ) / 19687500000000000000000000000000 * hbGapHi
      * s ^ 5 + (39889441860341195588345564803823 : ℝ) / 11718750000000000000000000 * hbGapHi
      * s ^ 6 + (3530890008021221010339755713 : ℝ) / 6562500000000000000000 * hbGapHi * s ^ 7
      + (4828141858331916350497 : ℝ) / 123046875000000000 * hbGapHi * s ^ 8
      + (1168433611796701057 : ℝ) / 492187500000000 * hbGapLo * s ^ 9 + (4108981832849 : ℝ)
      / 6152343750 * hbGapLo * s ^ 10 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 11 := by
    unfold stbScTripleExact stbScTripleLow hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (1659704274559499358028546752341712037243 : ℝ) / 3125000000000000000000000000000000 * hbGapHi
      + (332989738576192575253939671401202653879411 : ℝ) / 65625000000000000000000000000000000
      * hbGapHi * s + (433371634785261295726106351564976308976499 : ℝ)
      / 24609375000000000000000000000000000 * hbGapHi * s ^ 2
      + (723208417245251496894048362257168053510131 : ℝ) / 24609375000000000000000000000000000
      * hbGapHi * s ^ 3 + (318196952201700276230759759429243658855253 : ℝ)
      / 12304687500000000000000000000000000 * hbGapHi * s ^ 4
      + (244745457758980504600309621163268042641 : ℝ) / 19687500000000000000000000000000 * hbGapHi
      * s ^ 5 + (39889441860341195588345564803823 : ℝ) / 11718750000000000000000000 * hbGapHi
      * s ^ 6 + (3530890008021221010339755713 : ℝ) / 6562500000000000000000 * hbGapHi * s ^ 7
      + (4828141858331916350497 : ℝ) / 123046875000000000 * hbGapHi * s ^ 8
      + (1168433611796701057 : ℝ) / 492187500000000 * hbGapLo * s ^ 9 + (4108981832849 : ℝ)
      / 6152343750 * hbGapLo * s ^ 10 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 11 := by
    positivity
  linarith

private theorem stbScTriple_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ) / 16) :
    0 ≤ stbScTripleLow s := by
  have hz : 0 ≤ (1 : ℝ) / 16 - s := by linarith
  have key : (1 : ℝ) / 17592186044416 * stbScTripleLow s =
      (110870408502861638814282561554787819361814083 : ℝ)
      / 156250000000000000000000000000000000000000000 * ((1 : ℝ) / 16 - s) ^ 11
      + (363797432384368769682646302948034068300902542859 : ℝ)
      / 52500000000000000000000000000000000000000000000 * s * ((1 : ℝ) / 16 - s) ^ 10
      + (9620674578011908678903548632143690456736332523119 : ℝ)
      / 315000000000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) / 16 - s) ^ 9
      + (403861518725946327593509449654171414351956786760587 : ℝ)
      / 5040000000000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) / 16 - s) ^ 8
      + (5601287734651023905166561958268016628946895754026829 : ℝ)
      / 40320000000000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) / 16 - s) ^ 7
      + (107680707845802347394097500806816977367551484398263881 : ℝ)
      / 645120000000000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) / 16 - s) ^ 6
      + (45688608008303702435608069112116789035803041127104351 : ℝ)
      / 322560000000000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) / 16 - s) ^ 5
      + (7811632222718120016703147654329145387742810821264811 : ℝ)
      / 92160000000000000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) / 16 - s) ^ 4
      + (806181591568393502195828674973868640742841246906077 : ℝ)
      / 23040000000000000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) / 16 - s) ^ 3
      + (6109606334507123681852366666103639965248717487235109 : ℝ)
      / 645120000000000000000000000000000000000000000000000 * s ^ 9 * ((1 : ℝ) / 16 - s) ^ 2
      + (54089534809702016724886716235228501083565013085989 : ℝ)
      / 35840000000000000000000000000000000000000000000000 * s ^ 10 * ((1 : ℝ) / 16 - s)
      + (13811741331762151746208608864134525546661855214337 : ℝ)
      / 129024000000000000000000000000000000000000000000000 * s ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 17592186044416 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv1 {s : ℝ} (hl : (1 : ℝ) / 16 ≤ s) (hh : s ≤ (3 : ℝ) / 32) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) / 16 := by linarith
  have hz : 0 ≤ (3 : ℝ) / 32 - s := by linarith
  have key : (1 : ℝ) / 36028797018963968 * stbScTripleLow s =
      (13811741331762151746208608864134525546661855214337 : ℝ)
      / 129024000000000000000000000000000000000000000000000 * ((3 : ℝ) / 32 - s) ^ 11
      + (435108564388706245692153190116027898565011958272601 : ℝ)
      / 430080000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16)
      * ((3 : ℝ) / 32 - s) ^ 10 + (2771329333344840055569961709453300027027925519071281 : ℝ)
      / 645120000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 2
      * ((3 : ℝ) / 32 - s) ^ 9 + (13932528967512887392725824544827685193404924186118663 : ℝ)
      / 1290240000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 3
      * ((3 : ℝ) / 32 - s) ^ 8 + (183877407293564445046879247668496795993440209913406819 : ℝ)
      / 10321920000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 4
      * ((3 : ℝ) / 32 - s) ^ 7 + (83382714200402671081002134374391973874190802429468521 : ℝ)
      / 4128768000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 5
      * ((3 : ℝ) / 32 - s) ^ 6 + (330285679946428108979012407136936721933796692223930069 : ℝ)
      / 20643840000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 6
      * ((3 : ℝ) / 32 - s) ^ 5 + (364152773965592460000342631173936575933483175648317479 : ℝ)
      / 41287680000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 7
      * ((3 : ℝ) / 32 - s) ^ 4 + (272438898154903543259435887312537558726658515534997747 : ℝ)
      / 82575360000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 8
      * ((3 : ℝ) / 32 - s) ^ 3 + (131059453524563246126533972651328419314561021222752489 : ℝ)
      / 165150720000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 9
      * ((3 : ℝ) / 32 - s) ^ 2 + (1213262862505967746390761502273946608321889607062147 : ℝ)
      / 11010048000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 10
      * ((3 : ℝ) / 32 - s) + (247893285963219994279581708506626386927208942512599 : ℝ)
      / 36700160000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 16) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 36028797018963968 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv2 {s : ℝ} (hl : (3 : ℝ) / 32 ≤ s) (hh : s ≤ (1 : ℝ) / 8) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (3 : ℝ) / 32 := by linarith
  have hz : 0 ≤ (1 : ℝ) / 8 - s := by linarith
  have key : (1 : ℝ) / 36028797018963968 * stbScTripleLow s =
      (247893285963219994279581708506626386927208942512599 : ℝ)
      / 36700160000000000000000000000000000000000000000000000 * ((1 : ℝ) / 8 - s) ^ 11
      + (264270515532052634909048608668617215873555883450629 : ℝ)
      / 6881280000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32)
      * ((1 : ℝ) / 8 - s) ^ 10 + (1784992553765816649441630484386365696561570313083057 : ℝ)
      / 23592960000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 2
      * ((1 : ℝ) / 8 - s) ^ 9 + (2717189246936298631099756372135331521825132599147617 : ℝ)
      / 41287680000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 3
      * ((1 : ℝ) / 8 - s) ^ 8 + (2507243070227951164684162821537383277743449496177989 : ℝ)
      / 13762560000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 4
      * ((1 : ℝ) / 8 - s) ^ 7 + (4353304455318311138809723164099072234009481622202907 : ℝ)
      / 5160960000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 5
      * ((1 : ℝ) / 8 - s) ^ 6 + (40154264090543165930683086164747834801678963993279387 : ℝ)
      / 20643840000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 6
      * ((1 : ℝ) / 8 - s) ^ 5 + (4368490514405526285859788757543144261311623464699039 : ℝ)
      / 1720320000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 7
      * ((1 : ℝ) / 8 - s) ^ 4 + (1306035475782832563137685187365839298983419771168043 : ℝ)
      / 645120000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 8
      * ((1 : ℝ) / 8 - s) ^ 3 + (158983702036262181489477731436173547270455365438157 : ℝ)
      / 161280000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 9
      * ((1 : ℝ) / 8 - s) ^ 2 + (21859833441524007894109114869010050634200367207687 : ℝ)
      / 80640000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 10
      * ((1 : ℝ) / 8 - s) + (130715959964815453601013702320048226422795199253 : ℝ)
      / 4032000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 32) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 36028797018963968 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv3 {s : ℝ} (hl : (1 : ℝ) / 8 ≤ s) (hh : s ≤ (1 : ℝ) / 4) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) / 8 := by linarith
  have hz : 0 ≤ (1 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 8589934592 * stbScTripleLow s =
      (130715959964815453601013702320048226422795199253 : ℝ)
      / 4032000000000000000000000000000000000000000000000 * ((1 : ℝ) / 4 - s) ^ 11
      + (1760881943600030230771206658625401454008539073361 : ℝ)
      / 2520000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8)
      * ((1 : ℝ) / 4 - s) ^ 10 + (123647956754430211780468922872176119487609365356339 : ℝ)
      / 20160000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 2
      * ((1 : ℝ) / 4 - s) ^ 9 + (292116490677507989754704639321303521374742580707897 : ℝ)
      / 10080000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 3
      * ((1 : ℝ) / 4 - s) ^ 8 + (1696629236717718602033125350873647937582987603687527 : ℝ)
      / 20160000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 4
      * ((1 : ℝ) / 4 - s) ^ 7 + (270667781963569712613680690835897957464261913735959 : ℝ)
      / 1680000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 5
      * ((1 : ℝ) / 4 - s) ^ 6 + (1414754429680387665146905219337210201136016733144359 : ℝ)
      / 6720000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 6
      * ((1 : ℝ) / 4 - s) ^ 5 + (637312138859786183573083521046655383542566082824219 : ℝ)
      / 3360000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 7
      * ((1 : ℝ) / 4 - s) ^ 4 + (293040927002838004008433067850584900116973755489003 : ℝ)
      / 2520000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 8
      * ((1 : ℝ) / 4 - s) ^ 3 + (58513981963316778706149841970413754180284353651937 : ℝ)
      / 1260000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 9
      * ((1 : ℝ) / 4 - s) ^ 2 + (13751820267387124338709234836318055574595164496713 : ℝ)
      / 1260000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 10
      * ((1 : ℝ) / 4 - s) + (722519924240545428330434561450896965300585191317 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 8) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 8589934592 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv4 {s : ℝ} (hl : (1 : ℝ) / 4 ≤ s) (hh : s ≤ (1 : ℝ) / 2) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (1 : ℝ) / 2 - s := by linarith
  have key : (1 : ℝ) / 4194304 * stbScTripleLow s =
      (722519924240545428330434561450896965300585191317 : ℝ)
      / 630000000000000000000000000000000000000000000000 * ((1 : ℝ) / 2 - s) ^ 11
      + (2522834308137718699048776422890386070081036704187 : ℝ)
      / 157500000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4)
      * ((1 : ℝ) / 2 - s) ^ 10 + (62120718404089814274587746769479838946503442104399 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 2
      * ((1 : ℝ) / 2 - s) ^ 9 + (111506113106637284075035596628053199102236496187531 : ℝ)
      / 315000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 3
      * ((1 : ℝ) / 2 - s) ^ 8 + (173364047095967800584718620350659824877842782002993 : ℝ)
      / 210000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 4
      * ((1 : ℝ) / 2 - s) ^ 7 + (17274072954875183666863438731373567607508696177659 : ℝ)
      / 13125000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 5
      * ((1 : ℝ) / 2 - s) ^ 6 + (307902142390913754932594426663119971354979863419491 : ℝ)
      / 210000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 6
      * ((1 : ℝ) / 2 - s) ^ 5 + (360015644891759819754807680273079194806152510854807 : ℝ)
      / 315000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 7
      * ((1 : ℝ) / 2 - s) ^ 4 + (6019296319316292357481445641301301220254764096383 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 8
      * ((1 : ℝ) / 2 - s) ^ 3 + (4212994076797952399620975270598859914180162660377 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 9
      * ((1 : ℝ) / 2 - s) ^ 2 + (21706851612043153594330263681564393104009302759 : ℝ)
      / 492187500000000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 10 * ((1 : ℝ) / 2 - s)
      + (124774207727776579254388200382784124434765171 : ℝ)
      / 30761718750000000000000000000000000000000000 * (s - (1 : ℝ) / 4) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 4194304 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv5 {s : ℝ} (hl : (1 : ℝ) / 2 ≤ s) (hh : s ≤ (3 : ℝ) / 4) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) / 2 := by linarith
  have hz : 0 ≤ (3 : ℝ) / 4 - s := by linarith
  have key : (1 : ℝ) / 4194304 * stbScTripleLow s =
      (124774207727776579254388200382784124434765171 : ℝ)
      / 30761718750000000000000000000000000000000000 * ((3 : ℝ) / 4 - s) ^ 11
      + (22213669508134202303214382853175618697028037433 : ℝ)
      / 492187500000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) * ((3 : ℝ) / 4 - s) ^ 10
      + (4415721235234371883174622939243350151387656529977 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 2
      * ((3 : ℝ) / 4 - s) ^ 9 + (645760991272275337657195838214463699417801814501 : ℝ)
      / 984375000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 3
      * ((3 : ℝ) / 4 - s) ^ 8 + (131458898654742919652459412389829633947609300458973 : ℝ)
      / 105000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 4
      * ((3 : ℝ) / 4 - s) ^ 7 + (1028488274057077941695686751416840677308468753193307 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 5
      * ((3 : ℝ) / 4 - s) ^ 6 + (46584081730628751857932712061222791684283813835267 : ℝ)
      / 31500000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 6
      * ((3 : ℝ) / 4 - s) ^ 5 + (194596344969157365805206595309534293058674392809963 : ℝ)
      / 210000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 7
      * ((3 : ℝ) / 4 - s) ^ 4 + (24673438125104073539475895200389981064004627715123 : ℝ)
      / 63000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 8
      * ((3 : ℝ) / 4 - s) ^ 3 + (66694599080860837934543097070182752904204427007933 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 9
      * ((3 : ℝ) / 4 - s) ^ 2 + (144226633528856441915195432186179262555533939851 : ℝ)
      / 8750000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 10 * ((3 : ℝ) / 4 - s)
      + (15994250763491392402830640760484381776008713667 : ℝ)
      / 14000000000000000000000000000000000000000000000 * (s - (1 : ℝ) / 2) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 4194304 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv6 {s : ℝ} (hl : (3 : ℝ) / 4 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (3 : ℝ) / 4 := by linarith
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) / 4194304 * stbScTripleLow s =
      (15994250763491392402830640760484381776008713667 : ℝ)
      / 14000000000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 11
      + (302777257876600814494903513081923947458343492281 : ℝ)
      / 35000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) * ((1 : ℝ) - s) ^ 10
      + (2478761336838906623526431178697142058103116989399 : ℝ)
      / 90000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 2 * ((1 : ℝ) - s) ^ 9
      + (8662431755465892233556013824819694102707785085601 : ℝ)
      / 157500000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 3 * ((1 : ℝ) - s) ^ 8
      + (71350274425778563407934503954900809281884677930641 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 4 * ((1 : ℝ) - s) ^ 7
      + (87616350474279082045535549578288972613573214667081 : ℝ)
      / 315000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 5 * ((1 : ℝ) - s) ^ 6
      + (348069593431859545903318949984256954044397412835903 : ℝ)
      / 630000000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 6 * ((1 : ℝ) - s) ^ 5
      + (57865082110739852831037988573340125067955549631741 : ℝ)
      / 78750000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 7 * ((1 : ℝ) - s) ^ 4
      + (49561953412058961639452821878387769975876454090623 : ℝ)
      / 78750000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 8 * ((1 : ℝ) - s) ^ 3
      + (6603619128371296654879533488944399592944572814403 : ℝ)
      / 19687500000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 9 * ((1 : ℝ) - s) ^ 2
      + (1334214412056454827314360250070586167900508004709 : ℝ)
      / 13125000000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 10 * ((1 : ℝ) - s)
      + (13218703086825774581313338758252184482909123603 : ℝ)
      / 984375000000000000000000000000000000000000000 * (s - (3 : ℝ) / 4) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) / 4194304 * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv7 {s : ℝ} (hl : (1 : ℝ) ≤ s) (hh : s ≤ (2 : ℝ)) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have hz : 0 ≤ (2 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbScTripleLow s =
      (13218703086825774581313338758252184482909123603 : ℝ)
      / 984375000000000000000000000000000000000000000 * ((2 : ℝ) - s) ^ 11
      + (3267643461584811537779255566826942961898493967523 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (1 : ℝ)) * ((2 : ℝ) - s) ^ 10
      + (8613489665589137408735159581733702049620207837531 : ℝ)
      / 2460937500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2 * ((2 : ℝ) - s) ^ 9
      + (204191129884476067850919755894166426588826807685971 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 * ((2 : ℝ) - s) ^ 8
      + (21162273166551009053152880260589656099228993394457 : ℝ)
      / 273437500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4 * ((2 : ℝ) - s) ^ 7
      + (315824535599274754656072401953915435835212608113737 : ℝ)
      / 1640625000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5 * ((2 : ℝ) - s) ^ 6
      + (4204567538178101370836309961612138406160794394471 : ℝ)
      / 12817382812500000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6 * ((2 : ℝ) - s) ^ 5
      + (1895458608803281584920747859421919191346236004177927 : ℝ)
      / 4921875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7 * ((2 : ℝ) - s) ^ 4
      + (1508913344899703443937101659117950218992449499840263 : ℝ)
      / 4921875000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 8 * ((2 : ℝ) - s) ^ 3
      + (1556734624818641291966875467023904181801077277257287 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 9 * ((2 : ℝ) - s) ^ 2
      + (117394491326986970817655511353247820517998646558673 : ℝ)
      / 2460937500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 10 * ((2 : ℝ) - s)
      + (12576620412485482916700853242106083309677425941299 : ℝ)
      / 1968750000000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_iv8 {s : ℝ} (hl : (2 : ℝ) ≤ s) (hh : s ≤ (4 : ℝ)) :
    0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (2 : ℝ) := by linarith
  have hz : 0 ≤ (4 : ℝ) - s := by linarith
  have key : (2048 : ℝ) * stbScTripleLow s =
      (12576620412485482916700853242106083309677425941299 : ℝ)
      / 1968750000000000000000000000000000000000000000 * ((4 : ℝ) - s) ^ 11
      + (1135986437444208914714396694121521181952786107844951 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) * ((4 : ℝ) - s) ^ 10
      + (9179396101699262390464790917528695994336263139662653 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 2 * ((4 : ℝ) - s) ^ 9
      + (43770793750694350949736573076084515375386201938677493 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 3 * ((4 : ℝ) - s) ^ 8
      + (68380063869180255429062840597241438078019076887141907 : ℝ)
      / 4921875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 4 * ((4 : ℝ) - s) ^ 7
      + (16320366632263269850627651146315420309369625978686707 : ℝ)
      / 546875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 5 * ((4 : ℝ) - s) ^ 6
      + (73716213332103298113217587465399984815071118709862759 : ℝ)
      / 1640625000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 6 * ((4 : ℝ) - s) ^ 5
      + (25906799890019967558594659895427170659522645510898821 : ℝ)
      / 546875000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 7 * ((4 : ℝ) - s) ^ 4
      + (337084967945042040771569968052131092294324985794329803 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 8 * ((4 : ℝ) - s) ^ 3
      + (158995491643669549568375830892933795313376315837951619 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 9 * ((4 : ℝ) - s) ^ 2
      + (44045824227134177354126033734733553388485968964057961 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 10 * ((4 : ℝ) - s)
      + (5440085009281766891457823542980187829384280364203713 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (2 : ℝ)) ^ 11 := by
    unfold stbScTripleLow
    ring
  have hprod : 0 ≤ (2048 : ℝ) * stbScTripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTriple_tail {s : ℝ} (hS : (4 : ℝ) ≤ s) : 0 ≤ stbScTripleLow s := by
  have hy : 0 ≤ s - (4 : ℝ) := by linarith
  have key : stbScTripleLow s =
      (5440085009281766891457823542980187829384280364203713 : ℝ)
      / 9843750000000000000000000000000000000000000000
      + (7897555437482629225955012619024256367370557521091441 : ℝ)
      / 9843750000000000000000000000000000000000000000 * (s - (4 : ℝ))
      + (554435152588279845540493387797143501395376444643007 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 2
      + (147287393100585335916904320515533670196867397784987 : ℝ)
      / 1230468750000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 3
      + (12537107183627601678249089303486491706450576203393 : ℝ)
      / 615234375000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 4
      + (9055901084250641657124075440601193391942487721 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (4 : ℝ)) ^ 5
      + (8924634718025768430347292536431322003189 : ℝ) / 1757812500000000000000000000000000000
      * (s - (4 : ℝ)) ^ 6 + (1552153361595881908974529653844808459 : ℝ)
      / 984375000000000000000000000000000 * (s - (4 : ℝ)) ^ 7
      + (1740282925055674047374788615357 : ℝ) / 6152343750000000000000000000 * (s - (4 : ℝ)) ^ 8
      + (1470244787559046232873042509 : ℝ) / 49218750000000000000000000 * (s - (4 : ℝ)) ^ 9
      + (1070659584072425639213 : ℝ) / 615234375000000000000 * (s - (4 : ℝ)) ^ 10
      + (3560934529387297 : ℝ) / 82031250000000000 * (s - (4 : ℝ)) ^ 11 := by
    unfold stbScTripleLow
    ring
  rw [key]
  positivity

private theorem stbScTriple_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTripleLow s := by
  rcases le_or_gt s ((1 : ℝ) / 16) with h0 | h0
  · exact stbScTriple_iv0 hs h0
  rcases le_or_gt s ((3 : ℝ) / 32) with h1 | h1
  · exact stbScTriple_iv1 h0.le h1
  rcases le_or_gt s ((1 : ℝ) / 8) with h2 | h2
  · exact stbScTriple_iv2 h1.le h2
  rcases le_or_gt s ((1 : ℝ) / 4) with h3 | h3
  · exact stbScTriple_iv3 h2.le h3
  rcases le_or_gt s ((1 : ℝ) / 2) with h4 | h4
  · exact stbScTriple_iv4 h3.le h4
  rcases le_or_gt s ((3 : ℝ) / 4) with h5 | h5
  · exact stbScTriple_iv5 h4.le h5
  rcases le_or_gt s ((1 : ℝ)) with h6 | h6
  · exact stbScTriple_iv6 h5.le h6
  rcases le_or_gt s ((2 : ℝ)) with h7 | h7
  · exact stbScTriple_iv7 h6.le h7
  rcases le_or_gt s ((4 : ℝ)) with h8 | h8
  · exact stbScTriple_iv8 h7.le h8
  exact stbScTriple_tail h8.le

private theorem stbScTriple_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTripleVal s := by
  rw [stbScTriple_eq]
  exact le_trans (stbScTriple_low_nonneg hs) (stbScTriple_low_le hs)

private def stbScTailB0 (q : ℝ) : ℝ :=
  let p := (13 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  bernB0 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L

private def stbScTail0Exact (s : ℝ) : ℝ :=
  ((4914124778352279493666952199822641239 : ℝ) / 3125000000000000000000000000000000
    + (-692218857628199386835921160715073 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2) + (
    (251033852409881530555623436457 : ℝ) / 187500000000000000000000000
    + (-6264706545742603422611562769232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt 2) * s
    + ((257202152196016368931259254567 : ℝ) / 562500000000000000000000000
    + (-7054904012130605437775579 : ℝ) / 22500000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (5160446864476562399 : ℝ) / 62500000000000000 + (-555977209032259157378861 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((9644503355497235507 : ℝ)
    / 1125000000000000000 + (-826017401989793 : ℝ) / 225000000000000 * Real.sqrt 2) * s ^ 4 + (
    (18682727063 : ℝ) / 37500000000 + (-48325575153061 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((1437132851 : ℝ) / 112500000000 + (46813 : ℝ) / 22500000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (3601 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem stbScTail0_eq (s : ℝ) : stbScTailB0 s = stbScTail0Exact s := by
  simp only [stbScTailB0, stbScTail0Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB0,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbScTail0Low (s : ℝ) : ℝ :=
  (193982953873300316561534936042017615412313 : ℝ) / 31250000000000000000000000000000000000000
    - (1224135449568300656337642514327042657470293 : ℝ) / 109375000000000000000000000000000000000000
    * s + (15547257629823825363378459106144099 : ℝ) / 1125000000000000000000000000000000 * s ^ 2
    + (7130496310909004826193196094157541 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (38036782922179472123560633 : ℝ) / 11250000000000000000000000 * s ^ 4
    + (10594911107686359471427741 : ℝ) / 28125000000000000000000000 * s ^ 5
    + (35363014969522681 : ℝ) / 2250000000000000000 * s ^ 6 + (24250395419497 : ℝ)
    / 375000000000000000 * s ^ 7

private theorem stbScTail0_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbScTail0Low s ≤ stbScTail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbScTail0Exact s - stbScTail0Low s =
      (692218857628199386835921160715073 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6264706545742603422611562769232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (7054904012130605437775579 : ℝ) / 22500000000000000000000 * hbGapHi * s ^ 2
      + (555977209032259157378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (826017401989793 : ℝ) / 225000000000000 * hbGapHi * s ^ 4 + (48325575153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (46813 : ℝ) / 22500000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    unfold stbScTail0Exact stbScTail0Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (692218857628199386835921160715073 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6264706545742603422611562769232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (7054904012130605437775579 : ℝ) / 22500000000000000000000 * hbGapHi * s ^ 2
      + (555977209032259157378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (826017401989793 : ℝ) / 225000000000000 * hbGapHi * s ^ 4 + (48325575153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (46813 : ℝ) / 22500000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbScTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbScTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbScTail0Low s =
      (193982953873300316561534936042017615412313 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (7056893840655114198839926837404777840262751 : ℝ)
      / 218750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (30328104054638308462471526454404174286739691 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5738024072362800213961305746947990760381579 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (8124534340712519572979647094792017595440993 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (368651262453623454836796668045117881173510989 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (210688847945752153752181993809175601640038389 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (3318671778917030459775711874870927245767363 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbScTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbScTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbScTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbScTail0Low s =
      (3318671778917030459775711874870927245767363 : ℝ) / 131250000000000000000000000000000000000000
      + (68885844420268022262133876526135879582767363 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (17131404015768585960349022374217869 : ℝ) / 225000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (17034923337489308142690870894157541 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (1375650981676819199809247 : ℝ)
      / 250000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (13285331603186268321427741 : ℝ)
      / 28125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (7276306315428311 : ℝ) / 450000000000000000
      * (s - (1 : ℝ)) ^ 6 + (24250395419497 : ℝ) / 375000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbScTail0Low
    ring
  rw [key]
  positivity

private theorem stbScTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbScTail0_iv0 hs h0
  exact stbScTail0_tail h0.le

private theorem stbScTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTailB0 s := by
  rw [stbScTail0_eq]
  exact le_trans (stbScTail0_low_nonneg hs) (stbScTail0_low_le hs)

private def stbScTailB1 (q : ℝ) : ℝ :=
  let p := (13 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := (-5 : ℝ) / 4 + q ^ 2
  bernB1 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbScTail1Exact (s : ℝ) : ℝ :=
  ((14672441648152612597731371696517923717 : ℝ) / 3125000000000000000000000000000000
    + (-2058259493831626014808886232145219 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2) + (
    (750841158338492682743870309371 : ℝ) / 187500000000000000000000000
    + (-6238020593007305073004475019232041 : ℝ) / 2187500000000000000000000000000 * Real.sqrt 2) * s
    + ((8416820674150229995469672013 : ℝ) / 6250000000000000000000000
    + (-568435068576357590782421 : ℝ) / 625000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (3677767369998929389 : ℝ) / 15625000000000000 + (-254972268107393007597641 : ℝ)
    / 1875000000000000000000 * Real.sqrt 2) * s ^ 3 + ((1727496761287080673 : ℝ) / 75000000000000000
    + (-696940946203307 : ℝ) / 75000000000000 * Real.sqrt 2) * s ^ 4 + (
    (45965291359 : ℝ) / 37500000000 + (-34067461590691 : ℝ) / 187500000000000 * Real.sqrt 2) * s ^ 5
    + ((262332349 : ℝ) / 9375000000 + (18109 : ℝ) / 3750000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (41 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem stbScTail1_eq (s : ℝ) : stbScTailB1 s = stbScTail1Exact s := by
  simp only [stbScTailB1, stbScTail1Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB1,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbScTail1Low (s : ℝ) : ℝ :=
  (1183491927822152861775835303067945596236939 : ℝ) / 31250000000000000000000000000000000000000
    - (9311971663136958896792646595229557167232637 : ℝ) / 328125000000000000000000000000000000000000
    * s + (1889674205096636802090267370453901 : ℝ) / 31250000000000000000000000000000 * s ^ 2
    + (4037342240580340049531885785282721 : ℝ) / 93750000000000000000000000000000 * s ^ 3
    + (37093671149420697239660467 : ℝ) / 3750000000000000000000000 * s ^ 4
    + (9082389528879252972209771 : ℝ) / 9375000000000000000000000 * s ^ 5 + (13054293300095833 : ℝ)
    / 375000000000000000 * s ^ 6 + (828325086531 : ℝ) / 6250000000000000 * s ^ 7

private theorem stbScTail1_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbScTail1Low s ≤ stbScTail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbScTail1Exact s - stbScTail1Low s =
      (2058259493831626014808886232145219 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6238020593007305073004475019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (568435068576357590782421 : ℝ) / 625000000000000000000 * hbGapHi * s ^ 2
      + (254972268107393007597641 : ℝ) / 1875000000000000000000 * hbGapHi * s ^ 3
      + (696940946203307 : ℝ) / 75000000000000 * hbGapHi * s ^ 4 + (34067461590691 : ℝ)
      / 187500000000000 * hbGapHi * s ^ 5 + (18109 : ℝ) / 3750000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    unfold stbScTail1Exact stbScTail1Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (2058259493831626014808886232145219 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6238020593007305073004475019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (568435068576357590782421 : ℝ) / 625000000000000000000 * hbGapHi * s ^ 2
      + (254972268107393007597641 : ℝ) / 1875000000000000000000 * hbGapHi * s ^ 3
      + (696940946203307 : ℝ) / 75000000000000 * hbGapHi * s ^ 4 + (34067461590691 : ℝ)
      / 187500000000000 * hbGapHi * s ^ 5 + (18109 : ℝ) / 3750000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbScTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbScTail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbScTail1Low s =
      (1183491927822152861775835303067945596236939 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (155349370063582552887462496360528888312364759 : ℝ)
      / 656250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (29990629234597018541701814952649416195579897 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (163436920854876566213532164858538390043434211 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (202751251736299173875264523090798624908968937 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (829070692070596069417535750718270784923510989 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (394459584604373478700588019408809109640038389 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (16264806570932493736414265829095742237302089 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbScTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbScTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbScTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbScTail1Low s =
      (16264806570932493736414265829095742237302089 : ℝ)
      / 131250000000000000000000000000000000000000
      + (87404322689131901036955642304770934332767363 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (12151276742304788538393253308604933 : ℝ) / 46875000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (8720654645581243010718909585282721 : ℝ)
      / 93750000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (57233989029010729134080009 : ℝ)
      / 3750000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (11066625764119354422209771 : ℝ)
      / 9375000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (13402189836438853 : ℝ) / 375000000000000000
      * (s - (1 : ℝ)) ^ 6 + (828325086531 : ℝ) / 6250000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbScTail1Low
    ring
  rw [key]
  positivity

private theorem stbScTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbScTail1_iv0 hs h0
  exact stbScTail1_tail h0.le

private theorem stbScTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTailB1 s := by
  rw [stbScTail1_eq]
  exact le_trans (stbScTail1_low_nonneg hs) (stbScTail1_low_le hs)

private def stbScTailB2 (q : ℝ) : ℝ :=
  let p := (13 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := (-5 : ℝ) / 4 + q ^ 2
  bernB2 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbScTail2Exact (s : ℝ) : ℝ :=
  ((14597996940773010377836886793567923717 : ℝ) / 3125000000000000000000000000000000
    + (-2039428509717806494110008982145219 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2) + (
    (748483021513215773820870309371 : ℝ) / 187500000000000000000000000
    + (-18631413894131189795192161807696123 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((247258127493327270401921066213 : ℝ) / 187500000000000000000000000
    + (-263065027489665589640101 : ℝ) / 300000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (2775127948762349583 : ℝ) / 12500000000000000 + (-460939057900363873011703 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((1764737147457102707 : ℝ) / 93750000000000000
    + (-3951807680587 : ℝ) / 585937500000 * Real.sqrt 2) * s ^ 4 + ((1020925919 : ℝ) / 2343750000
    + (13867228598851 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5 + ((-35088941 : ℝ) / 1562500000
    + (21827 : ℝ) / 312500 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (3781 : ℝ) / 1093750 * Real.sqrt
    2) * s ^ 7

private theorem stbScTail2_eq (s : ℝ) : stbScTailB2 s = stbScTail2Exact s := by
  simp only [stbScTailB2, stbScTail2Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB2,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbScTail2Low (s : ℝ) : ℝ :=
  (1770596510362425250628153423009838346236939 : ℝ) / 31250000000000000000000000000000000000000
    - (2531541040549100193269148645505243472410879 : ℝ) / 109375000000000000000000000000000000000000
    * s + (1179143716278551524162162431389981 : ℝ) / 15000000000000000000000000000000 * s ^ 2
    + (9033605875767509947493278046973343 : ℝ) / 187500000000000000000000000000000 * s ^ 3
    + (272045357690165273961647 : ℝ) / 29296875000000000000000 * s ^ 4
    + (4002974113698021639883687 : ℝ) / 4687500000000000000000000 * s ^ 5 + (2385025122584999 : ℝ)
    / 31250000000000000 * s ^ 6 + (76387735418871 : ℝ) / 15625000000000000 * s ^ 7

private theorem stbScTail2_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbScTail2Low s ≤ stbScTail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbScTail2Exact s - stbScTail2Low s =
      (2039428509717806494110008982145219 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (18631413894131189795192161807696123 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (263065027489665589640101 : ℝ) / 300000000000000000000 * hbGapHi * s ^ 2
      + (460939057900363873011703 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 3
      + (3951807680587 : ℝ) / 585937500000 * hbGapHi * s ^ 4 + (13867228598851 : ℝ) / 46875000000000
      * hbGapLo * s ^ 5 + (21827 : ℝ) / 312500 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    unfold stbScTail2Exact stbScTail2Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (2039428509717806494110008982145219 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (18631413894131189795192161807696123 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (263065027489665589640101 : ℝ) / 300000000000000000000 * hbGapHi * s ^ 2
      + (460939057900363873011703 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 3
      + (3951807680587 : ℝ) / 585937500000 * hbGapHi * s ^ 4 + (13867228598851 : ℝ) / 46875000000000
      * hbGapLo * s ^ 5 + (21827 : ℝ) / 312500 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbScTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbScTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbScTail2Low s =
      (1770596510362425250628153423009838346236939 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (81696146926660636894241220436471592020788253 : ℝ)
      / 218750000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (148257024239449711550284182936492322886739691 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (90873669997872198169611259523181621081144737 : ℝ)
      / 43750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (329208636879072333848397555528469091458968937 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (1277417331096091348290903578751423688673510989 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (573002746076376027508418237228442617640038389 : ℝ)
      / 656250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (22381192965465709165844403705578702737302089 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbScTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbScTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbScTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbScTail2Low s =
      (22381192965465709165844403705578702737302089 : ℝ)
      / 131250000000000000000000000000000000000000
      + (35056501285820632216022648744468663027589121 : ℝ)
      / 109375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (108243494863848368945175168266589583 : ℝ) / 375000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (17917442541701075316864916046973343 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (13942101109326189056656391 : ℝ)
      / 937500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (6630739457163408039883687 : ℝ)
      / 4687500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (3454453418449193 : ℝ) / 31250000000000000
      * (s - (1 : ℝ)) ^ 6 + (76387735418871 : ℝ) / 15625000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbScTail2Low
    ring
  rw [key]
  positivity

private theorem stbScTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbScTail2_iv0 hs h0
  exact stbScTail2_tail h0.le

private theorem stbScTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTailB2 s := by
  rw [stbScTail2_eq]
  exact le_trans (stbScTail2_low_nonneg hs) (stbScTail2_low_le hs)

private def stbScTailB3 (q : ℝ) : ℝ :=
  let p := (13 : ℝ) / 2 + q
  let L := (-9 : ℝ) / 4
  let U := (-5 : ℝ) / 4 + q ^ 2
  bernB3 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbScTail3Exact (s : ℝ) : ℝ :=
  ((4839676791478927273772467296872641239 : ℝ) / 3125000000000000000000000000000000
    + (-673386817264379866137043910715073 : ℝ) / 625000000000000000000000000000 * Real.sqrt 2) + (
    (82891905194868207210874478819 : ℝ) / 62500000000000000000000000
    + (-6182056954601877998790299519232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt 2) * s
    + ((60365225768963120136187993009 : ℝ) / 140625000000000000000000000
    + (-3160502265053325696307999 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (2162508564146296379 : ℝ) / 31250000000000000 + (-102237999772248182707031 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((613169481553282237 : ℝ) / 140625000000000000
    + (-1572174767033 : ℝ) / 1406250000000 * Real.sqrt 2) * s ^ 4 + ((-456156233 : ℝ) / 1562500000
    + (27590287850653 : ℝ) / 70312500000000 * Real.sqrt 2) * s ^ 5 + ((-136103777 : ℝ) / 3515625000
    + (96733 : ℝ) / 1406250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (18058 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem stbScTail3_eq (s : ℝ) : stbScTailB3 s = stbScTail3Exact s := by
  simp only [stbScTailB3, stbScTail3Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB3,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbScTail3Low (s : ℝ) : ℝ :=
  (781129429629835899163853055983910365412313 : ℝ) / 31250000000000000000000000000000000000000
    - (1954937157120703108277726884267301222410879 : ℝ) / 328125000000000000000000000000000000000000
    * s + (17979644717296344862645508062026119 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (2501970245232497149120428880845311 : ℝ) / 140625000000000000000000000000000 * s ^ 3
    + (195415196878156842849073 : ℝ) / 70312500000000000000000 * s ^ 4
    + (616384292769523655357587 : ℝ) / 2343750000000000000000000 * s ^ 5 + (8235960972873721 : ℝ)
    / 140625000000000000 * s ^ 6 + (60804448831613 : ℝ) / 11718750000000000 * s ^ 7

private theorem stbScTail3_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbScTail3Low s ≤ stbScTail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbScTail3Exact s - stbScTail3Low s =
      (673386817264379866137043910715073 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6182056954601877998790299519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (3160502265053325696307999 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 2
      + (102237999772248182707031 : ℝ) / 2812500000000000000000 * hbGapHi * s ^ 3
      + (1572174767033 : ℝ) / 1406250000000 * hbGapHi * s ^ 4 + (27590287850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (96733 : ℝ) / 1406250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold stbScTail3Exact stbScTail3Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (673386817264379866137043910715073 : ℝ) / 625000000000000000000000000000 * hbGapHi
      + (6182056954601877998790299519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (3160502265053325696307999 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 2
      + (102237999772248182707031 : ℝ) / 2812500000000000000000 * hbGapHi * s ^ 3
      + (1572174767033 : ℝ) / 1406250000000 * hbGapHi * s ^ 4 + (27590287850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (96733 : ℝ) / 1406250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbScTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbScTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbScTail3Low s =
      (781129429629835899163853055983910365412313 : ℝ) / 31250000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (110916151841344470960530945461100221270788253 : ℝ)
      / 656250000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (205197050850892957943007740690036397186739691 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (126407827611924391539685530951850445481144737 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (150844497188685605787071973722046519336322979 : ℝ)
      / 131250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (1713875596308003020237313486724576592423510989 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (746420162699356401714624316428076125640038389 : ℝ)
      / 1968750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (28310555597457268930575216170061663237302089 : ℝ)
      / 393750000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbScTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbScTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbScTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbScTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbScTail3Low s =
      (28310555597457268930575216170061663237302089 : ℝ)
      / 393750000000000000000000000000000000000000
      + (13580515733980445047528236084671227092529707 : ℝ)
      / 109375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (59417987955679385045704367432169851 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (1541793161295405988375855026948437 : ℝ)
      / 46875000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (7248229646895540573054221 : ℝ)
      / 1406250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (1695359075149670355357587 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (13343534674729213 : ℝ) / 140625000000000000
      * (s - (1 : ℝ)) ^ 6 + (60804448831613 : ℝ) / 11718750000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbScTail3Low
    ring
  rw [key]
  positivity

private theorem stbScTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbScTail3_iv0 hs h0
  exact stbScTail3_tail h0.le

private theorem stbScTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbScTailB3 s := by
  rw [stbScTail3_eq]
  exact le_trans (stbScTail3_low_nonneg hs) (stbScTail3_low_le hs)

private def stbSp2TripleVal (s : ℝ) : ℝ :=
  let D := (3 : ℝ) + s
  let C2 := D * (D - 3) + (6 : ℝ)
  stbTriple_c0 D (stbQsp D (2 : ℝ)) (stbQspB2 D (2 : ℝ)) (stbQspB4 D (2 : ℝ)) +
    stbTriple_c1 D (stbQsp D (2 : ℝ)) (stbQspB2 D (2 : ℝ)) (stbQspB4 D (2 : ℝ)) * C2 +
    stbTriple_c2 D (stbQsp D (2 : ℝ)) (stbQspB2 D (2 : ℝ)) (stbQspB4 D (2 : ℝ)) * C2 ^ 2 +
    stbTriple_c3 D (stbQsp D (2 : ℝ)) (stbQspB2 D (2 : ℝ)) (stbQspB4 D (2 : ℝ)) * C2 ^ 3

private def stbSp2TripleExact (s : ℝ) : ℝ :=
  ((87986357403779302142608199045963525040783 : ℝ) / 3906250000000000000000000000000
    + (-15553733854352725247745170767135399169697 : ℝ) / 976562500000000000000000000000 * Real.sqrt
    2) + ((310997438760078723369460915064860973471553 : ℝ) / 3906250000000000000000000000000
    + (-2199056446517105658323139868266120521829411 : ℝ) / 39062500000000000000000000000000
    * Real.sqrt 2) * s + ((175375143222691759435852509445261107278117169 : ℝ)
    / 1562500000000000000000000000000000 + (-31001853569399813463605994347128986900467153 : ℝ)
    / 390625000000000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (5661706102372762629941979929276636896727643377 : ℝ) / 65625000000000000000000000000000000
    + (-11914827811623222452023931144416363088659349 : ℝ) / 195312500000000000000000000000000
    * Real.sqrt 2) * s ^ 3 + ((7991135076564172580503862348857519187657395063 : ℝ)
    / 196875000000000000000000000000000000 + (-23543847409417968931336083695634126248083223 : ℝ)
    / 820312500000000000000000000000000 * Real.sqrt 2) * s ^ 4 + (
    (798768702014344575321979040049564691917024047 : ℝ) / 65625000000000000000000000000000000
    + (-11766880299632021081746974249752911898258673 : ℝ) / 1367187500000000000000000000000000
    * Real.sqrt 2) * s ^ 5 + ((446841936364709858765688474494582623563531419 : ℝ)
    / 196875000000000000000000000000000000 + (-39495581868409949905447940620565547885386131 : ℝ)
    / 24609375000000000000000000000000000 * Real.sqrt 2) * s ^ 6 + (
    (176182652676575980295697968905177118081 : ℝ) / 820312500000000000000000000000
    + (-996653750206856778591729865258079587547 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s ^ 7 + ((-339643939323095438180851504996399 : ℝ) / 46875000000000000000000000
    + (180126420905208195561134819794781 : ℝ) / 35156250000000000000000000 * Real.sqrt 2) * s ^ 8
    + ((-1092975985106611336777176869 : ℝ) / 205078125000000000000
    + (10599909238661274850170596123 : ℝ) / 2812500000000000000000 * Real.sqrt 2) * s ^ 9 + (
    (-771586757933635707495647 : ℝ) / 984375000000000000 + (8526246035827443026141 : ℝ)
    / 15380859375000000 * Real.sqrt 2) * s ^ 10 + ((-1254077152678166687 : ℝ) / 20507812500000
    + (21288658831468061057 : ℝ) / 492187500000000 * Real.sqrt 2) * s ^ 11 + (
    (-63404025054613 : ℝ) / 24609375000 + (3738106508033 : ℝ) / 2050781250 * Real.sqrt 2) * s ^ 12
    + ((-25136736 : ℝ) / 546875 + (160120286 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 13

private theorem stbSp2Triple_eq (s : ℝ) : stbSp2TripleVal s = stbSp2TripleExact s := by
  simp only [stbSp2TripleVal, stbSp2TripleExact, stbTriple_c0, stbTriple_c1, stbTriple_c2,
    stbTriple_c3, stbQsp, stbQspB2, stbQspB4, stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3,
    stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp2TripleLow (s : ℝ) : ℝ :=
  (14399423512494698849187422944548630763074240057 : ℝ) / 48828125000000000000000000000000000000000
    + (1946824856364851529321018048775883836705751642091 : ℝ)
    / 1953125000000000000000000000000000000000000 * s
    + (27201445445555104470380746992496482964265984674793 : ℝ)
    / 19531250000000000000000000000000000000000000 * s ^ 2
    + (214931063907374646126858994750458218583939164224849 : ℝ)
    / 205078125000000000000000000000000000000000000 * s ^ 3
    + (55175301989832099569287599863492125806147543707389 : ℝ)
    / 123046875000000000000000000000000000000000000 * s ^ 4
    + (2848256940063901526721860787236668356748223681677 : ℝ)
    / 29296875000000000000000000000000000000000000 * s ^ 5
    + (302851076448353834350206545092111961283953581379 : ℝ)
    / 136718750000000000000000000000000000000000000 * s ^ 6
    - (1001456340887219453873055592459346720197784093 : ℝ)
    / 328125000000000000000000000000000000000000 * s ^ 7
    + (142429766364789846448862484199344799699 : ℝ) / 1171875000000000000000000000000000000 * s ^ 8
    + (268442206872130625638259778012828019 : ℝ) / 656250000000000000000000000000000 * s ^ 9
    + (188968725756092298759226891417 : ℝ) / 1538085937500000000000000000 * s ^ 10
    + (295279328466919876554587503 : ℝ) / 16406250000000000000000000 * s ^ 11
    + (843650007823985455463 : ℝ) / 615234375000000000000 * s ^ 12 + (3560934529387297 : ℝ)
    / 82031250000000000 * s ^ 13

private theorem stbSp2Triple_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp2TripleLow s ≤ stbSp2TripleExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp2TripleExact s - stbSp2TripleLow s =
      (15553733854352725247745170767135399169697 : ℝ) / 976562500000000000000000000000 * hbGapHi
      + (2199056446517105658323139868266120521829411 : ℝ) / 39062500000000000000000000000000
      * hbGapHi * s + (31001853569399813463605994347128986900467153 : ℝ)
      / 390625000000000000000000000000000 * hbGapHi * s ^ 2
      + (11914827811623222452023931144416363088659349 : ℝ) / 195312500000000000000000000000000
      * hbGapHi * s ^ 3 + (23543847409417968931336083695634126248083223 : ℝ)
      / 820312500000000000000000000000000 * hbGapHi * s ^ 4
      + (11766880299632021081746974249752911898258673 : ℝ) / 1367187500000000000000000000000000
      * hbGapHi * s ^ 5 + (39495581868409949905447940620565547885386131 : ℝ)
      / 24609375000000000000000000000000000 * hbGapHi * s ^ 6
      + (996653750206856778591729865258079587547 : ℝ) / 6562500000000000000000000000000 * hbGapHi
      * s ^ 7 + (180126420905208195561134819794781 : ℝ) / 35156250000000000000000000 * hbGapLo
      * s ^ 8 + (10599909238661274850170596123 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 9
      + (8526246035827443026141 : ℝ) / 15380859375000000 * hbGapLo * s ^ 10
      + (21288658831468061057 : ℝ) / 492187500000000 * hbGapLo * s ^ 11 + (3738106508033 : ℝ)
      / 2050781250 * hbGapLo * s ^ 12 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 13 := by
    unfold stbSp2TripleExact stbSp2TripleLow hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (15553733854352725247745170767135399169697 : ℝ) / 976562500000000000000000000000 * hbGapHi
      + (2199056446517105658323139868266120521829411 : ℝ) / 39062500000000000000000000000000
      * hbGapHi * s + (31001853569399813463605994347128986900467153 : ℝ)
      / 390625000000000000000000000000000 * hbGapHi * s ^ 2
      + (11914827811623222452023931144416363088659349 : ℝ) / 195312500000000000000000000000000
      * hbGapHi * s ^ 3 + (23543847409417968931336083695634126248083223 : ℝ)
      / 820312500000000000000000000000000 * hbGapHi * s ^ 4
      + (11766880299632021081746974249752911898258673 : ℝ) / 1367187500000000000000000000000000
      * hbGapHi * s ^ 5 + (39495581868409949905447940620565547885386131 : ℝ)
      / 24609375000000000000000000000000000 * hbGapHi * s ^ 6
      + (996653750206856778591729865258079587547 : ℝ) / 6562500000000000000000000000000 * hbGapHi
      * s ^ 7 + (180126420905208195561134819794781 : ℝ) / 35156250000000000000000000 * hbGapLo
      * s ^ 8 + (10599909238661274850170596123 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 9
      + (8526246035827443026141 : ℝ) / 15380859375000000 * hbGapLo * s ^ 10
      + (21288658831468061057 : ℝ) / 492187500000000 * hbGapLo * s ^ 11 + (3738106508033 : ℝ)
      / 2050781250 * hbGapLo * s ^ 12 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 13 := by
    positivity
  linarith

private theorem stbSp2Triple_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp2TripleLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp2TripleLow s =
      (14399423512494698849187422944548630763074240057 : ℝ)
      / 48828125000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 13
      + (9434525082862094930898477979941171833504356471731 : ℝ)
      / 1953125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 12
      + (710082441799171892083550508715519823176872471504113 : ℝ)
      / 19531250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 11
      + (68289563581372085136588845582784984523864592860644941 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 10
      + (3639882075791355100467004526787871181147247412168921 : ℝ)
      / 7031250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 9
      + (473333670405372019541454550042647092553920940724734353 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 8
      + (778385382233868836479394057573842220683243970358453811 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 7
      + (956071125291249696470171827001098541859557738514615719 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 6
      + (292372385521329880777731685837963408538023135224474609 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s) ^ 5
      + (118722160587212336736233203931829714728048434847580281 : ℝ)
      / 82031250000000000000000000000000000000000000 * s ^ 9 * ((1 : ℝ) - s) ^ 4
      + (216047286128339549466363320287183791510897914838414491 : ℝ)
      / 307617187500000000000000000000000000000000000 * s ^ 10 * ((1 : ℝ) - s) ^ 3
      + (11864809878251826096477755293054708019500010372042147 : ℝ)
      / 51269531250000000000000000000000000000000000 * s ^ 11 * ((1 : ℝ) - s) ^ 2
      + (14276077880770601808042000441246410566467330366061627 : ℝ)
      / 307617187500000000000000000000000000000000000 * s ^ 12 * ((1 : ℝ) - s)
      + (328988783147906066256949090897654362604844379837673 : ℝ)
      / 76904296875000000000000000000000000000000000 * s ^ 13 := by
    unfold stbSp2TripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp2TripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp2Triple_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp2TripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp2TripleLow s =
      (328988783147906066256949090897654362604844379837673 : ℝ)
      / 76904296875000000000000000000000000000000000
      + (943779614306837879106450761810538762994859128499123 : ℝ)
      / 102539062500000000000000000000000000000000000 * (s - (1 : ℝ))
      + (420070840401737925755107137239913742017257391477889 : ℝ)
      / 51269531250000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (167456232375113338335179988440061601314419441513963 : ℝ)
      / 43945312500000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (46925884037173065685577835785330237319704139260239 : ℝ)
      / 49218750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (56712067840986329633483541431050748059757012921 : ℝ)
      / 390625000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (22177803926959500976416273471086102116671449930387 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (11316789024620460960153129516453289973127975907 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (106936177743221714957369985353418565735393 : ℝ) / 8203125000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (277524053343257917307576812570289717 : ℝ)
      / 93750000000000000000000000000000 * (s - (1 : ℝ)) ^ 9 + (2607093183769601607080161015543 : ℝ)
      / 6152343750000000000000000000 * (s - (1 : ℝ)) ^ 10 + (88685415661291007928963929 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 11 + (1190841124439246912963 : ℝ)
      / 615234375000000000000 * (s - (1 : ℝ)) ^ 12 + (3560934529387297 : ℝ) / 82031250000000000
      * (s - (1 : ℝ)) ^ 13 := by
    unfold stbSp2TripleLow
    ring
  rw [key]
  positivity

private theorem stbSp2Triple_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TripleLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp2Triple_iv0 hs h0
  exact stbSp2Triple_tail h0.le

private theorem stbSp2Triple_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TripleVal s := by
  rw [stbSp2Triple_eq]
  exact le_trans (stbSp2Triple_low_nonneg hs) (stbSp2Triple_low_le hs)

private def stbSp2TailB0 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (6 : ℝ)
  bernB0 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L

private def stbSp2Tail0Exact (s : ℝ) : ℝ :=
  ((27001235982978186942374513497547641239 : ℝ) / 3125000000000000000000000000000000
    + (-1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (172123980589361421728759254567 : ℝ) / 31250000000000000000000000
    + (-22688599520177947067090152519232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((809257892975923573862759254567 : ℝ) / 562500000000000000000000000
    + (-1011622487556149872136583 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (6261080603722235507 : ℝ) / 31250000000000000 + (-1013268003505108757378861 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((17901856696822235507 : ℝ)
    / 1125000000000000000 + (-56764575153061 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (4311398553 : ℝ) / 6250000000 + (-27596475153061 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((1437132851 : ℝ) / 112500000000 + (3601 : ℝ) / 1250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (3601 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem stbSp2Tail0_eq (s : ℝ) : stbSp2TailB0 s = stbSp2Tail0Exact s := by
  simp only [stbSp2TailB0, stbSp2Tail0Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB0,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp2Tail0Low (s : ℝ) : ℝ :=
  (10443466541890101651220780636343306456823909 : ℝ) / 15625000000000000000000000000000000000000
    + (202975538546094267488740300211466191777589121 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (165465284116198604934602908709253607 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 + (41050583222868730010895293694157541 : ℝ)
    / 562500000000000000000000000000000 * s ^ 3 + (53384529064222243777849669 : ℝ)
    / 5625000000000000000000000 * s ^ 4 + (17449928016732922371427741 : ℝ)
    / 28125000000000000000000000 * s ^ 5 + (18954653244284933 : ℝ) / 1125000000000000000 * s ^ 6
    + (24250395419497 : ℝ) / 375000000000000000 * s ^ 7

private theorem stbSp2Tail0_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp2Tail0Low s ≤ stbSp2Tail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp2Tail0Exact s - stbSp2Tail0Low s =
      (1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (22688599520177947067090152519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (1011622487556149872136583 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (1013268003505108757378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (56764575153061 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (27596475153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (3601 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    unfold stbSp2Tail0Exact stbSp2Tail0Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (22688599520177947067090152519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (1011622487556149872136583 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (1013268003505108757378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (56764575153061 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (27596475153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (3601 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp2Tail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp2Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp2Tail0Low s =
      (10443466541890101651220780636343306456823909 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (13579415001593275079829648857452595632271123 : ℝ)
      / 2563476562500000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3551966035190729771599594655185955941324927157 : ℝ)
      / 196875000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3368140271609867424863197702782371412528822979 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (7679742976962625155871836193234200630690413321 : ℝ)
      / 196875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (730719908072437391758186911798854593760265057 : ℝ)
      / 27343750000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3341189571807175759368492729864620482568649349 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (163823746466642831308787559793999639111267363 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp2Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp2Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp2Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp2Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp2Tail0Low s =
      (163823746466642831308787559793999639111267363 : ℝ)
      / 98437500000000000000000000000000000000000
      + (1444093537243470913509650995986113290082767363 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (10809355353782419228709471313057541 : ℝ) / 18750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (66085200130106584918820709494157541 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (7226878753187177204927741 : ℝ)
      / 562500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (20331320376161370096427741 : ℝ)
      / 28125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (1946391154809437 : ℝ) / 112500000000000000
      * (s - (1 : ℝ)) ^ 6 + (24250395419497 : ℝ) / 375000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp2Tail0Low
    ring
  rw [key]
  positivity

private theorem stbSp2Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp2Tail0_iv0 hs h0
  exact stbSp2Tail0_tail h0.le

private theorem stbSp2Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TailB0 s := by
  rw [stbSp2Tail0_eq]
  exact le_trans (stbSp2Tail0_low_nonneg hs) (stbSp2Tail0_low_le hs)

private def stbSp2TailB1 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB1 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp2Tail1Exact (s : ℝ) : ℝ :=
  ((81003707948934560827123540492642923717 : ℝ) / 3125000000000000000000000000000000
    + (-5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (40383381852865026254655457329 : ℝ) / 2500000000000000000000000
    + (-21981358094765785602698783269232041 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((76189561158646123202259016039 : ℝ) / 18750000000000000000000000
    + (-2768001560780425047675433 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (6760164667178400109 : ℝ) / 12500000000000000 + (-139819360350917352532547 : ℝ)
    / 625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((1022009362094026891 : ℝ) / 25000000000000000
    + (-119076898334443 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (20826946403 : ℝ) / 12500000000 + (-2349737196897 : ℝ) / 62500000000000 * Real.sqrt 2) * s ^ 5
    + ((262332349 : ℝ) / 9375000000 + (1639 : ℝ) / 250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (41 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem stbSp2Tail1_eq (s : ℝ) : stbSp2TailB1 s = stbSp2Tail1Exact s := by
  simp only [stbSp2TailB1, stbSp2Tail1Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB1,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp2Tail1Low (s : ℝ) : ℝ :=
  (31330399625670304953662341909029919370471727 : ℝ) / 15625000000000000000000000000000000000000
    + (212456219205386334194578176680140632527589121 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (174713809394758482076041844249148419 : ℝ)
    / 187500000000000000000000000000000 * s ^ 2 + (7013689883367812471199419611760907 : ℝ)
    / 31250000000000000000000000000000 * s ^ 3 + (17130225822814986090847283 : ℝ)
    / 625000000000000000000000 * s ^ 4 + (5040585090155974907403257 : ℝ) / 3125000000000000000000000
    * s ^ 5 + (2794027600617329 : ℝ) / 75000000000000000 * s ^ 6 + (828325086531 : ℝ)
    / 6250000000000000 * s ^ 7

private theorem stbSp2Tail1_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp2Tail1Low s ≤ stbSp2Tail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp2Tail1Exact s - stbSp2Tail1Low s =
      (5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (21981358094765785602698783269232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (2768001560780425047675433 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (139819360350917352532547 : ℝ) / 625000000000000000000 * hbGapHi * s ^ 3
      + (119076898334443 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (2349737196897 : ℝ)
      / 62500000000000 * hbGapHi * s ^ 5 + (1639 : ℝ) / 250000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    unfold stbSp2Tail1Exact stbSp2Tail1Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (21981358094765785602698783269232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (2768001560780425047675433 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (139819360350917352532547 : ℝ) / 625000000000000000000 * hbGapHi * s ^ 3
      + (119076898334443 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (2349737196897 : ℝ)
      / 62500000000000 * hbGapHi * s ^ 5 + (1639 : ℝ) / 250000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp2Tail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp2Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp2Tail1Low s =
      (31330399625670304953662341909029919370471727 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (6826741409621997175484503633682057350315249 : ℝ)
      / 427246093750000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3589333469411677168740114637912147112224927157 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3419076316508955792881079929684685739078822979 : ℝ)
      / 32812500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (7827255377051510724087062925114896823090413321 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (6726024898332208781448942063774889344904885513 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (10281152350386692744284527356438936293205948047 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (56141161910689625664871933634984982037089121 : ℝ)
      / 10937500000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp2Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp2Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp2Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp2Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp2Tail1Low s =
      (56141161910689625664871933634984982037089121 : ℝ) / 10937500000000000000000000000000000000000
      + (1508491650858128645338578706907909934582767363 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (66984856542073466166619692172168949 : ℝ) / 37500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (32901666231525083540327605735282721 : ℝ)
      / 93750000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (1126148175042549281162527 : ℝ)
      / 31250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (5747789403718882657403257 : ℝ)
      / 3125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (2863606907885933 : ℝ) / 75000000000000000
      * (s - (1 : ℝ)) ^ 6 + (828325086531 : ℝ) / 6250000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp2Tail1Low
    ring
  rw [key]
  positivity

private theorem stbSp2Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp2Tail1_iv0 hs h0
  exact stbSp2Tail1_tail h0.le

private theorem stbSp2Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TailB1 s := by
  rw [stbSp2Tail1_eq]
  exact le_trans (stbSp2Tail1_low_nonneg hs) (stbSp2Tail1_low_le hs)

private def stbSp2TailB2 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB2 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp2Tail2Exact (s : ℝ) : ℝ :=
  ((81003707948934560827123540492642923717 : ℝ) / 3125000000000000000000000000000000
    + (-5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (123303151138385347795027167381 : ℝ) / 7812500000000000000000000
    + (-21274116669353624138307414019232041 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((709431000665858168404921066213 : ℝ) / 187500000000000000000000000
    + (-2476304022183588978941117 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (28495323700780427653 : ℝ) / 62500000000000000 + (-587997885052005973011703 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((2466322586207102707 : ℝ) / 93750000000000000
    + (14931595607011 : ℝ) / 6250000000000 * Real.sqrt 2) * s ^ 4 + ((469527161 : ℝ) / 1562500000
    + (68046578598851 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5 + ((-35088941 : ℝ) / 1562500000
    + (9132 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (3781 : ℝ) / 1093750 * Real.sqrt
    2) * s ^ 7

private theorem stbSp2Tail2_eq (s : ℝ) : stbSp2TailB2 s = stbSp2Tail2Exact s := by
  simp only [stbSp2TailB2, stbSp2Tail2Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB2,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp2Tail2Low (s : ℝ) : ℝ :=
  (31330399625670304953662341909029919370471727 : ℝ) / 15625000000000000000000000000000000000000
    + (221936899864678400900416053148815073277589121 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (184127590753631780962617485289043231 : ℝ)
    / 187500000000000000000000000000000 * s ^ 2 + (43908241917776127026104068146973343 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 + (55661391228719834797332821 : ℝ)
    / 1875000000000000000000000 * s ^ 4 + (3677273638579042529961229 : ℝ)
    / 1562500000000000000000000 * s ^ 5 + (279003780039071 : ℝ) / 1953125000000000 * s ^ 6
    + (76387735418871 : ℝ) / 15625000000000000 * s ^ 7

private theorem stbSp2Tail2_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp2Tail2Low s ≤ stbSp2Tail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp2Tail2Exact s - stbSp2Tail2Low s =
      (5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (21274116669353624138307414019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (2476304022183588978941117 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (587997885052005973011703 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 3
      + (14931595607011 : ℝ) / 6250000000000 * hbGapLo * s ^ 4 + (68046578598851 : ℝ)
      / 46875000000000 * hbGapLo * s ^ 5 + (9132 : ℝ) / 78125 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    unfold stbSp2Tail2Exact stbSp2Tail2Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (5284748358516905247584298881869767 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (21274116669353624138307414019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (2476304022183588978941117 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (587997885052005973011703 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 3
      + (14931595607011 : ℝ) / 6250000000000 * hbGapLo * s ^ 4 + (68046578598851 : ℝ)
      / 46875000000000 * hbGapLo * s ^ 5 + (9132 : ℝ) / 78125 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp2Tail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp2Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp2Tail2Low s =
      (31330399625670304953662341909029919370471727 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (13727550636894713622108365677275633768989873 : ℝ)
      / 854492187500000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3626758743260734263491432467563338283124927157 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (1156765335374286282905970960345666688542940993 : ℝ)
      / 10937500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (7976677798365278644416970441065593015490413321 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (6879282641253879384475901367698837345967385513 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (3516573537671594897353556045939670379568649349 : ℝ)
      / 109375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (173337324661469337594824515981410253111267363 : ℝ)
      / 32812500000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp2Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp2Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp2Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp2Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp2Tail2Low s =
      (173337324661469337594824515981410253111267363 : ℝ)
      / 32812500000000000000000000000000000000000
      + (1583892113288068939577047980879706579082767363 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (17704144738153436584364142856498163 : ℝ) / 9375000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (23717765627369951373663557115657781 : ℝ)
      / 62500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (16412703196303194115420039 : ℝ)
      / 375000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (5176906027146212429961229 : ℝ)
      / 1562500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (553348877648933 : ℝ) / 3125000000000000
      * (s - (1 : ℝ)) ^ 6 + (76387735418871 : ℝ) / 15625000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp2Tail2Low
    ring
  rw [key]
  positivity

private theorem stbSp2Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp2Tail2_iv0 hs h0
  exact stbSp2Tail2_tail h0.le

private theorem stbSp2Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TailB2 s := by
  rw [stbSp2Tail2_eq]
  exact le_trans (stbSp2Tail2_low_nonneg hs) (stbSp2Tail2_low_le hs)

private def stbSp2TailB3 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (6 : ℝ)
  let U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)
  bernB3 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp2Tail3Exact (s : ℝ) : ℝ :=
  ((27001235982978186942374513497547641239 : ℝ) / 3125000000000000000000000000000000
    + (-1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (321088623964179969451349414957 : ℝ) / 62500000000000000000000000
    + (-20566875243941462673916044769232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((162966015053528595752437993009 : ℝ) / 140625000000000000000000000
    + (-719924948959313803402267 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (3607445322853949061 : ℝ) / 31250000000000000 + (-64950599336153582707031 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((184428719728282237 : ℝ) / 140625000000000000
    + (23263253598851 : ℝ) / 3125000000000 * Real.sqrt 2) * s ^ 4 + ((-1070749223 : ℝ) / 1562500000
    + (103238137850653 : ℝ) / 70312500000000 * Real.sqrt 2) * s ^ 5 + ((-136103777 : ℝ) / 3515625000
    + (18421 : ℝ) / 156250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (18058 : ℝ) / 4921875 * Real.sqrt
    2) * s ^ 7

private theorem stbSp2Tail3_eq (s : ℝ) : stbSp2TailB3 s = stbSp2Tail3Exact s := by
  simp only [stbSp2TailB3, stbSp2Tail3Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB3,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp2Tail3Low (s : ℝ) : ℝ :=
  (10443466541890101651220780636343306456823909 : ℝ) / 15625000000000000000000000000000000000000
    + (231417580523970467606253929617489514027589121 : ℝ)
    / 328125000000000000000000000000000000000000 * s + (193706628192818501594329831828938043 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 + (11640803029547879708154486280845311 : ℝ)
    / 140625000000000000000000000000000 * s ^ 3 + (33297862264478660823953183 : ℝ)
    / 2812500000000000000000000 * s ^ 4 + (3260568655573903805357587 : ℝ)
    / 2343750000000000000000000 * s ^ 5 + (18001954149175993 : ℝ) / 140625000000000000 * s ^ 6
    + (60804448831613 : ℝ) / 11718750000000000 * s ^ 7

private theorem stbSp2Tail3_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp2Tail3Low s ≤ stbSp2Tail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp2Tail3Exact s - stbSp2Tail3Low s =
      (1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (20566875243941462673916044769232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (719924948959313803402267 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (64950599336153582707031 : ℝ) / 2812500000000000000000 * hbGapHi * s ^ 3
      + (23263253598851 : ℝ) / 3125000000000 * hbGapLo * s ^ 4 + (103238137850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (18421 : ℝ) / 156250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold stbSp2Tail3Exact stbSp2Tail3Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (1761582786172301749194766293956589 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (20566875243941462673916044769232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (719924948959313803402267 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (64950599336153582707031 : ℝ) / 2812500000000000000000 * hbGapHi * s ^ 3
      + (23263253598851 : ℝ) / 3125000000000 * hbGapLo * s ^ 4 + (103238137850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (18421 : ℝ) / 156250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp2Tail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp2Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp2Tail3Low s =
      (10443466541890101651220780636343306456823909 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (107825144176136194478497844431149631541791 : ℝ)
      / 20027160644531250000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3664241856737901055853548144139529454024927157 : ℝ)
      / 196875000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (3521805346634034223013071556839314392178822979 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (8128072257260026827666907673421289207890413321 : ℝ)
      / 196875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (7036402318331913471488295281040285347029885513 : ℝ)
      / 246093750000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (10829788322646934670892297853339085984205948047 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (178581816613591000092246337919865560111267363 : ℝ)
      / 98437500000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp2Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp2Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp2Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp2Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp2Tail3Low s =
      (178581816613591000092246337919865560111267363 : ℝ)
      / 98437500000000000000000000000000000000000
      + (556979613434811778521648600350501074527589121 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (15292818886860705827911427823963271 : ℝ) / 22500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (20642293627280751476159675080845311 : ℝ)
      / 140625000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (11754523562572086151219741 : ℝ)
      / 562500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (5316142755584277705357587 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (4621905570206297 : ℝ) / 28125000000000000
      * (s - (1 : ℝ)) ^ 6 + (60804448831613 : ℝ) / 11718750000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp2Tail3Low
    ring
  rw [key]
  positivity

private theorem stbSp2Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp2Tail3_iv0 hs h0
  exact stbSp2Tail3_tail h0.le

private theorem stbSp2Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp2TailB3 s := by
  rw [stbSp2Tail3_eq]
  exact le_trans (stbSp2Tail3_low_nonneg hs) (stbSp2Tail3_low_le hs)

private def stbSp4TripleVal (s : ℝ) : ℝ :=
  let D := (5 : ℝ) + s
  let C2 := D * (D - 3) + (20 : ℝ)
  stbTriple_c0 D (stbQsp D (4 : ℝ)) (stbQspB2 D (4 : ℝ)) (stbQspB4 D (4 : ℝ)) +
    stbTriple_c1 D (stbQsp D (4 : ℝ)) (stbQspB2 D (4 : ℝ)) (stbQspB4 D (4 : ℝ)) * C2 +
    stbTriple_c2 D (stbQsp D (4 : ℝ)) (stbQspB2 D (4 : ℝ)) (stbQspB4 D (4 : ℝ)) * C2 ^ 2 +
    stbTriple_c3 D (stbQsp D (4 : ℝ)) (stbQspB2 D (4 : ℝ)) (stbQspB4 D (4 : ℝ)) * C2 ^ 3

private def stbSp4TripleExact (s : ℝ) : ℝ :=
  ((2042559853818756509029409375957403173393931 : ℝ) / 7812500000000000000000000000000
    + (-361076855860835341212814585154103029016429 : ℝ) / 1953125000000000000000000000000
    * Real.sqrt 2) + ((605564629753004595055604352373848714154623093 : ℝ)
    / 781250000000000000000000000000000 + (-21409942238989705101665974135673603046156777 : ℝ)
    / 39062500000000000000000000000000 * Real.sqrt 2) * s + (
    (4300186101003845516793672450075899937675803139 : ℝ) / 5468750000000000000000000000000000
    + (-1520344129183739748532536853764500399270777163 : ℝ) / 2734375000000000000000000000000000
    * Real.sqrt 2) * s ^ 2 + ((8228971743280143747066307903907949377108283739 : ℝ)
    / 21875000000000000000000000000000000 + (-363670107329437941662807633576342645616798053 : ℝ)
    / 1367187500000000000000000000000000 * Real.sqrt 2) * s ^ 3 + (
    (1734637216986750419561349298070599582847040209 : ℝ) / 21875000000000000000000000000000000
    + (-229972502032931677723294271698943369846789837 : ℝ) / 4101562500000000000000000000000000
    * Real.sqrt 2) * s ^ 4 + ((-130556485191219912096301576573633540625415833 : ℝ)
    / 28125000000000000000000000000000000 + (40410542998322521942382889995454848810920157 : ℝ)
    / 12304687500000000000000000000000000 * Real.sqrt 2) * s ^ 5 + (
    (-487727701558861286158967376819314491394769527 : ℝ) / 65625000000000000000000000000000000
    + (129347780036033270794096075903967584268396369 : ℝ) / 24609375000000000000000000000000000
    * Real.sqrt 2) * s ^ 6 + ((-5378792972402209511665698246858443805757 : ℝ)
    / 2460937500000000000000000000000 + (10143902741278378944816470737816166332453 : ℝ)
    / 6562500000000000000000000000000 * Real.sqrt 2) * s ^ 7 + (
    (-361535974320839690029181924086524379 : ℝ) / 984375000000000000000000000
    + (63923176332215141820511860632288467 : ℝ) / 246093750000000000000000000 * Real.sqrt 2) * s ^ 8
    + ((-24718795761712171305247118107 : ℝ) / 615234375000000000000
    + (559461197016628389829963772861 : ℝ) / 19687500000000000000000 * Real.sqrt 2) * s ^ 9 + (
    (-2879459598339225748967647 : ℝ) / 984375000000000000 + (63649145777325465005657 : ℝ)
    / 30761718750000000 * Real.sqrt 2) * s ^ 10 + ((-402431436395775241 : ℝ) / 2929687500000
    + (15942953013746047019 : ℝ) / 164062500000000 * Real.sqrt 2) * s ^ 11 + (
    (-92814006174613 : ℝ) / 24609375000 + (16418228819099 : ℝ) / 6152343750 * Real.sqrt 2) * s ^ 12
    + ((-25136736 : ℝ) / 546875 + (160120286 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 13

private theorem stbSp4Triple_eq (s : ℝ) : stbSp4TripleVal s = stbSp4TripleExact s := by
  simp only [stbSp4TripleVal, stbSp4TripleExact, stbTriple_c0, stbTriple_c1, stbTriple_c2,
    stbTriple_c3, stbQsp, stbQspB2, stbQspB4, stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3,
    stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp4TripleLow (s : ℝ) : ℝ :=
  (8841738369891908749990607244370480509318182949 : ℝ) / 97656250000000000000000000000000000000000
    + (40174928278440376013172426405144787974042537537 : ℝ)
    / 1953125000000000000000000000000000000000000 * s
    + (88176273362352691595186850937280212172179131003603 : ℝ)
    / 136718750000000000000000000000000000000000000 * s ^ 2
    + (25256696625746211074569725640025143013334180871099 : ℝ)
    / 9765625000000000000000000000000000000000000 * s ^ 3
    + (712341779080181977145674991355191545475449827523397 : ℝ)
    / 205078125000000000000000000000000000000000000 * s ^ 4
    + (438224282929187831540842800619440310881812158709887 : ℝ)
    / 175781250000000000000000000000000000000000000 * s ^ 5
    + (916556827893218131624132031499369739114219522101151 : ℝ)
    / 820312500000000000000000000000000000000000000 * s ^ 6
    + (659071701663811289752220906603814352844461178083 : ℝ)
    / 1968750000000000000000000000000000000000000 * s ^ 7
    + (1702933857772379994536453999453881153618679 : ℝ) / 24609375000000000000000000000000000000
    * s ^ 8 + (19614806588096954000236636180033684057 : ℝ) / 1968750000000000000000000000000000
    * s ^ 9 + (3037274345808398132798942232709 : ℝ) / 3076171875000000000000000000 * s ^ 10
    + (151141972913017674935843929 : ℝ) / 2343750000000000000000000 * s ^ 11
    + (1538032241054508370463 : ℝ) / 615234375000000000000 * s ^ 12 + (3560934529387297 : ℝ)
    / 82031250000000000 * s ^ 13

private theorem stbSp4Triple_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp4TripleLow s ≤ stbSp4TripleExact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp4TripleExact s - stbSp4TripleLow s =
      (361076855860835341212814585154103029016429 : ℝ) / 1953125000000000000000000000000 * hbGapHi
      + (21409942238989705101665974135673603046156777 : ℝ) / 39062500000000000000000000000000
      * hbGapHi * s + (1520344129183739748532536853764500399270777163 : ℝ)
      / 2734375000000000000000000000000000 * hbGapHi * s ^ 2
      + (363670107329437941662807633576342645616798053 : ℝ) / 1367187500000000000000000000000000
      * hbGapHi * s ^ 3 + (229972502032931677723294271698943369846789837 : ℝ)
      / 4101562500000000000000000000000000 * hbGapHi * s ^ 4
      + (40410542998322521942382889995454848810920157 : ℝ) / 12304687500000000000000000000000000
      * hbGapLo * s ^ 5 + (129347780036033270794096075903967584268396369 : ℝ)
      / 24609375000000000000000000000000000 * hbGapLo * s ^ 6
      + (10143902741278378944816470737816166332453 : ℝ) / 6562500000000000000000000000000 * hbGapLo
      * s ^ 7 + (63923176332215141820511860632288467 : ℝ) / 246093750000000000000000000 * hbGapLo
      * s ^ 8 + (559461197016628389829963772861 : ℝ) / 19687500000000000000000 * hbGapLo * s ^ 9
      + (63649145777325465005657 : ℝ) / 30761718750000000 * hbGapLo * s ^ 10
      + (15942953013746047019 : ℝ) / 164062500000000 * hbGapLo * s ^ 11 + (16418228819099 : ℝ)
      / 6152343750 * hbGapLo * s ^ 12 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 13 := by
    unfold stbSp4TripleExact stbSp4TripleLow hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (361076855860835341212814585154103029016429 : ℝ) / 1953125000000000000000000000000 * hbGapHi
      + (21409942238989705101665974135673603046156777 : ℝ) / 39062500000000000000000000000000
      * hbGapHi * s + (1520344129183739748532536853764500399270777163 : ℝ)
      / 2734375000000000000000000000000000 * hbGapHi * s ^ 2
      + (363670107329437941662807633576342645616798053 : ℝ) / 1367187500000000000000000000000000
      * hbGapHi * s ^ 3 + (229972502032931677723294271698943369846789837 : ℝ)
      / 4101562500000000000000000000000000 * hbGapHi * s ^ 4
      + (40410542998322521942382889995454848810920157 : ℝ) / 12304687500000000000000000000000000
      * hbGapLo * s ^ 5 + (129347780036033270794096075903967584268396369 : ℝ)
      / 24609375000000000000000000000000000 * hbGapLo * s ^ 6
      + (10143902741278378944816470737816166332453 : ℝ) / 6562500000000000000000000000000 * hbGapLo
      * s ^ 7 + (63923176332215141820511860632288467 : ℝ) / 246093750000000000000000000 * hbGapLo
      * s ^ 8 + (559461197016628389829963772861 : ℝ) / 19687500000000000000000 * hbGapLo * s ^ 9
      + (63649145777325465005657 : ℝ) / 30761718750000000 * hbGapLo * s ^ 10
      + (15942953013746047019 : ℝ) / 164062500000000 * hbGapLo * s ^ 11 + (16418228819099 : ℝ)
      / 6152343750 * hbGapLo * s ^ 12 + (160120286 : ℝ) / 4921875 * hbGapLo * s ^ 13 := by
    positivity
  linarith

private theorem stbSp4Triple_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp4TripleLow s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp4TripleLow s =
      (8841738369891908749990607244370480509318182949 : ℝ)
      / 97656250000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 13
      + (2339026904450336651010730309941469720396770104277 : ℝ)
      / 1953125000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 12
      + (1087441043108439042945226000202858305687920440565483 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 11
      + (5049372971697441363268127269908143652451725949435559 : ℝ)
      / 136718750000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 10
      + (54989403257011314066846824810934420338844080866559269 : ℝ)
      / 410156250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 9
      + (33684943642812979094972905252066077839860605324657263 : ℝ)
      / 87890625000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 8
      + (2069528433573858725113435638899106606283074191494473721 : ℝ)
      / 2460937500000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s) ^ 7
      + (3408872559125518093002121244095835355568311816721383109 : ℝ)
      / 2460937500000000000000000000000000000000000000 * s ^ 7 * ((1 : ℝ) - s) ^ 6
      + (1382503443609754302365502356795915765014731689823408923 : ℝ)
      / 820312500000000000000000000000000000000000000 * s ^ 8 * ((1 : ℝ) - s) ^ 5
      + (522958801133540721937975605536119942353208226008230347 : ℝ)
      / 351562500000000000000000000000000000000000000 * s ^ 9 * ((1 : ℝ) - s) ^ 4
      + (2276633753056900944344721561047559297000362665022855309 : ℝ)
      / 2460937500000000000000000000000000000000000000 * s ^ 10 * ((1 : ℝ) - s) ^ 3
      + (945899453439219889812824690725012236453844496283772921 : ℝ)
      / 2460937500000000000000000000000000000000000000 * s ^ 11 * ((1 : ℝ) - s) ^ 2
      + (15718112865044429681004899472129085700510114338887707 : ℝ)
      / 164062500000000000000000000000000000000000000 * s ^ 12 * ((1 : ℝ) - s)
      + (8893150259670100388945040302585128625674556945439869 : ℝ)
      / 820312500000000000000000000000000000000000000 * s ^ 13 := by
    unfold stbSp4TripleLow
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp4TripleLow s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp4Triple_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp4TripleLow s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp4TripleLow s =
      (8893150259670100388945040302585128625674556945439869 : ℝ)
      / 820312500000000000000000000000000000000000000
      + (2644313503606368332232930469497231687944190614019983 : ℝ)
      / 58593750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (197636298494026038245082216546696908769870240516915007 : ℝ)
      / 2460937500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 2
      + (32941903529579765519390689856303470219280576297870749 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3
      + (124878868868616936794914809172037721818825557075655899 : ℝ)
      / 2460937500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 4
      + (8875033354318186475830304766230003419635088324072981 : ℝ)
      / 410156250000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 5
      + (15933766311979273416339638457708900860848995074529703 : ℝ)
      / 2460937500000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 6
      + (303809586099842793200999388502929124134712859787 : ℝ)
      / 218750000000000000000000000000000000000000 * (s - (1 : ℝ)) ^ 7
      + (5296699746690789470303911780475410610031179 : ℝ) / 24609375000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 8 + (5242222431564308726834645332130142673 : ℝ)
      / 218750000000000000000000000000000 * (s - (1 : ℝ)) ^ 9
      + (1647179497747359239217993987899 : ℝ) / 878906250000000000000000000 * (s - (1 : ℝ)) ^ 10
      + (1605714706187008236299067503 : ℝ) / 16406250000000000000000000 * (s - (1 : ℝ)) ^ 11
      + (1885223357669769827963 : ℝ) / 615234375000000000000 * (s - (1 : ℝ)) ^ 12
      + (3560934529387297 : ℝ) / 82031250000000000 * (s - (1 : ℝ)) ^ 13 := by
    unfold stbSp4TripleLow
    ring
  rw [key]
  positivity

private theorem stbSp4Triple_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TripleLow s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp4Triple_iv0 hs h0
  exact stbSp4Triple_tail h0.le

private theorem stbSp4Triple_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TripleVal s := by
  rw [stbSp4Triple_eq]
  exact le_trans (stbSp4Triple_low_nonneg hs) (stbSp4Triple_low_le hs)

private def stbSp4TailB0 (q : ℝ) : ℝ :=
  let p := (11 : ℝ) + q
  let L := (30 : ℝ)
  bernB0 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L

private def stbSp4Tail0Exact (s : ℝ) : ℝ :=
  ((59234783248606528500964487952747641239 : ℝ) / 3125000000000000000000000000000000
    + (-2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (1127504494395491244621450600079 : ℝ) / 93750000000000000000000000
    + (-39297821097224871911900104519232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((1609041674870165877590759254567 : ℝ) / 562500000000000000000000000
    + (-14531687172103194193502413 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (10824156222149398953 : ℝ) / 31250000000000000 + (-1390023385199783957378861 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((26245435315222235507 : ℝ)
    / 1125000000000000000 + (-551643126683671 : ℝ) / 112500000000000 * Real.sqrt 2) * s ^ 4 + (
    (15808461361 : ℝ) / 18750000000 + (-6577275153061 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((1437132851 : ℝ) / 112500000000 + (39611 : ℝ) / 11250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (3601 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem stbSp4Tail0_eq (s : ℝ) : stbSp4TailB0 s = stbSp4Tail0Exact s := by
  simp only [stbSp4TailB0, stbSp4Tail0Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB0,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp4Tail0Low (s : ℝ) : ℝ :=
  (86978373489545888392663597132710429626118111 : ℝ) / 15625000000000000000000000000000000000000
    + (389163384000101344750568227978208634592529707 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (581496220717575556722260327674198853 : ℝ)
    / 562500000000000000000000000000000 * s ^ 2 + (96545315829944509235443344894157541 : ℝ)
    / 562500000000000000000000000000000 * s ^ 3 + (92220117008623377520705151 : ℝ)
    / 5625000000000000000000000 * s ^ 4 + (23247608455251807171427741 : ℝ)
    / 28125000000000000000000000 * s ^ 5 + (19973169851903807 : ℝ) / 1125000000000000000 * s ^ 6
    + (24250395419497 : ℝ) / 375000000000000000 * s ^ 7

private theorem stbSp4Tail0_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp4Tail0Low s ≤ stbSp4Tail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp4Tail0Exact s - stbSp4Tail0Low s =
      (2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (39297821097224871911900104519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (14531687172103194193502413 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 2
      + (1390023385199783957378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (551643126683671 : ℝ) / 112500000000000 * hbGapHi * s ^ 4 + (6577275153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (39611 : ℝ) / 11250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    unfold stbSp4Tail0Exact stbSp4Tail0Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (39297821097224871911900104519232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (14531687172103194193502413 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 2
      + (1390023385199783957378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (551643126683671 : ℝ) / 112500000000000 * hbGapHi * s ^ 4 + (6577275153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (39611 : ℝ) / 11250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp4Tail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp4Tail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp4Tail0Low s =
      (86978373489545888392663597132710429626118111 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (2325551842493924937995542243740509843136158573 : ℝ)
      / 54687500000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (137104829248930440184288578890829012656100865031 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (69328171282900987349897707270944077404467207 : ℝ) / 273437500000000000000000000000000000000
      * s ^ 3 * ((1 : ℝ) - s) ^ 4 + (6060108050184680419095095450304147428149906267 : ℝ)
      / 21875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (89424291936590171280440865407265599086672885649 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (65186254957528622399194707073901908483864691129 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (848804200146151206937231289209938205606517363 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp4Tail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp4Tail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp4Tail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp4Tail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp4Tail0Low s =
      (848804200146151206937231289209938205606517363 : ℝ)
      / 82031250000000000000000000000000000000000
      + (6113297854748078983532721219732900787082767363 : ℝ)
      / 984375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (232816080691244616270824750289167869 : ℝ) / 140625000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (138283889168722783340510953494157541 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (3249401240565644615059247 : ℝ)
      / 156250000000000000000000 * (s - (1 : ℝ)) ^ 4 + (26281778305823085996427741 : ℝ)
      / 28125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (5120607038928311 : ℝ) / 281250000000000000
      * (s - (1 : ℝ)) ^ 6 + (24250395419497 : ℝ) / 375000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp4Tail0Low
    ring
  rw [key]
  positivity

private theorem stbSp4Tail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4Tail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp4Tail0_iv0 hs h0
  exact stbSp4Tail0_tail h0.le

private theorem stbSp4Tail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TailB0 s := by
  rw [stbSp4Tail0_eq]
  exact le_trans (stbSp4Tail0_low_nonneg hs) (stbSp4Tail0_low_le hs)

private def stbSp4TailB1 (q : ℝ) : ℝ :=
  let p := (11 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB1 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp4Tail1Exact (s : ℝ) : ℝ :=
  ((177704349745819585502893463858242923717 : ℝ) / 3125000000000000000000000000000000
    + (-8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (410785652199393593563034662749 : ℝ) / 12500000000000000000000000
    + (-33164705378738005217154347769232041 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((137437702310379143633059016039 : ℝ) / 18750000000000000000000000
    + (-10144873551873246634197991 : ℝ) / 3750000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (10686903114114507673 : ℝ) / 12500000000000000 + (-360466219318302657597641 : ℝ)
    / 1875000000000000000000 * Real.sqrt 2) * s ^ 3 + ((4249125359162080673 : ℝ) / 75000000000000000
    + (-115872418184711 : ℝ) / 37500000000000 * Real.sqrt 2) * s ^ 4 + (
    (25024263987 : ℝ) / 12500000000 + (39332488409309 : ℝ) / 187500000000000 * Real.sqrt 2) * s ^ 5
    + ((262332349 : ℝ) / 9375000000 + (1967 : ℝ) / 250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (41 : ℝ) / 437500 * Real.sqrt 2) * s ^ 7

private theorem stbSp4Tail1_eq (s : ℝ) : stbSp4TailB1 s = stbSp4Tail1Exact s := by
  simp only [stbSp4TailB1, stbSp4Tail1Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB1,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp4Tail1Low (s : ℝ) : ℝ :=
  (260935120468637665177990791398131288878354333 : ℝ) / 15625000000000000000000000000000000000000
    + (1249275649797282870334209516802197457027589121 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (219008711606442014697438627024180357 : ℝ)
    / 62500000000000000000000000000000 * s ^ 2 + (54662962548869448720690937435282721 : ℝ)
    / 93750000000000000000000000000000 * s ^ 3 + (98034716713922755016961391 : ℝ)
    / 1875000000000000000000000 * s ^ 4 + (14366283278506853852003411 : ℝ)
    / 6250000000000000000000000 * s ^ 5 + (2933186215154537 : ℝ) / 75000000000000000 * s ^ 6
    + (828325086531 : ℝ) / 6250000000000000 * s ^ 7

private theorem stbSp4Tail1_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp4Tail1Low s ≤ stbSp4Tail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp4Tail1Exact s - stbSp4Tail1Low s =
      (8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (33164705378738005217154347769232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (10144873551873246634197991 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 2
      + (360466219318302657597641 : ℝ) / 1875000000000000000000 * hbGapHi * s ^ 3
      + (115872418184711 : ℝ) / 37500000000000 * hbGapHi * s ^ 4 + (39332488409309 : ℝ)
      / 187500000000000 * hbGapLo * s ^ 5 + (1967 : ℝ) / 250000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    unfold stbSp4Tail1Exact stbSp4Tail1Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (33164705378738005217154347769232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (10144873551873246634197991 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 2
      + (360466219318302657597641 : ℝ) / 1875000000000000000000 * hbGapHi * s ^ 3
      + (115872418184711 : ℝ) / 37500000000000 * hbGapHi * s ^ 4 + (39332488409309 : ℝ)
      / 187500000000000 * hbGapLo * s ^ 5 + (1967 : ℝ) / 250000 * hbGapLo * s ^ 6
      + (41 : ℝ) / 437500 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp4Tail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp4Tail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp4Tail1Low s =
      (260935120468637665177990791398131288878354333 : ℝ)
      / 15625000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (7017548276380264232027879147655315306033475719 : ℝ)
      / 54687500000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (46236381852984707528890421033630799832033621677 : ℝ)
      / 109375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (634862542084791397567982105435334016966454863 : ℝ)
      / 820312500000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (55804849488546594132341794394409354316749156403 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (30664649066093055793249089962822948307515961883 : ℝ)
      / 54687500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (22470558026434282527405198269957848718954897043 : ℝ)
      / 109375000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (2646625941390479915839119916292571458819552089 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp4Tail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp4Tail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp4Tail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp4Tail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp4Tail1Low s =
      (2646625941390479915839119916292571458819552089 : ℝ)
      / 82031250000000000000000000000000000000000
      + (6693852279630590061279762846318454690082767363 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (349415047150773751749913121194745799 : ℝ) / 62500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (25499537636493106667294575761760907 : ℝ)
      / 31250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (48277113550309825067986603 : ℝ)
      / 750000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (15850271212901273352003411 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (3002765522423141 : ℝ) / 75000000000000000
      * (s - (1 : ℝ)) ^ 6 + (828325086531 : ℝ) / 6250000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp4Tail1Low
    ring
  rw [key]
  positivity

private theorem stbSp4Tail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4Tail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp4Tail1_iv0 hs h0
  exact stbSp4Tail1_tail h0.le

private theorem stbSp4Tail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TailB1 s := by
  rw [stbSp4Tail1_eq]
  exact le_trans (stbSp4Tail1_low_nonneg hs) (stbSp4Tail1_low_le hs)

private def stbSp4TailB2 (q : ℝ) : ℝ :=
  let p := (11 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB2 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp4Tail2Exact (s : ℝ) : ℝ :=
  ((177704349745819585502893463858242923717 : ℝ) / 3125000000000000000000000000000000
    + (-8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (463211883300738361596861356833 : ℝ) / 15625000000000000000000000
    + (-27031589660251138522408591019232041 : ℝ) / 2187500000000000000000000000000 * Real.sqrt
    2) * s + ((365500981761957688464307022071 : ℝ) / 62500000000000000000000000
    + (-4949080087715543574893569 : ℝ) / 3750000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (35107333631518308757 : ℝ) / 62500000000000000 + (404325178366896826988297 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((759508346602367569 : ℝ) / 31250000000000000
    + (667254801216437 : ℝ) / 18750000000000 * Real.sqrt 2) * s ^ 4 + ((48459869 : ℝ) / 1562500000
    + (160316378598851 : ℝ) / 46875000000000 * Real.sqrt 2) * s ^ 5 + ((-35088941 : ℝ) / 1562500000
    + (12913 : ℝ) / 78125 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ) + (3781 : ℝ) / 1093750 * Real.sqrt
    2) * s ^ 7

private theorem stbSp4Tail2_eq (s : ℝ) : stbSp4TailB2 s = stbSp4Tail2Exact s := by
  simp only [stbSp4TailB2, stbSp4Tail2Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB2,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp4Tail2Low (s : ℝ) : ℝ :=
  (260935120468637665177990791398131288878354333 : ℝ) / 15625000000000000000000000000000000000000
    + (1331061147594261706416714349669769010277589121 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (746550136218266977635503338970883289 : ℝ)
    / 187500000000000000000000000000000 * s ^ 2 + (89274738958174444866578968622319463 : ℝ)
    / 125000000000000000000000000000000 * s ^ 3 + (46644859913273470685622523 : ℝ)
    / 625000000000000000000000 * s ^ 4 + (7605846431817956729961229 : ℝ) / 1562500000000000000000000
    * s ^ 5 + (1650729268088381 : ℝ) / 7812500000000000 * s ^ 6 + (76387735418871 : ℝ)
    / 15625000000000000 * s ^ 7

private theorem stbSp4Tail2_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp4Tail2Low s ≤ stbSp4Tail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp4Tail2Exact s - stbSp4Tail2Low s =
      (8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (27031589660251138522408591019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (4949080087715543574893569 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 2
      + (404325178366896826988297 : ℝ) / 3750000000000000000000 * hbGapLo * s ^ 3
      + (667254801216437 : ℝ) / 18750000000000 * hbGapLo * s ^ 4 + (160316378598851 : ℝ)
      / 46875000000000 * hbGapLo * s ^ 5 + (12913 : ℝ) / 78125 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    unfold stbSp4Tail2Exact stbSp4Tail2Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (8875415212456113800156165744507493 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (27031589660251138522408591019232041 : ℝ) / 2187500000000000000000000000000 * hbGapHi * s
      + (4949080087715543574893569 : ℝ) / 3750000000000000000000 * hbGapHi * s ^ 2
      + (404325178366896826988297 : ℝ) / 3750000000000000000000 * hbGapLo * s ^ 3
      + (667254801216437 : ℝ) / 18750000000000 * hbGapLo * s ^ 4 + (160316378598851 : ℝ)
      / 46875000000000 * hbGapLo * s ^ 5 + (12913 : ℝ) / 78125 * hbGapLo * s ^ 6
      + (3781 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp4Tail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp4Tail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp4Tail2Low s =
      (260935120468637665177990791398131288878354333 : ℝ)
      / 15625000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (7058441025278753650069131564089101082658475719 : ℝ)
      / 54687500000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (140337951521747888269856928143830786336100865031 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (646129312669663761666652003553487300393017363 : ℝ)
      / 820312500000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (57135496618887871728531286416982489972249156403 : ℝ)
      / 65625000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (94757953586467997117379579630661246478797885649 : ℝ)
      / 164062500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (69862991257051144192233677206015724790364691129 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (2759946653687051266985273496716924610850802089 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp4Tail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp4Tail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp4Tail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp4Tail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp4Tail2Low s =
      (2759946653687051266985273496716924610850802089 : ℝ)
      / 82031250000000000000000000000000000000000
      + (7415515046186291283353980702058164313457767363 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (496795094935185258998873085588528349 : ℝ) / 75000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (133224925965953152599045970222319463 : ℝ)
      / 125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (63944370728201860745544981 : ℝ)
      / 625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (9747135797903643029961229 : ℝ)
      / 1562500000000000000000000 * (s - (1 : ℝ)) ^ 5 + (3836172684108859 : ℝ) / 15625000000000000
      * (s - (1 : ℝ)) ^ 6 + (76387735418871 : ℝ) / 15625000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp4Tail2Low
    ring
  rw [key]
  positivity

private theorem stbSp4Tail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4Tail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp4Tail2_iv0 hs h0
  exact stbSp4Tail2_tail h0.le

private theorem stbSp4Tail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TailB2 s := by
  rw [stbSp4Tail2_eq]
  exact le_trans (stbSp4Tail2_low_nonneg hs) (stbSp4Tail2_low_le hs)

private def stbSp4TailB3 (q : ℝ) : ℝ :=
  let p := (11 : ℝ) + q
  let L := (30 : ℝ)
  let U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)
  bernB3 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSp4Tail3Exact (s : ℝ) : ℝ :=
  ((59234783248606528500964487952747641239 : ℝ) / 3125000000000000000000000000000000
    + (-2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (1651766805408938924959717540919 : ℝ) / 187500000000000000000000000
    + (-20898473941764271827662834269232041 : ℝ) / 6562500000000000000000000000000 * Real.sqrt
    2) * s + ((193854860354102691194437993009 : ℝ) / 140625000000000000000000000
    + (1055693220369914984410853 : ℝ) / 11250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (1649316589059784149 : ℝ) / 31250000000000000 + (499196372702680617292969 : ℝ)
    / 2812500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-1290336925471717763 : ℝ)
    / 140625000000000000 + (964208233792271 : ℝ) / 28125000000000 * Real.sqrt 2) * s ^ 4 + (
    (-5389908101 : ℝ) / 4687500000 + (231813037850653 : ℝ) / 70312500000000 * Real.sqrt 2) * s ^ 5
    + ((-136103777 : ℝ) / 3515625000 + (238021 : ℝ) / 1406250 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (18058 : ℝ) / 4921875 * Real.sqrt 2) * s ^ 7

private theorem stbSp4Tail3_eq (s : ℝ) : stbSp4TailB3 s = stbSp4Tail3Exact s := by
  simp only [stbSp4TailB3, stbSp4Tail3Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB3,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSp4Tail3Low (s : ℝ) : ℝ :=
  (86978373489545888392663597132710429626118111 : ℝ) / 15625000000000000000000000000000000000000
    + (470948881797080180833073060845780187842529707 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (1700136449827741021483275487754040161 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 2 + (28480292452580691801341343848132551 : ℝ)
    / 93750000000000000000000000000000 * s ^ 3 + (110552897608350983288244227 : ℝ)
    / 2812500000000000000000000 * s ^ 4 + (2744272450528706968452529 : ℝ) / 781250000000000000000000
    * s ^ 5 + (28217101552886977 : ℝ) / 140625000000000000 * s ^ 6 + (60804448831613 : ℝ)
    / 11718750000000000 * s ^ 7

private theorem stbSp4Tail3_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSp4Tail3Low s ≤ stbSp4Tail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSp4Tail3Exact s - stbSp4Tail3Low s =
      (2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (20898473941764271827662834269232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (1055693220369914984410853 : ℝ) / 11250000000000000000000 * hbGapLo * s ^ 2
      + (499196372702680617292969 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (964208233792271 : ℝ) / 28125000000000 * hbGapLo * s ^ 4 + (231813037850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (238021 : ℝ) / 1406250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    unfold stbSp4Tail3Exact stbSp4Tail3Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (2958471737485371266718721914835831 : ℝ) / 312500000000000000000000000000 * hbGapHi
      + (20898473941764271827662834269232041 : ℝ) / 6562500000000000000000000000000 * hbGapHi * s
      + (1055693220369914984410853 : ℝ) / 11250000000000000000000 * hbGapLo * s ^ 2
      + (499196372702680617292969 : ℝ) / 2812500000000000000000 * hbGapLo * s ^ 3
      + (964208233792271 : ℝ) / 28125000000000 * hbGapLo * s ^ 4 + (231813037850653 : ℝ)
      / 70312500000000 * hbGapLo * s ^ 5 + (238021 : ℝ) / 1406250 * hbGapLo * s ^ 6 + (18058 : ℝ)
      / 4921875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSp4Tail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSp4Tail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSp4Tail3Low s =
      (86978373489545888392663597132710429626118111 : ℝ) / 15625000000000000000000000000000000000000
      * ((1 : ℝ) - s) ^ 7 + (2366444591392414356036794660174295619761158573 : ℝ)
      / 54687500000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (141991247137310813502277750344032813679725865031 : ℝ)
      / 984375000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (657756381564507431377978773152840350435517363 : ℝ)
      / 2460937500000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (58533834400217432458712453013757269937599156403 : ℝ)
      / 196875000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (97720238927778393490327437012963212937922885649 : ℝ)
      / 492187500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (24182055068570597884549471711057640818329897043 : ℝ)
      / 328125000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (962266154591803694434129166262746306950267363 : ℝ)
      / 82031250000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSp4Tail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSp4Tail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSp4Tail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSp4Tail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSp4Tail3Low s =
      (962266154591803694434129166262746306950267363 : ℝ)
      / 82031250000000000000000000000000000000000
      + (920465753333301853202048314766418592092529707 : ℝ)
      / 109375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (3033780089623492635617066428686811997 : ℝ) / 1125000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (15635686335791094200638980749377517 : ℝ)
      / 31250000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (168925689553919351020389749 : ℝ)
      / 2812500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (11309906191967593205357587 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (33324675254742469 : ℝ) / 140625000000000000
      * (s - (1 : ℝ)) ^ 6 + (60804448831613 : ℝ) / 11718750000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSp4Tail3Low
    ring
  rw [key]
  positivity

private theorem stbSp4Tail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4Tail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSp4Tail3_iv0 hs h0
  exact stbSp4Tail3_tail h0.le

private theorem stbSp4Tail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSp4TailB3 s := by
  rw [stbSp4Tail3_eq]
  exact le_trans (stbSp4Tail3_low_nonneg hs) (stbSp4Tail3_low_le hs)

private def stbSpRPairB0 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  bernB0 (stbPair_c0 D 1) (stbPair_c1 D 1) (stbPair_c2 D 1) (stbPair_c3 D 1) L

private def stbSpRPair0Exact (s : ℝ) : ℝ :=
  ((-740229062491718537772318812196880548849 : ℝ) / 1562500000000000000000000000000000
    + (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * Real.sqrt
    2) + ((-73410453988856738558016754686176709 : ℝ) / 273437500000000000000000000000
    + (625039680932773348555689974121361631 : ℝ) / 3281250000000000000000000000000 * Real.sqrt
    2) * s + ((-1806896799948774539063460670973 : ℝ) / 23437500000000000000000000
    + (1931474150948133088631031539723 : ℝ) / 35156250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-1644408252371186310360469 : ℝ) / 117187500000000000000 + (1570112051563565590912969 : ℝ)
    / 156250000000000000000 * Real.sqrt 2) * s ^ 3 + ((-38540511066344013289 : ℝ)
    / 23437500000000000 + (41648384648501720789 : ℝ) / 35156250000000000 * Real.sqrt 2) * s ^ 4 + (
    (-351906502719403 : ℝ) / 2929687500000 + (1021844282021959 : ℝ) / 11718750000000 * Real.sqrt
    2) * s ^ 5 + ((-971853777 : ℝ) / 195312500 + (3210365081 : ℝ) / 878906250 * Real.sqrt 2) * s ^ 6
    + ((-144464 : ℝ) / 1640625 + (36116 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem stbSpRPair0_eq (s : ℝ) : stbSpRPairB0 s = stbSpRPair0Exact s := by
  simp only [stbSpRPairB0, stbSpRPair0Exact, stbPair_c0, stbPair_c1, stbPair_c2, stbPair_c3, bernB0,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRPair0Low (s : ℝ) : ℝ :=
  (1147277903358768775398158573106839061256027071 : ℝ)
    / 78125000000000000000000000000000000000000000
    + (100471530942156634951165213378114496384780849 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (705724657158953325952368461999666434117 : ℝ)
    / 1171875000000000000000000000000000000 * s ^ 2 + (8378826380059242703067597037012959 : ℝ)
    / 46875000000000000000000000000000 * s ^ 3 + (12099375791084654517630856777 : ℝ)
    / 390625000000000000000000000 * s ^ 4 + (3748003138807758395608283 : ℝ)
    / 1171875000000000000000000 * s ^ 5 + (5559994706975453399 : ℝ) / 29296875000000000000 * s ^ 6
    + (219080276391619 : ℝ) / 41015625000000000 * s ^ 7

private theorem stbSpRPair0_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRPair0Low s ≤ stbSpRPair0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRPair0Exact s - stbSpRPair0Low s =
      (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (625039680932773348555689974121361631 : ℝ) / 3281250000000000000000000000000 * hbGapLo * s
      + (1931474150948133088631031539723 : ℝ) / 35156250000000000000000000 * hbGapLo * s ^ 2
      + (1570112051563565590912969 : ℝ) / 156250000000000000000 * hbGapLo * s ^ 3
      + (41648384648501720789 : ℝ) / 35156250000000000 * hbGapLo * s ^ 4 + (1021844282021959 : ℝ)
      / 11718750000000 * hbGapLo * s ^ 5 + (3210365081 : ℝ) / 878906250 * hbGapLo * s ^ 6
      + (36116 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold stbSpRPair0Exact stbSpRPair0Low hbGapLo
    ring
  have hrem : 0 ≤
      (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (625039680932773348555689974121361631 : ℝ) / 3281250000000000000000000000000 * hbGapLo * s
      + (1931474150948133088631031539723 : ℝ) / 35156250000000000000000000 * hbGapLo * s ^ 2
      + (1570112051563565590912969 : ℝ) / 156250000000000000000 * hbGapLo * s ^ 3
      + (41648384648501720789 : ℝ) / 35156250000000000 * hbGapLo * s ^ 4 + (1021844282021959 : ℝ)
      / 11718750000000 * hbGapLo * s ^ 5 + (3210365081 : ℝ) / 878906250 * hbGapLo * s ^ 6
      + (36116 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRPair0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRPair0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRPair0Low s =
      (1147277903358768775398158573106839061256027071 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (558574271975362844750335836972807595925449571479 : ℝ)
      / 546875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (10536401860197848831888772981569953708407984348311 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5736535048873736938040752938320481400083574184437 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (2805913787558125441733592147753894664206362306479 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (11636480698922081644538705059391376393409199654437 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (15487453833368722411504637321246689315453912389437 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (136610664240905929541417450879302268515328062071 : ℝ)
      / 78125000000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRPair0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRPair0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRPair0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRPair0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRPair0Low s =
      (136610664240905929541417450879302268515328062071 : ℝ)
      / 78125000000000000000000000000000000000000000
      + (918862762008889846216745591602148831259862547 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (530957625427006045798425497253879453039 : ℝ) / 390625000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (5290803685660619832847240496657653 : ℝ)
      / 15625000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (58593220167869646570333985331 : ℝ)
      / 1171875000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (5213850034316838611368283 : ℝ)
      / 1171875000000000000000000 * (s - (1 : ℝ)) ^ 5 + (6655396088933548399 : ℝ)
      / 29296875000000000000 * (s - (1 : ℝ)) ^ 6 + (219080276391619 : ℝ) / 41015625000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRPair0Low
    ring
  rw [key]
  positivity

private theorem stbSpRPair0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPair0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRPair0_iv0 hs h0
  exact stbSpRPair0_tail h0.le

private theorem stbSpRPair0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPairB0 s := by
  rw [stbSpRPair0_eq]
  exact le_trans (stbSpRPair0_low_nonneg hs) (stbSpRPair0_low_le hs)

private def stbSpRPairB1 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB1 (stbPair_c0 D 1) (stbPair_c1 D 1) (stbPair_c2 D 1) (stbPair_c3 D 1) L U

private def stbSpRPair1Exact (s : ℝ) : ℝ :=
  ((-2220687187475155613316956436590641646547 : ℝ) / 1562500000000000000000000000000000
    + (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * Real.sqrt
    2) + ((-288655263186782813742803267696431377 : ℝ) / 273437500000000000000000000000
    + (818427022428986328497475109822431631 : ℝ) / 1093750000000000000000000000000 * Real.sqrt
    2) * s + ((-33750281578157818598069292699269 : ℝ) / 93750000000000000000000000
    + (12002380061405846521433760016423 : ℝ) / 46875000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-6642341902314713327162273 : ℝ) / 93750000000000000000 + (6327168119486439864949273 : ℝ)
    / 125000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-400745101053232823831 : ℝ)
    / 46875000000000000 + (143991320075907878777 : ℝ) / 23437500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-3678664446298783 : ℝ) / 5859375000000 + (3553528944151283 : ℝ) / 7812500000000 * Real.sqrt
    2) * s ^ 5 + ((-20091170179 : ℝ) / 781250000 + (22110095179 : ℝ) / 1171875000 * Real.sqrt
    2) * s ^ 6 + ((-243556 : ℝ) / 546875 + (182667 : ℝ) / 546875 * Real.sqrt 2) * s ^ 7

private theorem stbSpRPair1_eq (s : ℝ) : stbSpRPairB1 s = stbSpRPair1Exact s := by
  simp only [stbSpRPairB1, stbSpRPair1Exact, stbPair_c0, stbPair_c1, stbPair_c2, stbPair_c3, bernB1,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRPair1Low (s : ℝ) : ℝ :=
  (3441833710076306326194475719320517183768081213 : ℝ)
    / 78125000000000000000000000000000000000000000
    + (280954218203739100122825382666250701227932547 : ℝ)
    / 109375000000000000000000000000000000000000 * s
    + (9878787448051226038766396317474053480251 : ℝ) / 4687500000000000000000000000000000000 * s ^ 2
    + (27453328865958250030698720601497103 : ℝ) / 37500000000000000000000000000000 * s ^ 3
    + (326192718829216814167128882149 : ℝ) / 2343750000000000000000000000 * s ^ 4
    + (36168869608414012290806213 : ℝ) / 2343750000000000000000000 * s ^ 5
    + (37721373297778427141 : ℝ) / 39062500000000000000 * s ^ 6 + (1477414879744079 : ℝ)
    / 54687500000000000 * s ^ 7

private theorem stbSpRPair1_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRPair1Low s ≤ stbSpRPair1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRPair1Exact s - stbSpRPair1Low s =
      (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (818427022428986328497475109822431631 : ℝ) / 1093750000000000000000000000000 * hbGapLo * s
      + (12002380061405846521433760016423 : ℝ) / 46875000000000000000000000 * hbGapLo * s ^ 2
      + (6327168119486439864949273 : ℝ) / 125000000000000000000 * hbGapLo * s ^ 3
      + (143991320075907878777 : ℝ) / 23437500000000000 * hbGapLo * s ^ 4 + (3553528944151283 : ℝ)
      / 7812500000000 * hbGapLo * s ^ 5 + (22110095179 : ℝ) / 1171875000 * hbGapLo * s ^ 6
      + (182667 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    unfold stbSpRPair1Exact stbSpRPair1Low hbGapLo
    ring
  have hrem : 0 ≤
      (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (818427022428986328497475109822431631 : ℝ) / 1093750000000000000000000000000 * hbGapLo * s
      + (12002380061405846521433760016423 : ℝ) / 46875000000000000000000000 * hbGapLo * s ^ 2
      + (6327168119486439864949273 : ℝ) / 125000000000000000000 * hbGapLo * s ^ 3
      + (143991320075907878777 : ℝ) / 23437500000000000 * hbGapLo * s ^ 4 + (3553528944151283 : ℝ)
      / 7812500000000 * hbGapLo * s ^ 5 + (22110095179 : ℝ) / 1171875000 * hbGapLo * s ^ 6
      + (182667 : ℝ) / 546875 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRPair1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRPair1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRPair1Low s =
      (3441833710076306326194475719320517183768081213 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (1573420942812434510597656223577958848144298714437 : ℝ)
      / 546875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (30261303911298099214474286943298829906643503044933 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5615560536314846778938194222366805316869574184437 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (25284887352186050369514441577500254140865560758311 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (35741708525248508501527603720930610857568348963311 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (48621265204021716985116363382257165751967087168311 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (438120583700120575330202334958819445410284186213 : ℝ)
      / 78125000000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRPair1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRPair1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRPair1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRPair1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRPair1Low s =
      (438120583700120575330202334958819445410284186213 : ℝ)
      / 78125000000000000000000000000000000000000000
      + (3156492119979201517684675971337858544668937641 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (8294011203207997442384629129607822368417 : ℝ) / 1562500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (54876390332805571801031163139033103 : ℝ)
      / 37500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (181067475052967859516019982383 : ℝ)
      / 781250000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (51078237387383917161566213 : ℝ)
      / 2343750000000000000000000 * (s - (1 : ℝ)) ^ 5 + (45108447696498822141 : ℝ)
      / 39062500000000000000 * (s - (1 : ℝ)) ^ 6 + (1477414879744079 : ℝ) / 54687500000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRPair1Low
    ring
  rw [key]
  positivity

private theorem stbSpRPair1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPair1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRPair1_iv0 hs h0
  exact stbSpRPair1_tail h0.le

private theorem stbSpRPair1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPairB1 s := by
  rw [stbSpRPair1_eq]
  exact le_trans (stbSpRPair1_low_nonneg hs) (stbSpRPair1_low_le hs)

private def stbSpRPairB2 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB2 (stbPair_c0 D 1) (stbPair_c1 D 1) (stbPair_c2 D 1) (stbPair_c3 D 1) L U

private def stbSpRPair2Exact (s : ℝ) : ℝ :=
  ((-2220687187475155613316956436590641646547 : ℝ) / 1562500000000000000000000000000000
    + (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * Real.sqrt
    2) + ((-357079164406995411811556271334332627 : ℝ) / 273437500000000000000000000000
    + (1011814363925199308439260245523501631 : ℝ) / 1093750000000000000000000000000 * Real.sqrt
    2) * s + ((-23863688412640476703887278673431 : ℝ) / 46875000000000000000000000
    + (2825588810938967058079315645659 : ℝ) / 7812500000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-25491275291042493439186051 : ℝ) / 234375000000000000000 + (24246954867346993231968551 : ℝ)
    / 312500000000000000000 * Real.sqrt 2) * s ^ 3 + ((-2583798916583316715267 : ℝ)
    / 187500000000000000 + (309039843853519798363 : ℝ) / 31250000000000000 * Real.sqrt 2) * s ^ 4
    + ((-24264510314802017 : ℝ) / 23437500000000 + (23421394322055767 : ℝ) / 31250000000000
    * Real.sqrt 2) * s ^ 5 + ((-66372731793 : ℝ) / 1562500000 + (24350990181 : ℝ) / 781250000
    * Real.sqrt 2) * s ^ 6 + ((-397598 : ℝ) / 546875 + (596397 : ℝ) / 1093750 * Real.sqrt 2) * s ^ 7

private theorem stbSpRPair2_eq (s : ℝ) : stbSpRPairB2 s = stbSpRPair2Exact s := by
  simp only [stbSpRPairB2, stbSpRPair2Exact, stbPair_c0, stbPair_c1, stbPair_c2, stbPair_c3, bernB2,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRPair2Low (s : ℝ) : ℝ :=
  (3441833710076306326194475719320517183768081213 : ℝ)
    / 78125000000000000000000000000000000000000000
    + (260493843581008295392155125198157913301522547 : ℝ)
    / 109375000000000000000000000000000000000000 * s
    + (5611384801218873161964367106177304875549 : ℝ) / 2343750000000000000000000000000000000 * s ^ 2
    + (90601609455623251172736883255107761 : ℝ) / 93750000000000000000000000000000 * s ^ 3
    + (1924555717940598988528697320093 : ℝ) / 9375000000000000000000000000 * s ^ 4
    + (231051924039286393261806337 : ℝ) / 9375000000000000000000000 * s ^ 5
    + (125113467460890108897 : ℝ) / 78125000000000000000 * s ^ 6 + (4823672595678089 : ℝ)
    / 109375000000000000 * s ^ 7

private theorem stbSpRPair2_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRPair2Low s ≤ stbSpRPair2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRPair2Exact s - stbSpRPair2Low s =
      (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (1011814363925199308439260245523501631 : ℝ) / 1093750000000000000000000000000 * hbGapLo * s
      + (2825588810938967058079315645659 : ℝ) / 7812500000000000000000000 * hbGapLo * s ^ 2
      + (24246954867346993231968551 : ℝ) / 312500000000000000000 * hbGapLo * s ^ 3
      + (309039843853519798363 : ℝ) / 31250000000000000 * hbGapLo * s ^ 4 + (23421394322055767 : ℝ)
      / 31250000000000 * hbGapLo * s ^ 5 + (24350990181 : ℝ) / 781250000 * hbGapLo * s ^ 6
      + (596397 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    unfold stbSpRPair2Exact stbSpRPair2Low hbGapLo
    ring
  have hrem : 0 ≤
      (785155822020161701415136290093726028849 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (1011814363925199308439260245523501631 : ℝ) / 1093750000000000000000000000000 * hbGapLo * s
      + (2825588810938967058079315645659 : ℝ) / 7812500000000000000000000 * hbGapLo * s ^ 2
      + (24246954867346993231968551 : ℝ) / 312500000000000000000 * hbGapLo * s ^ 3
      + (309039843853519798363 : ℝ) / 31250000000000000 * hbGapLo * s ^ 4 + (23421394322055767 : ℝ)
      / 31250000000000 * hbGapLo * s ^ 5 + (24350990181 : ℝ) / 781250000 * hbGapLo * s ^ 6
      + (596397 : ℝ) / 1093750 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRPair2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRPair2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRPair2Low s =
      (3441833710076306326194475719320517183768081213 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (1471119069698780486944304936237494908512248714437 : ℝ)
      / 546875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (28890263949287608888520782034378673688063053044933 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5491082503491494305025734876791404233655574184437 : ℝ)
      / 109375000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (25327300874454783661246830163052581303873860758311 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (36657550637289586882590997216285717534909098963311 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (51026242251980890663117451209051263557572437168311 : ℝ)
      / 1640625000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (470148322057401846574549449493232085274584186213 : ℝ)
      / 78125000000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRPair2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRPair2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRPair2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRPair2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRPair2Low s =
      (470148322057401846574549449493232085274584186213 : ℝ)
      / 78125000000000000000000000000000000000000000
      + (3617112218091436156668263573290770595558287641 : ℝ)
      / 328125000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (5309813536808395718306948390983295650183 : ℝ) / 781250000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (193836463974107555323593409758827761 : ℝ)
      / 93750000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (1106496865784555805950776335031 : ℝ)
      / 3125000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (329816231283347831867646337 : ℝ)
      / 9375000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (149231830439280553897 : ℝ)
      / 78125000000000000000 * (s - (1 : ℝ)) ^ 6 + (4823672595678089 : ℝ) / 109375000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRPair2Low
    ring
  rw [key]
  positivity

private theorem stbSpRPair2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPair2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRPair2_iv0 hs h0
  exact stbSpRPair2_tail h0.le

private theorem stbSpRPair2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPairB2 s := by
  rw [stbSpRPair2_eq]
  exact le_trans (stbSpRPair2_low_nonneg hs) (stbSpRPair2_low_le hs)

private def stbSpRPairB3 (x : ℝ) : ℝ :=
  let D := (7 : ℝ) + x
  let L := (7 + x) * (4 + x) + 42
  let U := (7 + x) * (4 + x) + (6 + x) * (7 + x)
  bernB3 (stbPair_c0 D 1) (stbPair_c1 D 1) (stbPair_c2 D 1) (stbPair_c3 D 1) L U

private def stbSpRPair3Exact (s : ℝ) : ℝ :=
  ((-740229062491718537772318812196880548849 : ℝ) / 1562500000000000000000000000000000
    + (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * Real.sqrt
    2) + ((-141834355209069336626769758324077959 : ℝ) / 273437500000000000000000000000
    + (1205201705421412288381045381224571631 : ℝ) / 3281250000000000000000000000000 * Real.sqrt
    2) * s + ((-4240936489383646593191821466297 : ℝ) / 18750000000000000000000000
    + (4515871003295279967130105546297 : ℝ) / 28125000000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-24425763733971790484002613 : ℝ) / 468750000000000000000 + (23212931458161049502842613 : ℝ)
    / 625000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-259769504099777505251 : ℝ)
    / 37500000000000000 + (279453850361309481251 : ℝ) / 56250000000000000 * Real.sqrt 2) * s ^ 4 + (
    (-4169284528651953 : ℝ) / 7812500000000 + (36217180234777577 : ℝ) / 93750000000000 * Real.sqrt
    2) * s ^ 5 + ((-137850948379 : ℝ) / 6250000000 + (455382605137 : ℝ) / 28125000000 * Real.sqrt
    2) * s ^ 6 + ((-246731 : ℝ) / 656250 + (246731 : ℝ) / 875000 * Real.sqrt 2) * s ^ 7

private theorem stbSpRPair3_eq (s : ℝ) : stbSpRPairB3 s = stbSpRPair3Exact s := by
  simp only [stbSpRPairB3, stbSpRPair3Exact, stbPair_c0, stbPair_c1, stbPair_c2, stbPair_c3, bernB3,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRPair3Low (s : ℝ) : ℝ :=
  (1147277903358768775398158573106839061256027071 : ℝ)
    / 78125000000000000000000000000000000000000000
    + (80011156319425830220494955910021708458370849 : ℝ)
    / 109375000000000000000000000000000000000000 * s + (277792052201488905931454116191948133821 : ℝ)
    / 312500000000000000000000000000000000 * s ^ 2 + (78107253560256734376845551650781843 : ℝ)
    / 187500000000000000000000000000000 * s ^ 3 + (185105636260471174051114470829 : ℝ)
    / 1875000000000000000000000000 * s ^ 4 + (39580437833257137792232583 : ℝ)
    / 3125000000000000000000000 * s ^ 5 + (789299618220927729823 : ℝ) / 937500000000000000000
    * s ^ 6 + (5986697937133741 : ℝ) / 262500000000000000 * s ^ 7

private theorem stbSpRPair3_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRPair3Low s ≤ stbSpRPair3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRPair3Exact s - stbSpRPair3Low s =
      (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (1205201705421412288381045381224571631 : ℝ) / 3281250000000000000000000000000 * hbGapLo * s
      + (4515871003295279967130105546297 : ℝ) / 28125000000000000000000000 * hbGapLo * s ^ 2
      + (23212931458161049502842613 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (279453850361309481251 : ℝ) / 56250000000000000 * hbGapLo * s ^ 4 + (36217180234777577 : ℝ)
      / 93750000000000 * hbGapLo * s ^ 5 + (455382605137 : ℝ) / 28125000000 * hbGapLo * s ^ 6
      + (246731 : ℝ) / 875000 * hbGapLo * s ^ 7 := by
    unfold stbSpRPair3Exact stbSpRPair3Low hbGapLo
    ring
  have hrem : 0 ≤
      (261718607340053900471712096697908676283 : ℝ) / 781250000000000000000000000000000 * hbGapLo
      + (1205201705421412288381045381224571631 : ℝ) / 3281250000000000000000000000000 * hbGapLo * s
      + (4515871003295279967130105546297 : ℝ) / 28125000000000000000000000 * hbGapLo * s ^ 2
      + (23212931458161049502842613 : ℝ) / 625000000000000000000 * hbGapLo * s ^ 3
      + (279453850361309481251 : ℝ) / 56250000000000000 * hbGapLo * s ^ 4 + (36217180234777577 : ℝ)
      / 93750000000000 * hbGapLo * s ^ 5 + (455382605137 : ℝ) / 28125000000 * hbGapLo * s ^ 6
      + (246731 : ℝ) / 875000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRPair3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRPair3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRPair3Low s =
      (1147277903358768775398158573106839061256027071 : ℝ)
      / 78125000000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (456272398861708821096984549632343656293399571479 : ℝ)
      / 546875000000000000000000000000000000000000000 * s * ((1 : ℝ) - s) ^ 6
      + (3055120632729119501978422690883265829942511449437 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5364247853956167411205416151594278150441574184437 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (8465280040342301931590358778814011155627386919437 : ℝ)
      / 328125000000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (12566618434929957258324261054746483070749949654437 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (5974764064893558887937183382680262373686420796479 : ℝ)
      / 546875000000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (169060608393159560170114565413714908379628062071 : ℝ)
      / 78125000000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRPair3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRPair3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRPair3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRPair3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRPair3Low s =
      (169060608393159560170114565413714908379628062071 : ℝ)
      / 78125000000000000000000000000000000000000000
      + (461841149274251912079686064518353627383070849 : ℝ)
      / 109375000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (897110559636033871833143928274857348821 : ℝ) / 312500000000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (179204636685711541116922889782381843 : ℝ)
      / 187500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (329022612791153854572502219829 : ℝ)
      / 1875000000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (56863104681959127638692583 : ℝ)
      / 3125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (938967066649271254823 : ℝ)
      / 937500000000000000000 * (s - (1 : ℝ)) ^ 6 + (5986697937133741 : ℝ) / 262500000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRPair3Low
    ring
  rw [key]
  positivity

private theorem stbSpRPair3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPair3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRPair3_iv0 hs h0
  exact stbSpRPair3_tail h0.le

private theorem stbSpRPair3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRPairB3 s := by
  rw [stbSpRPair3_eq]
  exact le_trans (stbSpRPair3_low_nonneg hs) (stbSpRPair3_low_le hs)

private def stbSpRTailB0 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  bernB0 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L

private def stbSpRTail0Exact (s : ℝ) : ℝ :=
  ((-37263871025009020146872520291252358761 : ℝ) / 3125000000000000000000000000000000
    + (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (-6315834688574463903240745433 : ℝ) / 31250000000000000000000000
    + (4662240572295525352490231826922653 : ℝ) / 2187500000000000000000000000000 * Real.sqrt 2) * s
    + ((510195691054787688230759254567 : ℝ) / 562500000000000000000000000
    + (-240606011317647472136583 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (5516497970122235507 : ℝ) / 31250000000000000 + (-773162351425607957378861 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((17157274063222235507 : ℝ)
    / 1125000000000000000 + (-58329375153061 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (4311398553 : ℝ) / 6250000000 + (-29161275153061 : ℝ) / 562500000000000 * Real.sqrt 2) * s ^ 5
    + ((1437132851 : ℝ) / 112500000000 + (3601 : ℝ) / 1250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (3601 : ℝ) / 78750000 * Real.sqrt 2) * s ^ 7

private theorem stbSpRTail0_eq (s : ℝ) : stbSpRTailB0 s = stbSpRTail0Exact s := by
  simp only [stbSpRTailB0, stbSpRTail0Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB0,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRTail0Low (s : ℝ) : ℝ :=
  (109721378386284511998568128844228083207604407 : ℝ) / 31250000000000000000000000000000000000000
    + (87875648859596999484700121746706262479733823 : ℝ) / 31250000000000000000000000000000000000000
    * s + (357074963076779915031683779109253607 : ℝ) / 562500000000000000000000000000000 * s ^ 2
    + (44626129296814914077898288894157541 : ℝ) / 562500000000000000000000000000000 * s ^ 3
    + (48665783274136742977849669 : ℝ) / 5625000000000000000000000 * s ^ 4
    + (17339279947612311171427741 : ℝ) / 28125000000000000000000000 * s ^ 5
    + (18954653244284933 : ℝ) / 1125000000000000000 * s ^ 6 + (24250395419497 : ℝ)
    / 375000000000000000 * s ^ 7

private theorem stbSpRTail0_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRTail0Low s ≤ stbSpRTail0Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRTail0Exact s - stbSpRTail0Low s =
      (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (4662240572295525352490231826922653 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (240606011317647472136583 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (773162351425607957378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (58329375153061 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (29161275153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (3601 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    unfold stbSpRTail0Exact stbSpRTail0Low hbGapLo hbGapHi
    ring
  have hrem : 0 ≤
      (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (4662240572295525352490231826922653 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (240606011317647472136583 : ℝ) / 1250000000000000000000 * hbGapHi * s ^ 2
      + (773162351425607957378861 : ℝ) / 11250000000000000000000 * hbGapHi * s ^ 3
      + (58329375153061 : ℝ) / 12500000000000 * hbGapHi * s ^ 4 + (29161275153061 : ℝ)
      / 562500000000000 * hbGapHi * s ^ 5 + (3601 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (3601 : ℝ)
      / 78750000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRTail0_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRTail0Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRTail0Low s =
      (109721378386284511998568128844228083207604407 : ℝ)
      / 31250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (13373832774431071616791828494629731952077573 : ℝ) / 488281250000000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (5132232606992880139483804963087174540728571873 : ℝ)
      / 56250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (4734044726006557345460163561395740443315945431 : ℝ)
      / 28125000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (10451382269909663485451618091424711314749495269 : ℝ)
      / 56250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (959091099294953018058733285482033161638924973 : ℝ)
      / 7812500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (4215774311597708557573986907413318838494901361 : ℝ)
      / 93750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (198183523021402161402081205018011468518604407 : ℝ)
      / 28125000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRTail0Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRTail0Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRTail0_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRTail0Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRTail0Low s =
      (198183523021402161402081205018011468518604407 : ℝ)
      / 28125000000000000000000000000000000000000
      + (1225523676705025625423723629020846280817604407 : ℝ)
      / 281250000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (17458786690267233881312466513057541 : ℝ) / 18750000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (67751118274194446425823704694157541 : ℝ)
      / 562500000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (6743939367266566004927741 : ℝ)
      / 562500000000000000000000 * (s - (1 : ℝ)) ^ 4 + (20220672307040758896427741 : ℝ)
      / 28125000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (1946391154809437 : ℝ) / 112500000000000000
      * (s - (1 : ℝ)) ^ 6 + (24250395419497 : ℝ) / 375000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRTail0Low
    ring
  rw [key]
  positivity

private theorem stbSpRTail0_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTail0Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRTail0_iv0 hs h0
  exact stbSpRTail0_tail h0.le

private theorem stbSpRTail0_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTailB0 s := by
  rw [stbSpRTail0_eq]
  exact le_trans (stbSpRTail0_low_nonneg hs) (stbSpRTail0_low_le hs)

private def stbSpRTailB1 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB1 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSpRTail1Exact (s : ℝ) : ℝ :=
  ((-111791613075027060440617560873757076283 : ℝ) / 3125000000000000000000000000000000
    + (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (-411522331303455948854398613007 : ℝ) / 31250000000000000000000000
    + (35986998247580603772601649480767959 : ℝ) / 2187500000000000000000000000000 * Real.sqrt 2) * s
    + ((-295447337915434333013578933787 : ℝ) / 187500000000000000000000000
    + (4539868591660802174160357 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-68926537092454189 : ℝ) / 31250000000000000 + (1677549586809309726988297 : ℝ)
    / 3750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((5651504199998571223 : ℝ)
    / 375000000000000000 + (378574545065141 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (6729340379 : ℝ) / 6250000000 + (56283917323893 : ℝ) / 62500000000000 * Real.sqrt 2) * s ^ 5 + (
    (220508647 : ℝ) / 12500000000 + (4609 : ℝ) / 1250000 * Real.sqrt 2) * s ^ 6 + ((0 : ℝ)
    + (1319 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem stbSpRTail1_eq (s : ℝ) : stbSpRTailB1 s = stbSpRTail1Exact s := by
  simp only [stbSpRTailB1, stbSpRTail1Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB1,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRTail1Low (s : ℝ) : ℝ :=
  (329164135158853535995704386532684249622813221 : ℝ) / 31250000000000000000000000000000000000000
    + (315524825706742806787979102923498801439201469 : ℝ)
    / 31250000000000000000000000000000000000000 * s + (1335208444280420709196190023406289827 : ℝ)
    / 375000000000000000000000000000000 * s ^ 2 + (78804739758760698940160387722319463 : ℝ)
    / 125000000000000000000000000000000 * s ^ 3 + (217130618799738259424903251 : ℝ)
    / 3750000000000000000000000 * s ^ 4 + (14689088301276127664670641 : ℝ)
    / 6250000000000000000000000 * s ^ 5 + (2856897500896333 : ℝ) / 125000000000000000 * s ^ 6
    + (8882608041743 : ℝ) / 125000000000000000 * s ^ 7

private theorem stbSpRTail1_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRTail1Low s ≤ stbSpRTail1Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRTail1Exact s - stbSpRTail1Low s =
      (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (35986998247580603772601649480767959 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (4539868591660802174160357 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (1677549586809309726988297 : ℝ) / 3750000000000000000000 * hbGapLo * s ^ 3
      + (378574545065141 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (56283917323893 : ℝ)
      / 62500000000000 * hbGapLo * s ^ 5 + (4609 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (1319 : ℝ)
      / 26250000 * hbGapLo * s ^ 7 := by
    unfold stbSpRTail1Exact stbSpRTail1Low hbGapLo
    ring
  have hrem : 0 ≤
      (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (35986998247580603772601649480767959 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (4539868591660802174160357 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (1677549586809309726988297 : ℝ) / 3750000000000000000000 * hbGapLo * s ^ 3
      + (378574545065141 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (56283917323893 : ℝ)
      / 62500000000000 * hbGapLo * s ^ 5 + (4609 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (1319 : ℝ)
      / 26250000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRTail1_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRTail1Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRTail1Low s =
      (329164135158853535995704386532684249622813221 : ℝ)
      / 31250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (40932402684667461855592340760192008574982719 : ℝ) / 488281250000000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (5350117897759849693442409542006731721778571873 : ℝ)
      / 18750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5048896545865264399570837803753889415615945431 : ℝ)
      / 9375000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (3804905821968767800874952370953297150216498423 : ℝ)
      / 6250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (9661276311040293375695367647455678985500324757 : ℝ)
      / 23437500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (14514046087416247086945692525289168340734704083 : ℝ)
      / 93750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (77754109987185301060427030196728706906201469 : ℝ)
      / 3125000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRTail1Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRTail1Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRTail1_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRTail1Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRTail1Low s =
      (77754109987185301060427030196728706906201469 : ℝ) / 3125000000000000000000000000000000000000
      + (1814317009892666135743983816023860109567604407 : ℝ)
      / 93750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (1091836023180861298352688924053582497 : ℝ) / 187500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (332252266300841240184244848166958389 : ℝ)
      / 375000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (131246407158706911209457587 : ℝ)
      / 1875000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (15555484289988857714670641 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (1459537878594267 : ℝ) / 62500000000000000
      * (s - (1 : ℝ)) ^ 6 + (8882608041743 : ℝ) / 125000000000000000 * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRTail1Low
    ring
  rw [key]
  positivity

private theorem stbSpRTail1_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTail1Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRTail1_iv0 hs h0
  exact stbSpRTail1_tail h0.le

private theorem stbSpRTail1_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTailB1 s := by
  rw [stbSpRTail1_eq]
  exact le_trans (stbSpRTail1_low_nonneg hs) (stbSpRTail1_low_le hs)

private def stbSpRTailB2 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB2 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSpRTail2Exact (s : ℝ) : ℝ :=
  ((-111791613075027060440617560873757076283 : ℝ) / 3125000000000000000000000000000000
    + (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (-160819431708237701199814997943 : ℝ) / 6250000000000000000000000
    + (57987274778274631487732603480767959 : ℝ) / 2187500000000000000000000000000 * Real.sqrt 2) * s
    + ((-1449400603246662548017917122141 : ℝ) / 187500000000000000000000000
    + (11714261566638482764730463 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-39354258263912898059 : ℝ) / 31250000000000000 + (1382848856569501482271091 : ℝ)
    / 750000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-15112082110301911547 : ℝ)
    / 125000000000000000 + (548736184983649 : ℝ) / 2500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-41578009601 : ℝ) / 6250000000 + (3025712828791319 : ℝ) / 187500000000000 * Real.sqrt
    2) * s ^ 5 + ((-6128723069 : ℝ) / 37500000000 + (173423 : ℝ) / 250000 * Real.sqrt 2) * s ^ 6 + (
    (0 : ℝ) + (356737 : ℝ) / 26250000 * Real.sqrt 2) * s ^ 7

private theorem stbSpRTail2_eq (s : ℝ) : stbSpRTailB2 s = stbSpRTail2Exact s := by
  simp only [stbSpRTailB2, stbSpRTail2Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB2,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRTail2Low (s : ℝ) : ℝ :=
  (329164135158853535995704386532684249622813221 : ℝ) / 31250000000000000000000000000000000000000
    + (367422704834694615121857840606878815439201469 : ℝ)
    / 31250000000000000000000000000000000000000 * s + (2071139067713610660956560157344843193 : ℝ)
    / 375000000000000000000000000000000 * s ^ 2 + (33704713644484210510719833372548189 : ℝ)
    / 25000000000000000000000000000000 * s ^ 3 + (47378851276101132155168813 : ℝ)
    / 250000000000000000000000 * s ^ 4 + (101055461009452704810702201 : ℝ)
    / 6250000000000000000000000 * s ^ 5 + (61319701450067753 : ℝ) / 75000000000000000 * s ^ 6
    + (2402391921900889 : ℝ) / 125000000000000000 * s ^ 7

private theorem stbSpRTail2_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRTail2Low s ≤ stbSpRTail2Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRTail2Exact s - stbSpRTail2Low s =
      (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (57987274778274631487732603480767959 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (11714261566638482764730463 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (1382848856569501482271091 : ℝ) / 750000000000000000000 * hbGapLo * s ^ 3
      + (548736184983649 : ℝ) / 2500000000000 * hbGapLo * s ^ 4 + (3025712828791319 : ℝ)
      / 187500000000000 * hbGapLo * s ^ 5 + (173423 : ℝ) / 250000 * hbGapLo * s ^ 6 + (356737 : ℝ)
      / 26250000 * hbGapLo * s ^ 7 := by
    unfold stbSpRTail2Exact stbSpRTail2Low hbGapLo
    ring
  have hrem : 0 ≤
      (10232402689478134426851077118130233 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (57987274778274631487732603480767959 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (11714261566638482764730463 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (1382848856569501482271091 : ℝ) / 750000000000000000000 * hbGapLo * s ^ 3
      + (548736184983649 : ℝ) / 2500000000000 * hbGapLo * s ^ 4 + (3025712828791319 : ℝ)
      / 187500000000000 * hbGapLo * s ^ 5 + (173423 : ℝ) / 250000 * hbGapLo * s ^ 6 + (356737 : ℝ)
      / 26250000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRTail2_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRTail2Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRTail2Low s =
      (329164135158853535995704386532684249622813221 : ℝ)
      / 31250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (41743307046041708860809196036494821293732719 : ℝ) / 488281250000000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (5573746793792135701032391504363827440478571873 : ℝ)
      / 18750000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5381157242004970807564346298506950260515945431 : ℝ)
      / 9375000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (12461756384988225184294163444233981190849495269 : ℝ)
      / 18750000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (10815595749613676850335575317688274164000324757 : ℝ)
      / 23437500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (16676959585812413751469866926034464746234704083 : ℝ)
      / 93750000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (91776643854676554449845831126398523406201469 : ℝ)
      / 3125000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRTail2Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRTail2Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRTail2_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRTail2Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRTail2Low s =
      (91776643854676554449845831126398523406201469 : ℝ) / 3125000000000000000000000000000000000000
      + (2596135623669662682997757610509225169067604407 : ℝ)
      / 93750000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (2039822224052908391851946648354755849 : ℝ) / 187500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (171372262045269588424646339837644567 : ℝ)
      / 75000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (177060239962570307493273133 : ℝ)
      / 625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (134237823252482514760702201 : ℝ)
      / 6250000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (178524368805128717 : ℝ)
      / 187500000000000000 * (s - (1 : ℝ)) ^ 6 + (2402391921900889 : ℝ) / 125000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRTail2Low
    ring
  rw [key]
  positivity

private theorem stbSpRTail2_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTail2Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRTail2_iv0 hs h0
  exact stbSpRTail2_tail h0.le

private theorem stbSpRTail2_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTailB2 s := by
  rw [stbSpRTail2_eq]
  exact le_trans (stbSpRTail2_low_nonneg hs) (stbSpRTail2_low_le hs)

private def stbSpRTailB3 (q : ℝ) : ℝ :=
  let p := (9 : ℝ) + q
  let L := (70 : ℝ)
  let U := (7 + q) * (4 + q) + (6 + q) * (7 + q)
  bernB3 (stbTail_c0 p) (stbTail_c1 p) (stbTail_c2 p) (stbTail_c3 p) L U

private def stbSpRTail3Exact (s : ℝ) : ℝ :=
  ((-37263871025009020146872520291252358761 : ℝ) / 3125000000000000000000000000000000
    + (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * Real.sqrt 2) + (
    (-398890661926307021047917122141 : ℝ) / 31250000000000000000000000
    + (26662517102989553067621185826922653 : ℝ) / 2187500000000000000000000000000 * Real.sqrt 2) * s
    + ((-590332820987779391356451062099 : ℝ) / 112500000000000000000000000
    + (6933786963660033118433523 : ℝ) / 1250000000000000000000 * Real.sqrt 2) * s ^ 2 + (
    (-34222190972698208363 : ℝ) / 31250000000000000 + (15300838536688985095722613 : ℝ)
    / 11250000000000000000000 * Real.sqrt 2) * s ^ 3 + ((-27977238494698136417 : ℝ)
    / 225000000000000000 + (2452793004700043 : ℝ) / 12500000000000 * Real.sqrt 2) * s ^ 4 + (
    (-45884939827 : ℝ) / 6250000000 + (9425941955305859 : ℝ) / 562500000000000 * Real.sqrt
    2) * s ^ 5 + ((-19878108379 : ℝ) / 112500000000 + (983107 : ℝ) / 1250000 * Real.sqrt 2) * s ^ 6
    + ((0 : ℝ) + (246731 : ℝ) / 15750000 * Real.sqrt 2) * s ^ 7

private theorem stbSpRTail3_eq (s : ℝ) : stbSpRTailB3 s = stbSpRTail3Exact s := by
  simp only [stbSpRTailB3, stbSpRTail3Exact, stbTail_c0, stbTail_c1, stbTail_c2, stbTail_c3, bernB3,
    stbPhiA_c0, stbPhiA_c1, stbPhiA_c2, stbPhiA_c3, stbPhiB_c0, stbPhiB_c1, stbPhiB_c2, stbPhiB_c3]
  ring

private def stbSpRTail3Low (s : ℝ) : ℝ :=
  (109721378386284511998568128844228083207604407 : ℝ) / 31250000000000000000000000000000000000000
    + (139773527987548807818578859430086276479733823 : ℝ)
    / 31250000000000000000000000000000000000000 * s + (2921941796455295139446336787283396559 : ℝ)
    / 1125000000000000000000000000000000 * s ^ 2 + (310622154134925084876057066003162427 : ℝ)
    / 375000000000000000000000000000000 * s ^ 3 + (1723033894904850747039963719 : ℝ)
    / 11250000000000000000000000 * s ^ 4 + (306688345562531405977430861 : ℝ)
    / 18750000000000000000000000 * s ^ 5 + (1052509843604795231 : ℝ) / 1125000000000000000 * s ^ 6
    + (1661572983129107 : ℝ) / 75000000000000000 * s ^ 7

private theorem stbSpRTail3_low_le {s : ℝ} (hs : 0 ≤ s) :
    stbSpRTail3Low s ≤ stbSpRTail3Exact s := by
  have hlo := hbGapLo_nonneg
  have hhi := hbGapHi_nonneg
  have hd : stbSpRTail3Exact s - stbSpRTail3Low s =
      (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (26662517102989553067621185826922653 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (6933786963660033118433523 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (15300838536688985095722613 : ℝ) / 11250000000000000000000 * hbGapLo * s ^ 3
      + (2452793004700043 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (9425941955305859 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (983107 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (246731 : ℝ)
      / 15750000 * hbGapLo * s ^ 7 := by
    unfold stbSpRTail3Exact stbSpRTail3Low hbGapLo
    ring
  have hrem : 0 ≤
      (3410800896492711475617025706043411 : ℝ) / 312500000000000000000000000000 * hbGapLo
      + (26662517102989553067621185826922653 : ℝ) / 2187500000000000000000000000000 * hbGapLo * s
      + (6933786963660033118433523 : ℝ) / 1250000000000000000000 * hbGapLo * s ^ 2
      + (15300838536688985095722613 : ℝ) / 11250000000000000000000 * hbGapLo * s ^ 3
      + (2452793004700043 : ℝ) / 12500000000000 * hbGapLo * s ^ 4 + (9425941955305859 : ℝ)
      / 562500000000000 * hbGapLo * s ^ 5 + (983107 : ℝ) / 1250000 * hbGapLo * s ^ 6 + (246731 : ℝ)
      / 15750000 * hbGapLo * s ^ 7 := by
    positivity
  linarith

private theorem stbSpRTail3_iv0 {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ (1 : ℝ)) :
    0 ≤ stbSpRTail3Low s := by
  have hz : 0 ≤ (1 : ℝ) - s := by linarith
  have key : (1 : ℝ) * stbSpRTail3Low s =
      (109721378386284511998568128844228083207604407 : ℝ)
      / 31250000000000000000000000000000000000000 * ((1 : ℝ) - s) ^ 7
      + (14184737135805318622008683770932544670827573 : ℝ) / 488281250000000000000000000000000000000
      * s * ((1 : ℝ) - s) ^ 6 + (5803119295089846434958843791520923159178571873 : ℝ)
      / 56250000000000000000000000000000000000000 * s ^ 2 * ((1 : ℝ) - s) ^ 5
      + (5731705433116902307302207039260011105415945431 : ℝ)
      / 28125000000000000000000000000000000000000 * s ^ 3 * ((1 : ℝ) - s) ^ 4
      + (13600253206070808211762633508508070931049495269 : ℝ)
      / 56250000000000000000000000000000000000000 * s ^ 4 * ((1 : ℝ) - s) ^ 3
      + (12110812211343391082728319970420869342500324757 : ℝ)
      / 70312500000000000000000000000000000000000 * s ^ 5 * ((1 : ℝ) - s) ^ 2
      + (2131466930842566111562690323697751239081633787 : ℝ)
      / 31250000000000000000000000000000000000000 * s ^ 6 * ((1 : ℝ) - s)
      + (36187241699946273884417893852022779968733823 : ℝ)
      / 3125000000000000000000000000000000000000 * s ^ 7 := by
    unfold stbSpRTail3Low
    ring
  have hprod : 0 ≤ (1 : ℝ) * stbSpRTail3Low s := by
    rw [key]
    positivity
  exact nonneg_of_mul_nonneg_right hprod (by norm_num)

private theorem stbSpRTail3_tail {s : ℝ} (hS : (1 : ℝ) ≤ s) : 0 ≤ stbSpRTail3Low s := by
  have hy : 0 ≤ s - (1 : ℝ) := by linarith
  have key : stbSpRTail3Low s =
      (36187241699946273884417893852022779968733823 : ℝ) / 3125000000000000000000000000000000000000
      + (401639988153673060346562245943843358729733823 : ℝ)
      / 31250000000000000000000000000000000000000 * (s - (1 : ℝ))
      + (3475842785546903896155643564655929201 : ℝ) / 562500000000000000000000000000000
      * (s - (1 : ℝ)) ^ 2 + (203001727821385898091735022467720809 : ℝ)
      / 125000000000000000000000000000000 * (s - (1 : ℝ)) ^ 3 + (1404849333147296030686128151 : ℝ)
      / 5625000000000000000000000 * (s - (1 : ℝ)) ^ 4 + (420662588084438740827430861 : ℝ)
      / 18750000000000000000000000 * (s - (1 : ℝ)) ^ 5 + (613487503416675733 : ℝ)
      / 562500000000000000 * (s - (1 : ℝ)) ^ 6 + (1661572983129107 : ℝ) / 75000000000000000
      * (s - (1 : ℝ)) ^ 7 := by
    unfold stbSpRTail3Low
    ring
  rw [key]
  positivity

private theorem stbSpRTail3_low_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTail3Low s := by
  rcases le_or_gt s ((1 : ℝ)) with h0 | h0
  · exact stbSpRTail3_iv0 hs h0
  exact stbSpRTail3_tail h0.le

private theorem stbSpRTail3_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stbSpRTailB3 s := by
  rw [stbSpRTail3_eq]
  exact le_trans (stbSpRTail3_low_nonneg hs) (stbSpRTail3_low_le hs)

end StbCases
/-! ## E. Positivity of `stbAlpha` on every unitary block carrying `b_4` -/

section StbPositivity

/-- Scalars (`Δ > 1/2`, no gap): exact triple and tail from `Δ + 6`. -/
theorem stbAlpha_scalar_nonneg {Δ : ℝ} (B : Unitary3DBlockData7B4 ising3dDeltaSigma Δ 0) :
    0 ≤ ∑ j : Fin 10, stbAlpha j * B.crossingVec j := by
  have hΔh : 1 / 2 < Δ := by
    rcases B.hunit with ⟨_, h⟩ | ⟨h, _, _⟩
    · exact h
    · omega
  set s : ℝ := Δ - 1 / 2 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = 1 / 2 + s := by linarith
  have hC2 : casimir3d Δ 0 = Δ * (Δ - 3) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_triple_and_tail stbAlpha
  · have key : hbQ Δ *
        ((∑ j : Fin 10, stbAlpha j *
            radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) Δ j) +
          casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, stbAlpha j *
              radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 2) j) +
          casimir3d_b4 Δ 0 * rhoCoord (1 / 2) ^ 4 *
            (∑ j : Fin 10, stbAlpha j *
              radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 0) (Δ + 4) j)) =
        stbScTripleVal s := by
      rw [show ∀ X Y Z : ℝ, hbQ Δ * (X + casimir3d_b2 Δ 0 * rhoCoord (1 / 2) ^ 2 * Y +
          casimir3d_b4 Δ 0 * rhoCoord (1 / 2) ^ 4 * Z) =
          hbQ Δ * X + (casimir3d_b2 Δ 0 * hbQ Δ) * rhoCoord (1 / 2) ^ 2 * Y +
          (casimir3d_b4 Δ 0 * hbQ Δ) * rhoCoord (1 / 2) ^ 4 * Z from fun X Y Z => by ring]
      rw [casimir3d_b2_mul_hbQ hΔh, casimir3d_b4_mul_hbQ hΔh, stbRadialBasisVec3D7_triple_eq,
        hC2]
      unfold stbScTripleVal
      rw [hDs]
    have hval := stbScTriple_nonneg hs
    rw [← key] at hval
    exact nonneg_of_mul_nonneg_right hval (hbQ_pos hΔh)
  · intro t ht
    rw [stbRadialBasisVec3D7_tail_eq]
    set q : ℝ := s + t with hq_def
    have hq : 0 ≤ q := by linarith
    have hp : Δ + 6 + t = (13 : ℝ) / 2 + q := by linarith
    have hC2_lo : (-9 : ℝ) / 4 ≤ casimir3d Δ 0 := by
      rw [hC2]; nlinarith [sq_nonneg (Δ - 3 / 2)]
    have hC2_hi : casimir3d Δ 0 ≤ (-5 : ℝ) / 4 + q ^ 2 := by
      rw [hC2, hDs]
      have hsq : s ≤ q := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (by linarith : (0 : ℝ) ≤ q + s)]
    rw [hp]
    refine cubic_bernstein_nonneg (L := (-9 : ℝ) / 4) (U := (-5 : ℝ) / 4 + q ^ 2)
      hC2_lo hC2_hi ?_ ?_ ?_ ?_
    · exact stbScTail0_nonneg hq
    · exact stbScTail1_nonneg hq
    · exact stbScTail2_nonneg hq
    · exact stbScTail3_nonneg hq

/-- Spin `2`, every tail term from `Δ + 6` is nonnegative (`Δ ≥ 3`). -/
theorem stb_spin2_tail {Δ t : ℝ} (hΔ : (3 : ℝ) ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, stbAlpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) (Δ + 6 + t) j := by
  have hC2 : casimir3d Δ 2 = Δ * (Δ - 3) + (6 : ℝ) := by unfold casimir3d; norm_num
  rw [stbRadialBasisVec3D7_tail_eq]
  set q : ℝ := Δ - 3 + t with hq_def
  have hq : 0 ≤ q := by linarith
  have hp : Δ + 6 + t = (9 : ℝ) + q := by linarith
  have hC2_lo : (6 : ℝ) ≤ casimir3d Δ 2 := by
    rw [hC2]; nlinarith
  have hC2_hi : casimir3d Δ 2 ≤ ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ) := by
    rw [hC2]
    have hle : Δ ≤ 3 + q := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 3 + q + Δ - 3)]
  rw [hp]
  refine cubic_bernstein_nonneg (L := (6 : ℝ))
    (U := ((3 : ℝ) + q) * ((3 : ℝ) + q - 3) + (6 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
  · exact stbSp2Tail0_nonneg hq
  · exact stbSp2Tail1_nonneg hq
  · exact stbSp2Tail2_nonneg hq
  · exact stbSp2Tail3_nonneg hq

/-- Spin `4`, every tail term from `Δ + 6` is nonnegative (`Δ ≥ 5`). -/
theorem stb_spin4_tail {Δ t : ℝ} (hΔ : (5 : ℝ) ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 10, stbAlpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) (Δ + 6 + t) j := by
  have hC2 : casimir3d Δ 4 = Δ * (Δ - 3) + (20 : ℝ) := by unfold casimir3d; norm_num
  rw [stbRadialBasisVec3D7_tail_eq]
  set q : ℝ := Δ - 5 + t with hq_def
  have hq : 0 ≤ q := by linarith
  have hp : Δ + 6 + t = (11 : ℝ) + q := by linarith
  have hC2_lo : (30 : ℝ) ≤ casimir3d Δ 4 := by
    rw [hC2]; nlinarith
  have hC2_hi : casimir3d Δ 4 ≤ ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ) := by
    rw [hC2]
    have hle : Δ ≤ 5 + q := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ 5 + q + Δ - 3)]
  rw [hp]
  refine cubic_bernstein_nonneg (L := (30 : ℝ))
    (U := ((5 : ℝ) + q) * ((5 : ℝ) + q - 3) + (20 : ℝ)) hC2_lo hC2_hi ?_ ?_ ?_ ?_
  · exact stbSp4Tail0_nonneg hq
  · exact stbSp4Tail1_nonneg hq
  · exact stbSp4Tail2_nonneg hq
  · exact stbSp4Tail3_nonneg hq

/-- Cleared form of the spinning triple: with `Q = stbQsp D ℓ`,
`Q · (X + b_2 ρ² Y + b_4 ρ⁴ Z) = Q X + (Q b_2) ρ² Y + (Q b_4) ρ⁴ Z`. -/
theorem stb_spin_triple_cleared {Δ : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (X Y Z : ℝ) :
    stbQsp Δ ℓ * (X + casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 * Y +
        casimir3d_b4 Δ ℓ * rhoCoord (1 / 2) ^ 4 * Z) =
      stbQsp Δ ℓ * X + stbQspB2 Δ ℓ * rhoCoord (1 / 2) ^ 2 * Y +
        stbQspB4 Δ ℓ * rhoCoord (1 / 2) ^ 4 * Z := by
  rw [← casimir3d_b2_mul_stbQsp hℓ hΔ, ← casimir3d_b4_mul_stbQsp hℓ hΔ]
  ring

/-- Spin `2` (`Δ ≥ 3`): exact triple with `b_2(Δ, 2)`, `b_4(Δ, 2)`, tail from `Δ + 6`. -/
theorem stbAlpha_spin2_nonneg {Δ : ℝ} (hΔ : (3 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData7B4 ising3dDeltaSigma Δ 2) :
    0 ≤ ∑ j : Fin 10, stbAlpha j * B.crossingVec j := by
  set s : ℝ := Δ - 3 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (3 : ℝ) + s := by linarith
  have hΔ' : ((2 : ℕ) : ℝ) + 1 ≤ Δ := by norm_num; linarith
  have hC2 : casimir3d Δ 2 = Δ * (Δ - 3) + (6 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_triple_and_tail stbAlpha
  · have key := stb_spin_triple_cleared (by norm_num) hΔ'
      (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) Δ j)
      (∑ j : Fin 10, stbAlpha j *
        radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) (Δ + 2) j)
      (∑ j : Fin 10, stbAlpha j *
        radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 2) (Δ + 4) j)
    rw [stbRadialBasisVec3D7_triple_eq, hC2] at key
    have hval := stbSp2Triple_nonneg hs
    have hrw : stbSp2TripleVal s = stbTriple_c0 Δ (stbQsp Δ ((2 : ℕ) : ℝ))
        (stbQspB2 Δ ((2 : ℕ) : ℝ)) (stbQspB4 Δ ((2 : ℕ) : ℝ)) +
      stbTriple_c1 Δ (stbQsp Δ ((2 : ℕ) : ℝ)) (stbQspB2 Δ ((2 : ℕ) : ℝ))
        (stbQspB4 Δ ((2 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 6) +
      stbTriple_c2 Δ (stbQsp Δ ((2 : ℕ) : ℝ)) (stbQspB2 Δ ((2 : ℕ) : ℝ))
        (stbQspB4 Δ ((2 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 6) ^ 2 +
      stbTriple_c3 Δ (stbQsp Δ ((2 : ℕ) : ℝ)) (stbQspB2 Δ ((2 : ℕ) : ℝ))
        (stbQspB4 Δ ((2 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 6) ^ 3 := by
      unfold stbSp2TripleVal
      rw [hDs]
      norm_num
    rw [hrw, ← key] at hval
    rw [hC2]
    exact nonneg_of_mul_nonneg_right hval (stbQsp_pos (by norm_num) hΔ')
  · intro t ht
    exact stb_spin2_tail hΔ ht

/-- Spin `4` (`Δ ≥ 5`): exact triple with `b_2(Δ, 4)`, `b_4(Δ, 4)`, tail from `Δ + 6`. -/
theorem stbAlpha_spin4_nonneg {Δ : ℝ} (hΔ : (5 : ℝ) ≤ Δ)
    (B : Unitary3DBlockData7B4 ising3dDeltaSigma Δ 4) :
    0 ≤ ∑ j : Fin 10, stbAlpha j * B.crossingVec j := by
  set s : ℝ := Δ - 5 with hs_def
  have hs : 0 ≤ s := by linarith
  have hDs : Δ = (5 : ℝ) + s := by linarith
  have hΔ' : ((4 : ℕ) : ℝ) + 1 ≤ Δ := by norm_num; linarith
  have hC2 : casimir3d Δ 4 = Δ * (Δ - 3) + (20 : ℝ) := by unfold casimir3d; norm_num
  apply B.functional_nonneg_of_triple_and_tail stbAlpha
  · have key := stb_spin_triple_cleared (by norm_num) hΔ'
      (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) Δ j)
      (∑ j : Fin 10, stbAlpha j *
        radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) (Δ + 2) j)
      (∑ j : Fin 10, stbAlpha j *
        radialBasisVec3D7 ising3dDeltaSigma (casimir3d Δ 4) (Δ + 4) j)
    rw [stbRadialBasisVec3D7_triple_eq, hC2] at key
    have hval := stbSp4Triple_nonneg hs
    have hrw : stbSp4TripleVal s = stbTriple_c0 Δ (stbQsp Δ ((4 : ℕ) : ℝ))
        (stbQspB2 Δ ((4 : ℕ) : ℝ)) (stbQspB4 Δ ((4 : ℕ) : ℝ)) +
      stbTriple_c1 Δ (stbQsp Δ ((4 : ℕ) : ℝ)) (stbQspB2 Δ ((4 : ℕ) : ℝ))
        (stbQspB4 Δ ((4 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 20) +
      stbTriple_c2 Δ (stbQsp Δ ((4 : ℕ) : ℝ)) (stbQspB2 Δ ((4 : ℕ) : ℝ))
        (stbQspB4 Δ ((4 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 20) ^ 2 +
      stbTriple_c3 Δ (stbQsp Δ ((4 : ℕ) : ℝ)) (stbQspB2 Δ ((4 : ℕ) : ℝ))
        (stbQspB4 Δ ((4 : ℕ) : ℝ)) * (Δ * (Δ - 3) + 20) ^ 3 := by
      unfold stbSp4TripleVal
      rw [hDs]
      norm_num
    rw [hrw, ← key] at hval
    rw [hC2]
    exact nonneg_of_mul_nonneg_right hval (stbQsp_pos (by norm_num) hΔ')
  · intro t ht
    exact stb_spin4_tail hΔ ht

/-- Spins `ℓ ≥ 6` (`Δ ≥ ℓ + 1`): Casimir bracketed in `x = Δ - 7`, paired term with `b_2 ≥ 1`. -/
theorem stbAlpha_spin_ge6_nonneg {Δ : ℝ} {ℓ : ℕ} (hℓ : 6 ≤ ℓ)
    (hΔ : (ℓ : ℝ) + 1 ≤ Δ) (B : Unitary3DBlockData7 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, stbAlpha j * B.crossingVec j := by
  have hℓr : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  apply B.functional_nonneg_of_pair_and_tail stbAlpha (b2_lo := 1)
  · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  · rw [stbRadialBasisVec3D7_pair_eq]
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
    · exact stbSpRPair0_nonneg hx
    · exact stbSpRPair1_nonneg hx
    · exact stbSpRPair2_nonneg hx
    · exact stbSpRPair3_nonneg hx
  · intro t ht
    rw [stbRadialBasisVec3D7_tail_eq]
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
    · exact stbSpRTail0_nonneg hq
    · exact stbSpRTail1_nonneg hq
    · exact stbSpRTail2_nonneg hq
    · exact stbSpRTail3_nonneg hq

/-- `stbAlpha` is nonnegative on every unitary `Λ = 7` block carrying `b_4` (no gap). -/
theorem stbAlpha_block_nonneg {Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7B4 ising3dDeltaSigma Δ ℓ) :
    0 ≤ ∑ j : Fin 10, stbAlpha j * B.crossingVec j := by
  rcases B.hunit with ⟨rfl, _⟩ | ⟨hl2, hev, hΔ⟩
  · exact stbAlpha_scalar_nonneg B
  · obtain ⟨k, hk⟩ := hev
    rcases (by omega : ℓ = 2 ∨ ℓ = 4 ∨ 6 ≤ ℓ) with h2 | h4 | h6
    · subst h2
      exact stbAlpha_spin2_nonneg (by norm_num at hΔ; linarith) B
    · subst h4
      exact stbAlpha_spin4_nonneg (by norm_num at hΔ; linarith) B
    · exact stbAlpha_spin_ge6_nonneg h6 hΔ B.toUnitary3DBlockData7

end StbPositivity

/-! ## F. The stress-tensor bound -/

section StbStressTensor

/-- **Quantitative triple-and-tail bound:** under the hypotheses of
`functional_nonneg_of_triple_and_tail` without the sign condition on the triple, `α · V` is at
least `c_0 · ρ(1/2)^Δ` times the `(k = 0, 1, 2)` combination. -/
theorem Unitary3DBlockData7B4.functional_ge_of_triple_and_tail {a Δ : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData7B4 a Δ ℓ) (α : Fin 10 → ℝ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 6 + t) j) :
    B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) Δ j) +
          casimir3d_b2 Δ ℓ * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 2) j) +
          casimir3d_b4 Δ ℓ * rhoCoord (1 / 2) ^ 4 *
            (∑ j : Fin 10, α j * radialBasisVec3D7 a (casimir3d Δ ℓ) (Δ + 4) j)) ≤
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
  have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    have h1 := hsumm_f.sum_add_tsum_nat_add 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    linarith
  rw [hsplit]
  have hrho_pos : 0 < rhoCoord (1 / 2) := rhoCoord_pos (by norm_num)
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

/-- `ρ(1/2)³ = 99 - 70 √2 ≥ 50506334 / 10¹⁰`, as the radial factor `radialPow 3 0`. -/
theorem stb_radialPow_three_zero_ge : (50506334 : ℝ) / 10000000000 ≤ radialPow 3 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : radialPow 3 0 = (3 - 2 * Real.sqrt 2) ^ 3 := by
    unfold radialPow
    rw [add_zero, rhoCoord_half_eq]
    exact_mod_cast Real.rpow_natCast (3 - 2 * Real.sqrt 2) 3
  have h99 : (3 - 2 * Real.sqrt 2) ^ 3 = 99 - 70 * Real.sqrt 2 := by
    linear_combination (36 - 8 * Real.sqrt 2) * hs2
  rw [h, h99]
  linarith [hb_sqrt_two_lt]

/-- `(k = 0, 1, 2)` triple of the stress-tensor block (`ℓ = 2`, `Δ = 3`, `b_2 = b_4 = 1`) is at
least `292559 / 10000`. -/
theorem stbAlpha_T_triple_ge :
    ((292559 : ℝ) / 10000) ≤ (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma
        (casimir3d 3 2) 3 j) +
      1 * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 2)
            j) +
      1 * rhoCoord (1 / 2) ^ 4 *
        (∑ j : Fin 10, stbAlpha j * radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 4)
            j) := by
  have e := stbRadialBasisVec3D7_triple_eq (casimir3d 3 2) 3 1 1 1
  simp only [one_mul] at e ⊢
  rw [e]
  have hC : casimir3d 3 2 = 6 := by unfold casimir3d; norm_num
  rw [hC]
  unfold stbTriple_c0 stbTriple_c1 stbTriple_c2 stbTriple_c3 stbPhiA_c0 stbPhiA_c1 stbPhiA_c2
    stbPhiA_c3 stbPhiB_c0 stbPhiB_c1 stbPhiB_c2 stbPhiB_c3
  norm_num
  linarith [hb_sqrt_two_lt, hb_sqrt_two_gt]

/-- **Upper bound on the stress-tensor OPE coefficient at `Λ = 7` with exact `b_4`**,
`Δ_σ = 51815 / 100000`: in every `Unitary3DCrossingSolution7B4`, an operator of spin `2` and
dimension `3` has `p_T · c_0(T) ≤ 188 / 10`, with no assumption on the rest of the spectrum. -/
theorem bootstrap3d_lambda7_b4_stress_tensor_ope_bound
    (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma)
    (iT : S.ι) (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) :
    S.weight iT * (S.block iT).c 0 ≤ 188 / 10 := by
  set V : S.ι → ℝ := fun i => ∑ j : Fin 10, stbAlpha j * (S.block i).crossingVec j with hV
  have hpos : ∀ i, 0 ≤ V i := fun i => stbAlpha_block_nonneg (S.blockB4 i)
  have hsumm_term : ∀ k : Fin 10,
      Summable (fun i => stbAlpha k * (S.weight i * (S.block i).crossingVec k)) :=
    fun k => (S.hsumm k).mul_left (stbAlpha k)
  have hsummV : Summable (fun i => S.weight i * V i) := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 10))) fun k _ => hsumm_term k
    refine hsum.congr fun i => ?_
    simp only [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hzero : (∑ k : Fin 10, stbAlpha k * identity3dCrossingVec7 ising3dDeltaSigma k) +
      ∑' i, S.weight i * V i = 0 := by
    have h1 : ∑ k : Fin 10, stbAlpha k *
        (identity3dCrossingVec7 ising3dDeltaSigma k +
          ∑' i, S.weight i * (S.block i).crossingVec k) = 0 := by
      simp [S.hcrossing]
    have h2 : ∑ k : Fin 10, stbAlpha k *
        (identity3dCrossingVec7 ising3dDeltaSigma k +
          ∑' i, S.weight i * (S.block i).crossingVec k) =
        (∑ k : Fin 10, stbAlpha k * identity3dCrossingVec7 ising3dDeltaSigma k) +
          ∑ k : Fin 10, ∑' i, stbAlpha k * (S.weight i * (S.block i).crossingVec k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, tsum_mul_left]
    have h3 : (∑ k : Fin 10, ∑' i, stbAlpha k * (S.weight i * (S.block i).crossingVec k)) =
        ∑' i, S.weight i * V i := by
      rw [← Summable.tsum_finsetSum fun k _ => hsumm_term k]
      congr 1; ext i
      simp only [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    linarith
  have hid := stbAlpha_identity_eq
  have hsingle : S.weight iT * V iT ≤ ∑' i, S.weight i * V i :=
    hsummV.le_tsum iT fun i _ => mul_nonneg (S.hweight_nonneg i) (hpos i)
  have hρ := stb_radialPow_three_zero_ge
  have hT : (S.block iT).c 0 * radialPow 3 0 * ((292559 : ℝ) / 10000) ≤ V iT := by
    have key : ∀ (Δ : ℝ) (ℓ : ℕ) (Bk : Unitary3DBlockData7B4 ising3dDeltaSigma Δ ℓ),
        Δ = 3 → ℓ = 2 →
        Bk.c 0 * radialPow 3 0 * ((292559 : ℝ) / 10000) ≤
          ∑ j : Fin 10, stbAlpha j * Bk.crossingVec j := by
      intro Δ ℓ Bk hΔ' hℓ'
      subst hΔ' hℓ'
      have hge := Bk.functional_ge_of_triple_and_tail stbAlpha
        (fun t ht => stb_spin2_tail (Δ := 3) le_rfl ht)
      have hb4 : casimir3d_b4 3 2 = 1 := by
        have h := casimir3d_b4_unitarity_eq_one 2
        norm_num at h
        exact h
      rw [casimir3d_b2_three_two, hb4] at hge
      have hc0 : 0 ≤ Bk.c 0 * radialPow 3 0 :=
        mul_nonneg Bk.hc0_pos.le (by linarith)
      have hp := stbAlpha_T_triple_ge
      have := mul_le_mul_of_nonneg_left hp hc0
      linarith
    exact key (S.dim iT) (S.spin iT) (S.blockB4 iT) hΔ hℓ
  have hc0 : 0 < (S.block iT).c 0 := (S.block iT).hc0_pos
  have hp := S.hweight_nonneg iT
  have hchain : S.weight iT * ((S.block iT).c 0 * radialPow 3 0 * ((292559 : ℝ) / 10000)) ≤
      (8680662928141613475241639902358761 : ℝ) / 3125000000000000000000000000000000 := by
    have := mul_le_mul_of_nonneg_left hT hp
    linarith
  have hpc : 0 ≤ S.weight iT * (S.block iT).c 0 := mul_nonneg hp hc0.le
  have hlow :
      S.weight iT * (S.block iT).c 0 * ((50506334 : ℝ) / 10000000000 * ((292559 : ℝ) / 10000)) ≤
      S.weight iT * ((S.block iT).c 0 * radialPow 3 0 * ((292559 : ℝ) / 10000)) := by
    have := mul_le_mul_of_nonneg_left hρ hpc
    nlinarith
  nlinarith

/-- **`Λ = 7` lower bound on `c_T` with exact `b_4`** at `Δ_σ = 51815 / 100000`: if a
`Unitary3DCrossingSolution7B4` contains a spin-2, dimension-3 operator with `p_T > 0`, then
`c_T / c_T^{free} ≥ 913 / 1000`. -/
theorem bootstrap3d_lambda7_b4_stress_tensor_cT_ratio_bound
    (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma)
    (iT : S.ι) (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hpT : 0 < S.weight iT) :
    (913 : ℝ) / 1000 ≤
      cTRatioOverFree (51815 / 100000) (S.weight iT * (S.block iT).c 0) := by
  have hb := bootstrap3d_lambda7_b4_stress_tensor_ope_bound S iT hℓ hΔ
  have hpos : 0 < S.weight iT * (S.block iT).c 0 := mul_pos hpT (S.block iT).hc0_pos
  unfold cTRatioOverFree
  rw [le_div_iff₀ hpos]
  nlinarith

/-- The new bound is strictly above the `b_2`-only `Λ = 7` bound `9/10`. -/
theorem lambda7_b4_cT_gt_base : (9 : ℝ) / 10 < 913 / 1000 := by norm_num

end StbStressTensor

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
