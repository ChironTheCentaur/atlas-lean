/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCertificate

/-!
# 3D bootstrap: an upper bound on `λ²_{σσT}` (lower bound on `c_T`) at `Δ_σ = 0.51815`

This module uses the three-component `SO(4, 1)` crossing framework of `Bootstrap3DCertificate`
(`Unitary3DBlockData`, `Unitary3DCrossingSolution`, `radialBasisVec3D`) to bound the squared OPE
coefficient of a spin-2, dimension-3 operator (the stress tensor `T`) from above.

## i. Overview

A unitary crossing solution at `Δ_σ = a` satisfies `V_id + ∑' i, p_i V_i = 0` with `p_i ≥ 0`.
For the rational functional `α = (1133/100, 1, -101/100)` we prove `α · V_i ≥ 0` for **every**
unitary block: all scalars `Δ > 1/2` (no gap assumption) and all even spins `ℓ ≥ 2` with
`Δ ≥ ℓ + 1`. Positivity is checked as polynomial identities with nonnegative coefficients: in
Bernstein form on the scalar windows `[1/2, 1]` and `[1, 2]`, and in monomial form on `Δ ≥ 2`,
on spin `2` and on spins `ℓ ≥ 4`.

For the stress tensor itself (`ℓ = 2`, `Δ = 3`, so `b_2(3, 2) = 1` exactly) the same radial
argument gives the quantitative lower bound
`α · V_T ≥ c_0 · ρ(1/2)³ · (Φ(3) + ρ(1/2)² Φ(5)) ≥ c_0 · (631/125000) · 91`, where `c_0` is the
leading radial coefficient of the block. Applying `α` to the crossing equation gives
`p_T · c_0 · ρ³ · 91 ≤ -α · V_id`, hence `p_T · c_0 ≤ 33`.

## ii. Key results

- `Unitary3DBlockData.functional_ge_of_pair_and_tail` : quantitative version of
  `functional_nonneg_of_pair_and_tail`
- `stressAlpha_block_nonneg` : `α · V ≥ 0` on every unitary 3D block at `Δ_σ = 0.51815`
- `bootstrap3d_stress_tensor_ope_bound` : `p_T · c_0(T) ≤ 33`
- `bootstrap3d_stress_tensor_cT_ratio_bound` : `c_T / c_T^{free} ≥ 13/25`, with `c_T/c_T^{free}`
  defined through the Ward identity in the normalization of this framework

## iii. Normalization of `c_T`

The block normalization is the leading radial coefficient `c_0` in
`g(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + 2k}`, so the invariant quantity is `p_T · c_0`. The Ward identity
gives `p_T c_0 = K Δ_σ² / c_T` with `K` independent of `Δ_σ`. For the free scalar (`Δ_σ = 1/2`),
`G(z) - 1 = z + z/(1 - z) = 8ρ(1 + ρ²)/(1 - ρ²)² = 8ρ + 24ρ³ + O(ρ⁵)` on the diagonal, whose
operators are `φ²` (`Δ = 1`, `b_2(1, 0) = 1`) and `T` at order `ρ³`; hence
`(p_T c_0)_{free} = 24 - 8 = 16` (`freeScalar_diag_rho_identity`, `casimir3d_b2_one_zero`). So
`c_T / c_T^{free} = (2 Δ_σ)² · 16 / (p_T c_0)`, which is how `cTRatioOverFree` is defined.

## iv. Scope

As in `Bootstrap3DCertificate`, every theorem is conditional on the crossing-solution hypotheses
in its signature. The bound `13/25` is far from the numerical bootstrap value (about `0.9466`);
it is what a three-component functional with no gap assumption can certify. A certified upper
bound on the leading spin-2 gap is **not** in this module: with three components no functional
excludes a spin-2 gap unless the scalar gap is already close to `42/25`, where
`bootstrap3d_ising_all_spins_gap_and_nu_bound` excludes the spectrum outright.

## v. References

- D. Poland, S. Rychkov, A. Vichi, "The conformal bootstrap: theory, numerical techniques, and
  applications", Rev. Mod. Phys. 91 (2019) 015002
- M. Hogervorst, S. Rychkov, "Radial coordinates for conformal blocks", Phys. Rev. D 87 (2013)
  106004
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. The functional and elementary bounds -/

section Functional

/-- Rational dual functional `α = (1133/100, 1, -101/100)` for the `λ²_{σσT}` upper bound. -/
noncomputable def stressAlpha : Fin 3 → ℝ
  | ⟨0, _⟩ => 1133 / 100
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -(101 / 100)

/-- Certified rational upper bound `√2 < 14142136 / 10000000`. -/
theorem sqrt_two_lt_14142136' : Real.sqrt 2 < (14142136 : ℝ) / 10000000 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- `A + B √2 ≥ 0` from `B ≥ 0` and `A + (14142135/10000000) B ≥ 0`. -/
theorem phi_nonneg_of {A B : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ A + (14142135 : ℝ) / 10000000 * B) :
    0 ≤ A + B * Real.sqrt 2 := by
  nlinarith [sqrt_two_gt_14142135]

end Functional

/-! ## B. Positivity on every unitary block -/

section Positivity

/-- Pair positivity of `stressAlpha` on scalars `1 / 2 ≤ Δ ≤ 1` . -/
theorem stressAlpha_scalar_pair_I1 {Δ : ℝ} (h0 : (1 / 2 : ℝ) ≤ Δ) (h1 : Δ ≤ 1) :
    0 ≤ (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 1 / 2 + s :=
    ⟨Δ - 1 / 2, by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = 1 / 2 - u :=
    ⟨1 / 2 - s, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (604094408287141 : ℝ) / 3906250000 * u ^ 3 +
        (2084256533081423 : ℝ) / 3906250000 * s * u ^ 2 +
        (2389620691301423 : ℝ) / 3906250000 * s ^ 2 * u +
        (910583566507141 : ℝ) / 3906250000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (695806950357207 : ℝ) / 7812500000000000 * u ^ 3 +
        (319056249621011621 : ℝ) / 7812500000000000 * s * u ^ 2 +
        (175806771340951621 : ℝ) / 7812500000000000 * s ^ 2 * u +
        (39426703670297207 : ℝ) / 7812500000000000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Tail positivity of `stressAlpha` on scalars `1 / 2 ≤ Δ ≤ 1`, all `t ≥ 0`. -/
theorem stressAlpha_scalar_tail_I1 {Δ t : ℝ} (h0 : (1 / 2 : ℝ) ≤ Δ) (h1 : Δ ≤ 1)
    (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 1 / 2 + s :=
    ⟨Δ - 1 / 2, by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = 1 / 2 - u :=
    ⟨1 / 2 - s, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (602 : ℝ) / 25 * t ^ 3 + (1806 : ℝ) / 5 * u * t ^ 2 + (836929704 : ℝ) / 390625 * u ^ 2 * t +
        (366617204 : ℝ) / 78125 * u ^ 3 + (10836 : ℝ) / 25 * s * t ^ 2 +
        (1968671908 : ℝ) / 390625 * s * u * t + (6399312764 : ℝ) / 390625 * s * u ^ 2 +
        (1156804704 : ℝ) / 390625 * s ^ 2 * t + (7437304968 : ℝ) / 390625 * s ^ 2 * u +
        (2877328224 : ℝ) / 390625 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (851356527 : ℝ) / 25000000 * t ^ 3 + (1369312541 : ℝ) / 5000000 * u * t ^ 2 +
        (64501462111951 : ℝ) / 97656250000 * u ^ 2 * t +
        (33373144483819 : ℝ) / 78125000000 * u ^ 3 + (4700316143 : ℝ) / 12500000 * s * t ^ 2 +
        (373910613432179 : ℝ) / 195312500000 * s * u * t +
        (796458667892589 : ℝ) / 390625000000 * s * u ^ 2 +
        (32828694016269 : ℝ) / 24414062500 * s ^ 2 * t +
        (1207688243184143 : ℝ) / 390625000000 * s ^ 2 * u +
        (586934132085649 : ℝ) / 390625000000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Pair positivity of `stressAlpha` on scalars `1 ≤ Δ ≤ 2` . -/
theorem stressAlpha_scalar_pair_I2 {Δ : ℝ} (h0 : (1 : ℝ) ≤ Δ) (h1 : Δ ≤ 2) :
    0 ≤ (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 1 + s :=
    ⟨Δ - 1, by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = 1 - u :=
    ⟨1 - s, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (910583566507141 : ℝ) / 31250000000 * u ^ 3 +
        (3416010715961423 : ℝ) / 31250000000 * s * u ^ 2 +
        (4247334132401423 : ℝ) / 31250000000 * s ^ 2 * u +
        (1750906982947141 : ℝ) / 31250000000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (39426703670297207 : ℝ) / 62500000000000000 * u ^ 3 +
        (3226790350771621 : ℝ) / 62500000000000000 * s * u ^ 2 +
        (231064741490651621 : ℝ) / 62500000000000000 * s ^ 2 * u +
        (1723107654810177207 : ℝ) / 62500000000000000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Tail positivity of `stressAlpha` on scalars `1 ≤ Δ ≤ 2`, all `t ≥ 0`. -/
theorem stressAlpha_scalar_tail_I2 {Δ t : ℝ} (h0 : (1 : ℝ) ≤ Δ) (h1 : Δ ≤ 2)
    (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 1 + s :=
    ⟨Δ - 1, by linarith, by ring⟩
  obtain ⟨u, hu, hsu⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = 1 - u :=
    ⟨1 - s, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (602 : ℝ) / 25 * t ^ 3 + (5418 : ℝ) / 25 * u * t ^ 2 +
        (289201176 : ℝ) / 390625 * u ^ 2 * t + (359666028 : ℝ) / 390625 * u ^ 3 +
        (7224 : ℝ) / 25 * s * t ^ 2 + (750871102 : ℝ) / 390625 * s * u * t +
        (275533602 : ℝ) / 78125 * s * u ^ 2 + (486732426 : ℝ) / 390625 * s ^ 2 * t +
        (1754681686 : ℝ) / 390625 * s ^ 2 * u + (742929704 : ℝ) / 390625 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (851356527 : ℝ) / 25000000 * t ^ 3 + (4700316143 : ℝ) / 25000000 * u * t ^ 2 +
        (32828694016269 : ℝ) / 97656250000 * u ^ 2 * t +
        (586934132085649 : ℝ) / 3125000000000 * u ^ 3 + (1813596431 : ℝ) / 6250000 * s * t ^ 2 +
        (413978042958277 : ℝ) / 390625000000 * s * u * t +
        (573406140480511 : ℝ) / 625000000000 * s * u ^ 2 +
        (318106992736951 : ℝ) / 390625000000 * s ^ 2 * t +
        (4540797319673163 : ℝ) / 3125000000000 * s ^ 2 * u +
        (2331411424356257 : ℝ) / 3125000000000 * s ^ 3) ?_
    · positivity
    · subst hsu; simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Pair positivity of `stressAlpha` on scalars `Δ ≥ 2` . -/
theorem stressAlpha_scalar_pair_I3 {Δ : ℝ} (h0 : (2 : ℝ) ≤ Δ) :
    0 ≤ (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 2 + s :=
    ⟨Δ - 2, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (1750906982947141 : ℝ) / 31250000000 + (25134670411 : ℝ) / 781250 * s +
        (3481268 : ℝ) / 625 * s ^ 2 + (288 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (1723107654810177207 : ℝ) / 62500000000000000 + (123456455573497 : ℝ) / 1562500000000 * s +
        (23552101359 : ℝ) / 312500000 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Tail positivity of `stressAlpha` on scalars `Δ ≥ 2`, all `t ≥ 0`. -/
theorem stressAlpha_scalar_tail_I3 {Δ t : ℝ} (h0 : (2 : ℝ) ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ 0) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 2 + s :=
    ⟨Δ - 2, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (742929704 : ℝ) / 390625 + (486732426 : ℝ) / 390625 * t + (474107426 : ℝ) / 390625 * s +
        (7224 : ℝ) / 25 * t ^ 2 + (14246 : ℝ) / 25 * s * t + (6214 : ℝ) / 25 * s ^ 2 +
        (602 : ℝ) / 25 * t ^ 3 + (1806 : ℝ) / 25 * s * t ^ 2 + (1604 : ℝ) / 25 * s ^ 2 * t +
        (16 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (2331411424356257 : ℝ) / 3125000000000 + (318106992736951 : ℝ) / 390625000000 * t +
        (306679619174451 : ℝ) / 390625000000 * s + (1813596431 : ℝ) / 6250000 * t ^ 2 +
        (14223100321 : ℝ) / 25000000 * s * t + (6237362689 : ℝ) / 25000000 * s ^ 2 +
        (851356527 : ℝ) / 25000000 * t ^ 3 + (2554069581 : ℝ) / 25000000 * s * t ^ 2 +
        (1134199227 : ℝ) / 12500000 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Pair positivity of `stressAlpha` on spin `2`, every `Δ ≥ 3` . -/
theorem stressAlpha_spin2_pair {Δ : ℝ} (h0 : (3 : ℝ) ≤ Δ) :
    0 ≤ (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 2) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ 2) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 3 + s := ⟨Δ - 3, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (2769017265387141 : ℝ) / 31250000000 + (33831090411 : ℝ) / 781250 * s +
        (4021268 : ℝ) / 625 * s ^ 2 + (288 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (5693362645732057207 : ℝ) / 62500000000000000 + (357885586913497 : ℝ) / 1562500000000 * s +
        (45389746359 : ℝ) / 312500000 * s ^ 2 + (1455843 : ℝ) / 62500 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Tail positivity of `stressAlpha` on spin `2`, every `Δ ≥ 3`, all `t ≥ 0`. -/
theorem stressAlpha_spin2_tail {Δ t : ℝ} (h0 : (3 : ℝ) ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ 2) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 3 + s := ⟨Δ - 3, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (245138676 : ℝ) / 78125 + (715451176 : ℝ) / 390625 * t + (668107426 : ℝ) / 390625 * s +
        (1806 : ℝ) / 5 * t ^ 2 + (17454 : ℝ) / 25 * s * t + (7414 : ℝ) / 25 * s ^ 2 +
        (602 : ℝ) / 25 * t ^ 3 + (1806 : ℝ) / 25 * s * t ^ 2 + (1604 : ℝ) / 25 * s ^ 2 * t +
        (16 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiB, stressAlpha, casimir3d]; push_cast; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (974492422525373 : ℝ) / 625000000000 + (137251248235019 : ℝ) / 97656250000 * t +
        (501332038174451 : ℝ) / 390625000000 * s + (1961691061 : ℝ) / 5000000 * t ^ 2 +
        (18759897229 : ℝ) / 25000000 * s * t + (7934418889 : ℝ) / 25000000 * s ^ 2 +
        (851356527 : ℝ) / 25000000 * t ^ 3 + (2554069581 : ℝ) / 25000000 * s * t ^ 2 +
        (1134199227 : ℝ) / 12500000 * s ^ 2 * t + (2828427 : ℝ) / 125000 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; push_cast; ring

/-- Pair positivity of `stressAlpha` on spins `ℓ ≥ 4`, `Δ ≥ ℓ + 1` . -/
theorem stressAlpha_spin4_pair {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ) :
    0 ≤ (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) Δ j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨m, hm, hℓm⟩ : ∃ m : ℝ, 0 ≤ m ∧ (ℓ : ℝ) = 4 + m :=
    ⟨(ℓ : ℝ) - 4, by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 5 + m + s := ⟨Δ - 5 - m, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (5827038252267141 : ℝ) / 31250000000 + (23306841443 : ℝ) / 390625 * m +
        (55046680411 : ℝ) / 781250 * s + (176678411 : ℝ) / 31250 * m ^ 2 +
        (9384436 : ℝ) / 625 * s * m + (5101268 : ℝ) / 625 * s ^ 2 + (3564 : ℝ) / 25 * m ^ 3 +
        (17964 : ℝ) / 25 * s * m ^ 2 + (864 : ℝ) * s ^ 2 * m + (288 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; rw [hℓm]; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (45050508823769817207 : ℝ) / 62500000000000000 + (423368924100161 : ℝ) / 781250000000 * m +
        (1445113163843497 : ℝ) / 1562500000000 * s + (8536754989497 : ℝ) / 62500000000 * m ^ 2 +
        (145046040543 : ℝ) / 312500000 * s * m + (89065036359 : ℝ) / 312500000 * s ^ 2 +
        (144128457 : ℝ) / 12500000 * m ^ 3 + (726465657 : ℝ) / 12500000 * s * m ^ 2 +
        (4367529 : ℝ) / 62500 * s ^ 2 * m + (1455843 : ℝ) / 62500 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; rw [hℓm]; ring

/-- Tail positivity of `stressAlpha` on spins `ℓ ≥ 4`, `Δ ≥ ℓ + 1`, all `t ≥ 0`. -/
theorem stressAlpha_spin4_tail {Δ t : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (ht : 0 ≤ t) :
    0 ≤ ∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d Δ ℓ) (Δ + 2 + t) j := by
  rw [radialBasis_dot_eq_A_add_B_sqrt2]
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨m, hm, hℓm⟩ : ∃ m : ℝ, 0 ≤ m ∧ (ℓ : ℝ) = 4 + m :=
    ⟨(ℓ : ℝ) - 4, by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ Δ = 5 + m + s := ⟨Δ - 5 - m, by linarith, by ring⟩
  refine phi_nonneg_of ?_ ?_
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (2765970732 : ℝ) / 390625 + (1316951176 : ℝ) / 390625 * t + (963451176 : ℝ) / 390625 * m +
        (1162294926 : ℝ) / 390625 * s + (12642 : ℝ) / 25 * t ^ 2 + (22052 : ℝ) / 25 * m * t +
        (6582 : ℝ) / 25 * m ^ 2 + (4774 : ℝ) / 5 * s * t + (3562 : ℝ) / 5 * s * m +
        (9814 : ℝ) / 25 * s ^ 2 + (602 : ℝ) / 25 * t ^ 3 + (1806 : ℝ) / 25 * m * t ^ 2 +
        (1402 : ℝ) / 25 * m ^ 2 * t + (198 : ℝ) / 25 * m ^ 3 + (1806 : ℝ) / 25 * s * t ^ 2 +
        (3208 : ℝ) / 25 * s * m * t + (998 : ℝ) / 25 * s * m ^ 2 + (1604 : ℝ) / 25 * s ^ 2 * t +
        (48 : ℝ) * s ^ 2 * m + (16 : ℝ) * s ^ 3) ?_
    · positivity
    · simp only [radialPhiB, stressAlpha, casimir3d]; rw [hℓm]; ring
  · refine le_of_le_of_eq (?_ : (0 : ℝ) ≤
        (14647030312168081 : ℝ) / 3125000000000 + (303634031422519 : ℝ) / 97656250000 * t +
        (204361200860019 : ℝ) / 97656250000 * m + (1040808672205701 : ℝ) / 390625000000 * s +
        (14916594467 : ℝ) / 25000000 * t ^ 2 + (12631225451 : ℝ) / 12500000 * m * t +
        (7169125857 : ℝ) / 25000000 * m ^ 2 + (5566698209 : ℝ) / 5000000 * s * t +
        (4017204487 : ℝ) / 5000000 * s * m + (11328531289 : ℝ) / 25000000 * s ^ 2 +
        (851356527 : ℝ) / 25000000 * t ^ 3 + (2554069581 : ℝ) / 25000000 * m * t ^ 2 +
        (1982727327 : ℝ) / 25000000 * m ^ 2 * t + (280014273 : ℝ) / 25000000 * m ^ 3 +
        (2554069581 : ℝ) / 25000000 * s * t ^ 2 + (1134199227 : ℝ) / 6250000 * s * m * t +
        (1411385073 : ℝ) / 25000000 * s * m ^ 2 + (1134199227 : ℝ) / 12500000 * s ^ 2 * t +
        (8485281 : ℝ) / 125000 * s ^ 2 * m + (2828427 : ℝ) / 125000 * s ^ 3) ?_
    · positivity
    · simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]; rw [hℓm]; ring

/-- `α · V ≥ 0` for `stressAlpha` on every unitary 3D block at `Δ_σ = 51815 / 100000`:
all scalars `Δ > 1/2` and all even spins `ℓ ≥ 2` with `Δ ≥ ℓ + 1`. -/
theorem stressAlpha_block_nonneg {Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData (51815 / 100000) Δ ℓ) :
    0 ≤ ∑ j : Fin 3, stressAlpha j * B.crossingVec j := by
  have hb2 : 1 ≤ casimir3d_b2 Δ ℓ := by
    rcases B.hunit with h | ⟨hℓ, _, hΔ⟩
    · exact casimir3d_b2_ge_one (Or.inl h)
    · exact casimir3d_b2_ge_one (Or.inr ⟨by omega, hΔ⟩)
  rcases B.hunit with ⟨rfl, hΔ⟩ | ⟨hℓ2, hev, hΔ⟩
  · rcases le_or_gt Δ 1 with h1 | h1
    · exact B.functional_nonneg_of_pair_and_tail stressAlpha hb2
        (stressAlpha_scalar_pair_I1 hΔ.le h1)
        (fun t ht => stressAlpha_scalar_tail_I1 hΔ.le h1 ht)
    rcases le_or_gt Δ 2 with h2 | h2
    · exact B.functional_nonneg_of_pair_and_tail stressAlpha hb2
        (stressAlpha_scalar_pair_I2 h1.le h2)
        (fun t ht => stressAlpha_scalar_tail_I2 h1.le h2 ht)
    · exact B.functional_nonneg_of_pair_and_tail stressAlpha hb2
        (stressAlpha_scalar_pair_I3 h2.le)
        (fun t ht => stressAlpha_scalar_tail_I3 h2.le ht)
  · rcases Nat.lt_or_ge ℓ 4 with h4 | h4
    · have hℓ : ℓ = 2 := by
        obtain ⟨k, hk⟩ := hev
        omega
      subst hℓ
      have hΔ3 : (3 : ℝ) ≤ Δ := by norm_num at hΔ; linarith
      exact B.functional_nonneg_of_pair_and_tail stressAlpha hb2
        (stressAlpha_spin2_pair hΔ3) (fun t ht => stressAlpha_spin2_tail hΔ3 ht)
    · exact B.functional_nonneg_of_pair_and_tail stressAlpha hb2
        (stressAlpha_spin4_pair h4 hΔ) (fun t ht => stressAlpha_spin4_tail h4 hΔ ht)

end Positivity

/-! ## C. Quantitative lower bound on one block -/

section Quantitative

/-- **Quantitative pair-and-tail bound:** under the hypotheses of
`functional_nonneg_of_pair_and_tail`, `α · V` is at least `c_0 · ρ(1/2)^Δ` times the paired
leading term. -/
theorem Unitary3DBlockData.functional_ge_of_pair_and_tail {a Δ b2_lo : ℝ} {ℓ : ℕ}
    (B : Unitary3DBlockData a Δ ℓ) (α : Fin 3 → ℝ)
    (hb2 : b2_lo ≤ casimir3d_b2 Δ ℓ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 + t) j) :
    B.c 0 * radialPow Δ 0 *
        ((∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j)) ≤
      ∑ j : Fin 3, α j * B.crossingVec j := by
  let f : ℕ → ℝ := fun k =>
    B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
      (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)
  have hsumm_j : ∀ j : Fin 3, Summable (fun k : ℕ =>
      α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j)) :=
    fun j => (B.crossingVec_eq_tsum j).1.mul_left (α j)
  have hdot_eq : (∑ j : Fin 3, α j * B.crossingVec j) = ∑' k : ℕ, f k := by
    calc (∑ j : Fin 3, α j * B.crossingVec j)
        = ∑ j : Fin 3, ∑' k : ℕ, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(B.crossingVec_eq_tsum j).2, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ j : Fin 3, α j * (B.c k * radialPow (Δ + 2 * (k : ℝ)) 0 *
            radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ)) j) :=
          (Summable.tsum_finsetSum fun j _ => hsumm_j j).symm
      _ = ∑' k : ℕ, f k := by
          congr 1; ext k; simp only [f, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hsumm_f : Summable f := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => hsumm_j j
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
        ((∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) Δ j) +
          b2_lo * rhoCoord (1 / 2) ^ 2 *
            (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j)) ≤
      f 0 + f 1 := by
    simp only [f, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, B.hc1_eq, hr2_eq]
    have hphi2_nn : 0 ≤ ∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j := by
      simpa using htail 0 le_rfl
    have hterm2 : 0 ≤ (casimir3d_b2 Δ ℓ - b2_lo) * B.c 0 *
        (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        (∑ j : Fin 3, α j * radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2) j) := by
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
    have hphik : 0 ≤ ∑ j : Fin 3, α j *
        radialBasisVec3D a (casimir3d Δ ℓ) (Δ + 2 * ((k + 2 : ℕ) : ℝ)) j := by
      have hrew : Δ + 2 * ((k + 2 : ℕ) : ℝ) = Δ + 2 + (2 * (k : ℝ) + 2) := by push_cast; ring
      rw [hrew]
      exact htail (2 * (k : ℝ) + 2) (by positivity)
    exact mul_nonneg (mul_nonneg hck hrk) hphik
  linarith

/-- `ρ(1/2)³ = 99 - 70 √2 ≥ 631 / 125000`, as the radial factor `radialPow 3 0`. -/
theorem radialPow_three_zero_ge : (631 : ℝ) / 125000 ≤ radialPow 3 0 := by
  have h : radialPow 3 0 = (3 - 2 * Real.sqrt 2) ^ 3 := by
    unfold radialPow
    rw [add_zero, rhoCoord_half_eq]
    exact_mod_cast Real.rpow_natCast (3 - 2 * Real.sqrt 2) 3
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h99 : (3 - 2 * Real.sqrt 2) ^ 3 = 99 - 70 * Real.sqrt 2 := by
    linear_combination (36 - 8 * Real.sqrt 2) * hs2
  rw [h, h99]
  linarith [sqrt_two_lt_14142136']

/-- Paired leading term of the stress-tensor block (`ℓ = 2`, `Δ = 3`, `b_2 = 1`) is at least
`91`. -/
theorem stressAlpha_T_pair_ge :
    (91 : ℝ) ≤ (∑ j : Fin 3, stressAlpha j *
        radialBasisVec3D (51815 / 100000) (casimir3d 3 2) 3 j) +
      (1 : ℝ) * rhoCoord (1 / 2) ^ 2 *
        (∑ j : Fin 3, stressAlpha j *
          radialBasisVec3D (51815 / 100000) (casimir3d 3 2) (3 + 2) j) := by
  rw [radialBasis_pair_eq_A01_add_B01_sqrt2]
  simp only [radialPhiA, radialPhiB, stressAlpha, casimir3d]
  norm_num
  linarith [sqrt_two_gt_14142135]

/-- `b_2(3, 2) = 1`: the stress tensor sits at the spin-2 unitarity bound. -/
theorem casimir3d_b2_three_two : casimir3d_b2 3 2 = 1 := by
  have h := casimir3d_b2_unitarity_eq_one 2
  norm_num at h
  exact h

end Quantitative

/-! ## D. The bound on `λ²_{σσT}` and on `c_T` -/

section StressTensor

/-- **Upper bound on the stress-tensor OPE coefficient** at `Δ_σ = 51815 / 100000`: in every
unitary 3D crossing solution, an operator of spin `2` and dimension `3` has
`p_T · c_0(T) ≤ 33`, with no assumption on the rest of the spectrum. -/
theorem bootstrap3d_stress_tensor_ope_bound (S : Unitary3DCrossingSolution (51815 / 100000))
    (iT : S.ι) (hℓ : S.ℓ iT = 2) (hΔ : S.Δ iT = 3) :
    S.p iT * (S.block iT).c 0 ≤ 33 := by
  set V : S.ι → ℝ := fun i => ∑ j : Fin 3, stressAlpha j * (S.block i).crossingVec j with hV
  have hpos : ∀ i, 0 ≤ V i := fun i => stressAlpha_block_nonneg (S.block i)
  have hsumm_term : ∀ k : Fin 3,
      Summable (fun i => stressAlpha k * (S.p i * (S.block i).crossingVec k)) :=
    fun k => (S.hsumm k).mul_left (stressAlpha k)
  have hsummV : Summable (fun i => S.p i * V i) := by
    have hsum := summable_sum (s := (Finset.univ : Finset (Fin 3))) fun k _ => hsumm_term k
    refine hsum.congr fun i => ?_
    simp only [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hzero : (∑ k : Fin 3, stressAlpha k * identity3dCrossingVec (51815 / 100000) k) +
      ∑' i, S.p i * V i = 0 := by
    have h1 : ∑ k : Fin 3, stressAlpha k *
        (identity3dCrossingVec (51815 / 100000) k +
          ∑' i, S.p i * (S.block i).crossingVec k) = 0 := by
      simp [S.hcross]
    have h2 : ∑ k : Fin 3, stressAlpha k *
        (identity3dCrossingVec (51815 / 100000) k +
          ∑' i, S.p i * (S.block i).crossingVec k) =
        (∑ k : Fin 3, stressAlpha k * identity3dCrossingVec (51815 / 100000) k) +
          ∑ k : Fin 3, ∑' i, stressAlpha k * (S.p i * (S.block i).crossingVec k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, tsum_mul_left]
    have h3 : (∑ k : Fin 3, ∑' i, stressAlpha k * (S.p i * (S.block i).crossingVec k)) =
        ∑' i, S.p i * V i := by
      rw [← Summable.tsum_finsetSum fun k _ => hsumm_term k]
      congr 1; ext i
      simp only [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    linarith
  have hid : (∑ k : Fin 3, stressAlpha k * identity3dCrossingVec (51815 / 100000) k) =
      -(1890398449047 / 125000000000) := by
    rw [Fin.sum_univ_three]
    simp only [stressAlpha, identity3dCrossingVec_0, identity3dCrossingVec_1,
      identity3dCrossingVec_2]
    norm_num
  have hsingle : S.p iT * V iT ≤ ∑' i, S.p i * V i :=
    hsummV.le_tsum iT fun i _ => mul_nonneg (S.hp i) (hpos i)
  -- quantitative bound on the stress-tensor block
  have hT : (S.block iT).c 0 * radialPow 3 0 * 91 ≤ V iT := by
    have key : ∀ (Δ : ℝ) (ℓ : ℕ) (Bk : Unitary3DBlockData (51815 / 100000) Δ ℓ),
        Δ = 3 → ℓ = 2 →
        Bk.c 0 * radialPow 3 0 * 91 ≤ ∑ j : Fin 3, stressAlpha j * Bk.crossingVec j := by
      intro Δ ℓ Bk hΔ' hℓ'
      subst hΔ' hℓ'
      have hge := Bk.functional_ge_of_pair_and_tail stressAlpha
        (b2_lo := 1) (by rw [casimir3d_b2_three_two])
        (fun t ht => stressAlpha_spin2_tail (Δ := 3) le_rfl ht)
      have hc0 : 0 ≤ Bk.c 0 * radialPow 3 0 := by
        have := radialPow_three_zero_ge
        exact mul_nonneg Bk.hc0_pos.le (by linarith)
      have hp := stressAlpha_T_pair_ge
      norm_num at hp hge ⊢
      nlinarith
    exact key (S.Δ iT) (S.ℓ iT) (S.block iT) hΔ hℓ
  have hc0 : 0 < (S.block iT).c 0 := (S.block iT).hc0_pos
  have hρ := radialPow_three_zero_ge
  have hp := S.hp iT
  -- p_T · c_0 · ρ³ · 91 ≤ p_T · V_T ≤ ∑' p V = -α · V_id
  have hchain : S.p iT * ((S.block iT).c 0 * radialPow 3 0 * 91) ≤
      1890398449047 / 125000000000 := by
    have := mul_le_mul_of_nonneg_left hT hp
    linarith
  have hpc : 0 ≤ S.p iT * (S.block iT).c 0 := mul_nonneg hp hc0.le
  nlinarith

/-- `c_T / c_T^{free}` in the normalization of this framework, through the Ward identity
`p_T c_0 ∝ Δ_σ² / c_T` and the free value `(p_T c_0)_{free} = 16` (see the module docstring). -/
noncomputable def cTRatioOverFree (a pT_c0 : ℝ) : ℝ := (2 * a) ^ 2 * 16 / pT_c0

/-- The free-scalar four-point function on the diagonal in radial coordinates:
`z + z/(1 - z) = 8ρ(1 + ρ²)/(1 - ρ²)²` for `z = 4ρ/(1 + ρ)²`, `0 ≤ ρ < 1`. -/
theorem freeScalar_diag_rho_identity {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    4 * ρ / (1 + ρ) ^ 2 + (4 * ρ / (1 + ρ) ^ 2) / (1 - 4 * ρ / (1 + ρ) ^ 2) =
      8 * ρ * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 2 := by
  have ha : (1 + ρ) ^ 2 ≠ 0 := by positivity
  have hb : (1 - ρ) ≠ 0 := by linarith
  have hc : (1 - ρ ^ 2) ≠ 0 := by nlinarith
  have hd : 1 - 4 * ρ / (1 + ρ) ^ 2 = (1 - ρ) ^ 2 / (1 + ρ) ^ 2 := by
    field_simp; ring
  rw [hd]
  field_simp
  ring

/-- `b_2(1, 0) = 1`, the radial coefficient of `φ²` used in `(p_T c_0)_{free} = 24 - 8 = 16`. -/
theorem casimir3d_b2_one_zero : casimir3d_b2 1 0 = 1 := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]
  norm_num

/-- **Lower bound on `c_T`** at `Δ_σ = 51815 / 100000`: if the crossing solution contains a
spin-2, dimension-3 operator with `p_T > 0`, then `c_T / c_T^{free} ≥ 13 / 25`. -/
theorem bootstrap3d_stress_tensor_cT_ratio_bound
    (S : Unitary3DCrossingSolution (51815 / 100000))
    (iT : S.ι) (hℓ : S.ℓ iT = 2) (hΔ : S.Δ iT = 3) (hpT : 0 < S.p iT) :
    (13 : ℝ) / 25 ≤ cTRatioOverFree (51815 / 100000) (S.p iT * (S.block iT).c 0) := by
  have hb := bootstrap3d_stress_tensor_ope_bound S iT hℓ hΔ
  have hpos : 0 < S.p iT * (S.block iT).c 0 := mul_pos hpT (S.block iT).hc0_pos
  unfold cTRatioOverFree
  rw [le_div_iff₀ hpos]
  nlinarith

end StressTensor

end Bootstrap3D
end Criticality
end Ising
end StatMech
