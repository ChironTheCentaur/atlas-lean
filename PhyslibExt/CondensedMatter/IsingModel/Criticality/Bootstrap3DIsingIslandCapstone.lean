/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLambda9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrderB4Uniform
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorB4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorUniform
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFirstSpin2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivity
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandGrid
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE

/-!
# 3D Ising bootstrap capstone: one CFT seen through every formalised truncation

The `Bootstrap3D*` modules each prove one statement about one truncation of the crossing
equations: single-correlator `⟨σσσσ⟩` bounds at `Λ = 7` and `Λ = 9`, the stress-tensor and
spin-2 bounds, and point exclusions of the mixed `⟨σσσσ⟩, ⟨σεσε⟩, ⟨εεεε⟩` system at `Λ = 3` and
`Λ = 5`. They live on different structures and say nothing about each other. This module puts
them on **one** hypothetical CFT and adds the Casimir-PDE route for the mixed system.

## Contents

1. **Mixed solutions from the Casimir PDE (`MixedPDESolutions`).** P40 turned single odd blocks
   with a formal Casimir series (`MixedOddBlockDataPDE`) into exact blocks. Here whole crossing
   solutions are built from such blocks, at `Λ = 3` (`MixedCorrelator3DSolutionPDE`) and at
   `Λ = 5` (`MixedOddBlockDataPDE5`, `MixedCorrelator3DSolution5PDE`), with no ratio field on
   any `ℤ₂`-odd block. `mixedGrid_excludes_pde` (all twelve grid points) and
   `mixedCert5_excludes_pde` (`(0.51815, 1.045)`) hold for them under the general-spin gap
   `MixedCasimirRatiosExact ℓ` for `ℓ ≥ 4` only; spins `≤ 3` are proved by P40.
2. **One CFT (`IsingIslandData`, `IsingIslandDataPDE`).** A `Λ = 7` single-correlator solution
   at `Δ_σ`, a `Λ = 3` and a `Λ = 5` mixed solution at `(Δ_σ, Δ_ε)`, and the link between them:
   `ε` is the lowest `ℤ₂`-even scalar, `Δ_ε ≤ Δ` for every scalar of the `σ × σ` spectrum
   (`heps_lowest`). This link turns "some scalar lies below `Δ_gap`" into a bound on `Δ_ε` itself.
3. **What is proved (`IsingIslandBounds`).** For every such CFT with `Δ_σ` in the strip
   `[1/2, 5184/10000]`: `1/2 < Δ_ε < 73/50`, so `2/5 < ν < 50/77` for `ν = 1/(3 - Δ_ε)`;
   `c_T / c_T^{free} ≥ 7/8`; `(Δ_σ, Δ_ε)` is not a grid point. At `Δ_σ = 0.51815`, with a
   `Λ = 9` solution as well: `Δ_ε < 29/20`, `2/5 < ν < 20/31`, five excluded `Δ_ε` values, a
   spin-2 primary below `315/100` and `c_T / c_T^{free} ≥ 913/1000`
   (`IsingIslandData.ising_point`). The PDE version (`IsingIslandDataPDE.ising_point`) has the
   same `Δ_ε` and `ν` bounds and all mixed exclusions with every block ratio derived.
4. **The island itself is a named gap (`IsingIslandClosed`).** `MixedIslandEnclosure Sys box`
   says every solution of a mixed truncation `Sys` lies in an open box. Under it,
   `ising_island_capstone` gives strict two-sided bounds on `η = 2Δ_σ - 1` and `ν`, and if the
   box has `Δ_ε > 7/5` the spin-2 window narrows to `315/100 → 307/100`.

## Why the island is a named gap, not a theorem

No formalised truncation can give a lower bound on `Δ_σ` or a lower bound on `Δ_ε` above
unitarity:

* Every single-correlator result is an exclusion above a gap: it proves that *some* scalar lies
  below `Δ_gap`, an upper bound only.
* The mixed results exclude isolated points, each with its own functional; the float search of
  P30 finds no certificate of that shape once `Δ_ε ≥ 103/100` for `Δ_σ ∈ [51/100, 53/100]`, and
  the `Λ = 5` program stops near `Δ_ε ≈ 1.0508` (both quoted from those modules, not proofs).
* In the literature the mixed `σ, ε` system isolates a closed island only at derivative orders
  well above `5` (Kos, Poland, Simmons-Duffin 2014). No such truncation is formalised, so
  `MixedIslandEnclosure` is stated for an arbitrary system `Sys` rather than for the `Λ = 3`
  or `Λ = 5` structures, for which it is not expected to hold.

So `η` is bounded here only by the strip hypothesis `Δ_σ ∈ [1/2, 5184/10000]`, i.e.
`0 ≤ η ≤ 46/1250` *by assumption*, and the proved lower bound on `ν` is the unitarity value
`2/5`. Both are stated as such.

## Comparison (every known value of each quantity, at `Δ_σ = 0.51815` unless noted)

| quantity | source | value | status |
|---|---|---|---|
| upper bound on the first scalar | `Bootstrap3DHighOrder` (`Λ = 7`) | `38/25` | Lean |
| | `Bootstrap3DLambda7Sharp` (PR #14) | `301/200` | Lean |
| | `Bootstrap3DHighOrderB4` (PR #21), strip PR #32 | `73/50` | Lean |
| | `Bootstrap3DLambda9` (PR #33) | `29/20` | Lean |
| upper bound on `Δ_ε` itself | this module, strip / point | `73/50` / `29/20` | Lean |
| lower bound on `Δ_ε` | this module (unitarity of `ε`) | `1/2` | Lean |
| `Δ_ε` | numerical island (`BootstrapDualCertificate` docstring) | `1.412625` | float |
| upper bound on `ν` | this module, strip / point | `50/77` / `20/31` | Lean |
| lower bound on `ν` | this module | `2/5` | Lean |
| `ν = 1/(3 - Δ_ε)` | from the numerical `Δ_ε` above | `≈ 0.62997` | float |
| `η` | strip hypothesis of this module | `[0, 46/1250]` | assumed |
| `η = 2Δ_σ - 1` | from the numerical `Δ_σ = 0.5181489(10)` | `≈ 0.03630` | float |
| `c_T / c_T^{free}` lower bound | PR #26 strip / PR #31 point | `7/8` / `913/1000` | Lean |
| first spin-2 upper bound | PR #22 / with scalar gap `7/5` | `315/100` / `307/100` | Lean |
| largest excluded mixed `Δ_ε` | PR #27 (`Λ = 5`) | `209/200` | Lean |

The single-correlator numbers in the first rows are not new: what this module adds is that they
bound `Δ_ε` (not just some scalar), that the mixed data is consistent with them, and the PDE
route for the mixed system. The float rows are not used in any proof.

## Scope

Every statement is conditional on the crossing-solution structures it takes: unitary radial
expansions, summability and the truncated crossing equations are hypotheses, as in each source
module. The named Props are `CasimirFormalB2Exact ℓ` (`ℓ ≥ 6`), `RadialGegenbauerPositivity ℓ`,
`MixedCasimirRatiosExact ℓ` (`ℓ ≥ 4`) on the PDE route, and `MixedIslandEnclosure` for the island.
The `ℤ₂`-even mixed blocks still carry their `b_2` and `c_k ≥ 0` fields. Nothing here derives
conformal invariance or the scaling limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## A. Mixed crossing solutions built from Casimir-PDE odd blocks -/

section MixedPDESolutions

/-- The general-spin gap at every spin, given it for `ℓ ≥ 4` (spins `≤ 3` are P40). -/
theorem mixedCasimirRatiosExact_all_of_ge_four (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (ℓ : ℕ) :
    MixedCasimirRatiosExact ℓ := by
  rcases le_or_gt ℓ 3 with h | h
  · exact mixedCasimirRatiosExact_of_le_three h
  · exact hR ℓ h

/-- `Λ = 3` crossing vector of a PDE odd block (the formula of `MixedOddBlockData.vec`). -/
def MixedOddBlockDataPDE.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataPDE ds de Δ ℓ) :
    MixedVec :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
    oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

/-- The crossing vector is unchanged by discharging the ratio fields. -/
theorem MixedOddBlockDataPDE.vec_toExact {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataPDE ds de Δ ℓ) (hR : MixedCasimirRatiosExact ℓ) :
    (B.toMixedOddBlockDataExact5 hR).toMixedOddBlockDataExact.toMixedOddBlockData.vec =
      B.vec :=
  rfl

/-- A `Λ = 3` mixed crossing solution (as `MixedCorrelator3DSolutionExact`) whose `ℤ₂`-odd
blocks, continuum and isolated `σ`, carry a formal Casimir series in place of ratio fields. -/
structure MixedCorrelator3DSolutionPDE (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type*
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type*
  /-- `ℤ₂`-even dimensions, spins, blocks and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockData ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, PDE blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockDataPDE ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε`, PDE block. -/
  sigBlock : MixedOddBlockDataPDE ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The fifteen crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **Discharging every odd ratio field of a `Λ = 3` solution.** The isolated `σ` (spin `0`) needs
nothing; the continuum needs the general-spin gap for `ℓ ≥ 4`. -/
def MixedCorrelator3DSolutionPDE.toExact {ds de : ℝ} (S : MixedCorrelator3DSolutionPDE ds de)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ) : MixedCorrelator3DSolutionExact ds de where
  ιE := S.ιE
  ιO := S.ιO
  ΔE := S.ΔE
  ℓE := S.ℓE
  blockE := S.blockE
  lamSS := S.lamSS
  lamEE := S.lamEE
  gapE := S.gapE
  ΔO := S.ΔO
  ℓO := S.ℓO
  blockO := fun k =>
    ((S.blockO k).toMixedOddBlockDataExact5
      (mixedCasimirRatiosExact_all_of_ge_four hR _)).toMixedOddBlockDataExact
  pO := S.pO
  hpO := S.hpO
  gapO := S.gapO
  epsBlock := S.epsBlock
  heps_norm := S.heps_norm
  lamSSE := S.lamSSE
  lamEEE := S.lamEEE
  sigBlock := (S.sigBlock.toMixedOddBlockDataExact5OfLeThree (by norm_num)).toMixedOddBlockDataExact
  hsig_norm := S.hsig_norm
  hsummE := S.hsummE
  hsummO := S.hsummO
  hcross := S.hcross

/-- **The twelve-point grid on the PDE route.** -/
theorem mixedGrid_excludes_pde (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ) {ds de : ℝ}
    (h : (ds, de) ∈ mixedGridPoints) (S : MixedCorrelator3DSolutionPDE ds de) : False :=
  mixedGrid_excludes_exact h (S.toExact hR)

/-- `Λ = 5` PDE odd block: `MixedOddBlockDataPDE` with the thirty-component summability of
`MixedOddBlockData5` in place of the fifteen-component one. -/
structure MixedOddBlockDataPDE5 (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` of `G^{RP}`. -/
  c : ℕ → ℝ
  /-- Unitarity: `Δ > 1/2` for scalars, `Δ > ℓ + 1` for spinning operators. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Reflection positivity of every radial coefficient. -/
  hc_nonneg : ∀ k, 0 ≤ c k
  /-- The formal Casimir solution `g^{δ/2, δ/2}`, `δ = Δ_ε - Δ_σ`. -/
  formal : MixedCasimirFormalBlock Δ ℓ (de - ds)
  /-- The radial coefficients are its diagonal `G^{RP}` coefficients. -/
  hc_diag : ∀ k, c k = formal.rpCoeff k
  /-- At a resonance the ratios are supplied rather than derived. -/
  hc_resonant : mixedResonant Δ ℓ → MixedRatioEqs Δ ℓ (de - ds) c
  /-- Summability of the thirty-component termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

namespace MixedOddBlockDataPDE5

variable {ds de Δ : ℝ} {ℓ : ℕ}

/-- The exact ratios hold for `B.c`, given the general-spin gap at this spin. -/
theorem ratioEqs (B : MixedOddBlockDataPDE5 ds de Δ ℓ) (hR : MixedCasimirRatiosExact ℓ) :
    MixedRatioEqs Δ ℓ (de - ds) B.c := by
  by_cases hres : mixedResonant Δ ℓ
  · exact B.hc_resonant hres
  · have hc : B.c = B.formal.rpCoeff := funext B.hc_diag
    rw [hc]
    exact hR Δ (de - ds) B.formal B.hunit hres

/-- **Discharging the ratio fields at `Λ = 5`.** -/
def toMixedOddBlockData5 (B : MixedOddBlockDataPDE5 ds de Δ ℓ) (hR : MixedCasimirRatiosExact ℓ) :
    MixedOddBlockData5 ds de Δ ℓ where
  c := B.c
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hc_nonneg := B.hc_nonneg
  hc1_eq := (B.ratioEqs hR).1
  hc2_scalar := fun h => ((B.ratioEqs hR).2.1 h).1
  hc2_spin := fun h => ((B.ratioEqs hR).2.2 h).1
  hc3_scalar := fun h => ((B.ratioEqs hR).2.1 h).2.1
  hc3_spin := fun h => ((B.ratioEqs hR).2.2 h).2.1
  hsumm := B.hsumm

/-- Thirty-component crossing vector (the formula of `MixedOddBlockData5.vec`). -/
def vec (B : MixedOddBlockDataPDE5 ds de Δ ℓ) : MixedVec5 :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

theorem vec_toMixedOddBlockData5 (B : MixedOddBlockDataPDE5 ds de Δ ℓ)
    (hR : MixedCasimirRatiosExact ℓ) : (B.toMixedOddBlockData5 hR).vec = B.vec :=
  rfl

end MixedOddBlockDataPDE5

/-- A `Λ = 5` mixed crossing solution (as `MixedCorrelator3DSolution5`) with PDE odd blocks. -/
structure MixedCorrelator3DSolution5PDE (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type*
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type*
  /-- `ℤ₂`-even dimensions, spins, blocks and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockData5 ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, PDE blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockDataPDE5 ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData5 ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε`, PDE block. -/
  sigBlock : MixedOddBlockDataPDE5 ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The thirty crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec5 ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **Discharging every odd ratio field of a `Λ = 5` solution.** -/
def MixedCorrelator3DSolution5PDE.toSolution5 {ds de : ℝ} (S : MixedCorrelator3DSolution5PDE ds de)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ) : MixedCorrelator3DSolution5 ds de where
  ιE := S.ιE
  ιO := S.ιO
  ΔE := S.ΔE
  ℓE := S.ℓE
  blockE := S.blockE
  lamSS := S.lamSS
  lamEE := S.lamEE
  gapE := S.gapE
  ΔO := S.ΔO
  ℓO := S.ℓO
  blockO := fun k =>
    (S.blockO k).toMixedOddBlockData5 (mixedCasimirRatiosExact_all_of_ge_four hR _)
  pO := S.pO
  hpO := S.hpO
  gapO := S.gapO
  epsBlock := S.epsBlock
  heps_norm := S.heps_norm
  lamSSE := S.lamSSE
  lamEEE := S.lamEEE
  sigBlock := S.sigBlock.toMixedOddBlockData5 (mixedCasimirRatiosExact_of_le_three (by norm_num))
  hsig_norm := S.hsig_norm
  hsummE := S.hsummE
  hsummO := S.hsummO
  hcross := S.hcross

/-- **The `Λ = 5` exclusion of `(0.51815, 1.045)` on the PDE route.** -/
theorem mixedCert5_excludes_pde (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (S : MixedCorrelator3DSolution5PDE (51815 / 100000) (209 / 200)) : False :=
  mixedCert5_excludes (S.toSolution5 hR)

end MixedPDESolutions

/-! ## B. One CFT through every truncation -/

section IsingIslandBounds

/-- `ν = 1 / (3 - Δ_ε)`, the correlation-length exponent of a `ℤ₂`-even relevant scalar. -/
def isingNu (de : ℝ) : ℝ := 1 / (3 - de)

/-- `η = 2 Δ_σ - 1`, the anomalous dimension of `σ`. -/
def isingEta (ds : ℝ) : ℝ := 2 * ds - 1

/-- Strict monotonicity of `ν` below `3`. -/
theorem isingNu_lt_isingNu {x y : ℝ} (hxy : x < y) (hy : y < 3) : isingNu x < isingNu y := by
  unfold isingNu
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- `ν < 1 / (3 - b)` from `Δ_ε < b < 3`. -/
theorem isingNu_lt_of_lt {de b : ℝ} (h : de < b) (hb : b < 3) : isingNu de < 1 / (3 - b) :=
  isingNu_lt_isingNu h hb

/-- `Δ_σ = 0.51815` lies in the `b_4` strip. -/
theorem ising3dDeltaSigma_mem_b4Strip :
    b4UniformStripLo ≤ ising3dDeltaSigma ∧ ising3dDeltaSigma ≤ b4UniformStripHi := by
  simp only [b4UniformStripLo, b4UniformStripHi, ising3dDeltaSigma]
  norm_num

/-- One hypothetical 3D Ising CFT with `(Δ_σ, Δ_ε) = (ds, de)`, seen through the formalised
truncations: its `⟨σσσσ⟩` crossing at `Λ = 7` with exact `b_2, b_4` blocks, its mixed system at
`Λ = 3` (exact odd blocks) and at `Λ = 5`, and the statement that `ε` is the lowest scalar of the
`σ × σ` OPE. -/
structure IsingIslandData (ds de : ℝ) where
  /-- `⟨σσσσ⟩` at `Λ = 7` with `c_1 = b_2 c_0`, `c_2 = b_4 c_0`. -/
  single : Unitary3DCrossingSolution7B4 ds
  /-- `ε` is the lowest scalar in `σ × σ`. -/
  heps_lowest : ∀ i, single.spin i = 0 → de ≤ single.dim i
  /-- The mixed system at `Λ = 3`, exact odd blocks. -/
  mixed : MixedCorrelator3DSolutionExact ds de
  /-- The mixed system at `Λ = 5`. -/
  mixed5 : MixedCorrelator3DSolution5 ds de

namespace IsingIslandData

variable {ds de : ℝ}

/-- Unitarity of the isolated `ε`: `Δ_ε > 1/2`. -/
theorem half_lt_de (D : IsingIslandData ds de) : 1 / 2 < de := by
  rcases D.mixed.epsBlock.hunit with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- `ν > 2/5`, from unitarity of `ε` alone. -/
theorem two_fifths_lt_nu (D : IsingIslandData ds de) (hde : de < 3) : 2 / 5 < isingNu de := by
  have := isingNu_lt_isingNu D.half_lt_de hde
  unfold isingNu at this ⊢
  norm_num at this ⊢
  linarith

/-- The point `(Δ_σ, Δ_ε)` is none of the twelve grid points. -/
theorem not_mem_mixedGrid (D : IsingIslandData ds de) : (ds, de) ∉ mixedGridPoints :=
  fun h => mixedGrid_excludes_exact h D.mixed

/-- **`Δ_ε < 73/50` uniformly on the strip**, as a bound on `ε` itself. -/
theorem de_lt_of_strip (D : IsingIslandData ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) : de < 73 / 50 := by
  obtain ⟨i, hs, hd, -⟩ := bootstrap3d_ising_lambda7_b4_uniform_gap_and_nu_bound h0 h1 D.single
  exact (D.heps_lowest i hs).trans_lt hd

/-- **Strip bounds.** For `Δ_σ ∈ [1/2, 5184/10000]`: `1/2 < Δ_ε < 73/50`,
`2/5 < ν < 50/77`, `c_T / c_T^{free} ≥ 7/8`, and `(Δ_σ, Δ_ε)` is not a grid point. -/
theorem strip_bounds (D : IsingIslandData ds de) (h0 : b4UniformStripLo ≤ ds)
    (h1 : ds ≤ b4UniformStripHi) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (∀ iT, D.single.spin iT = 2 → D.single.dim iT = 3 → 0 < D.single.weight iT →
        (7 : ℝ) / 8 ≤ cTRatioOverFree ds (D.single.weight iT * (D.single.block iT).c 0)) ∧
      (ds, de) ∉ mixedGridPoints := by
  have hde := D.de_lt_of_strip h0 h1
  have hu0 : uniformStripLo ≤ ds := by
    simp only [uniformStripLo, b4UniformStripLo] at h0 ⊢; linarith
  have hu1 : ds ≤ uniformStripHi := by
    simp only [uniformStripHi, b4UniformStripHi] at h1 ⊢; linarith
  refine ⟨⟨D.half_lt_de, hde⟩, ⟨D.two_fifths_lt_nu (by linarith), ?_⟩, ?_,
    D.not_mem_mixedGrid⟩
  · have := isingNu_lt_of_lt hde (by norm_num)
    norm_num at this ⊢
    exact this
  · intro iT hl hd hp
    exact bootstrap3d_lambda7_uniform_cT_ratio_bound hu0 hu1 D.single.toUnitary3DCrossingSolution7
      iT hl hd hp

/-- **At `Δ_σ = 0.51815`.** With a `Λ = 9` solution at the same point whose lowest scalar is `ε`:
`1/2 < Δ_ε < 29/20`, `2/5 < ν < 20/31`, `Δ_ε` is none of `19/20, 1, 101815/100000, 51/50,
209/200`, a spin-2 primary lies below `315/100`, and `c_T / c_T^{free} ≥ 913/1000`. -/
theorem ising_point (D : IsingIslandData ising3dDeltaSigma de)
    (S9 : Unitary3DCrossingSolution9 ising3dDeltaSigma)
    (h9 : ∀ i, S9.spin i = 0 → de ≤ S9.dim i) :
    (1 / 2 < de ∧ de < 29 / 20) ∧ (2 / 5 < isingNu de ∧ isingNu de < 20 / 31) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200) ∧
      (∃ i, D.single.spin i = 2 ∧ D.single.dim i < (315 : ℝ) / 100) ∧
      (∀ iT, D.single.spin iT = 2 → D.single.dim iT = 3 → 0 < D.single.weight iT →
        (913 : ℝ) / 1000 ≤
          cTRatioOverFree (51815 / 100000) (D.single.weight iT * (D.single.block iT).c 0)) := by
  obtain ⟨i, hs, hd, -⟩ := bootstrap3d_ising_lambda9_gap_and_nu_bound S9
  have hde : de < 29 / 20 := (h9 i hs).trans_lt hd
  have hcol := MixedCorrelator3DSolutionExact.ising_grid_column
    (D.mixed : MixedCorrelator3DSolutionExact (51815 / 100000) de)
  refine ⟨⟨D.half_lt_de, hde⟩, ⟨D.two_fifths_lt_nu (by linarith), ?_⟩,
    ⟨hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2, ?_⟩,
    bootstrap3d_ising_lambda7_first_spin2_lt D.single.toUnitary3DCrossingSolution7,
    fun iT hl hd hp => bootstrap3d_lambda7_b4_stress_tensor_cT_ratio_bound D.single iT hl hd hp⟩
  · have := isingNu_lt_of_lt hde (by norm_num)
    norm_num at this ⊢
    exact this
  · rintro rfl
    exact mixedCert5_excludes (D.mixed5 : MixedCorrelator3DSolution5 (51815 / 100000) (209 / 200))

end IsingIslandData

/-- The same CFT with every block ratio coming from the Casimir equation: the single-correlator
blocks of P38/P39 (`Unitary3DCrossingSolution7RP`, no `hc1_eq`, `hc2_eq` or `hck_nonneg` field
off resonances) and PDE odd blocks in both mixed truncations. -/
structure IsingIslandDataPDE (ds de : ℝ) where
  /-- `⟨σσσσ⟩` at `Λ = 7` with formal Casimir blocks. -/
  single : Unitary3DCrossingSolution7RP ds
  /-- `ε` is the lowest scalar in `σ × σ`. -/
  heps_lowest : ∀ i, single.spin i = 0 → de ≤ single.dim i
  /-- The mixed system at `Λ = 3`, PDE odd blocks. -/
  mixed : MixedCorrelator3DSolutionPDE ds de
  /-- The mixed system at `Λ = 5`, PDE odd blocks. -/
  mixed5 : MixedCorrelator3DSolution5PDE ds de

namespace IsingIslandDataPDE

variable {ds de : ℝ}

/-- Unitarity of the isolated `ε`: `Δ_ε > 1/2`. -/
theorem half_lt_de (D : IsingIslandDataPDE ds de) : 1 / 2 < de := by
  rcases D.mixed.epsBlock.hunit with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- **Bare-axioms-plus-PDE capstone at `Δ_σ = 0.51815`.** Under the three named block gaps
(`CasimirFormalB2Exact ℓ` for `ℓ ≥ 6`, `RadialGegenbauerPositivity`, `MixedCasimirRatiosExact ℓ`
for `ℓ ≥ 4`): `1/2 < Δ_ε < 73/50`, `2/5 < ν < 50/77`, and `Δ_ε` is none of the six mixed
exclusions on the `Δ_σ = 0.51815` column. -/
theorem ising_point (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (D : IsingIslandDataPDE ising3dDeltaSigma de) :
    (1 / 2 < de ∧ de < 73 / 50) ∧ (2 / 5 < isingNu de ∧ isingNu de < 50 / 77) ∧
      (de ≠ 19 / 20 ∧ de ≠ 1 ∧ de ≠ 101815 / 100000 ∧ de ≠ 51 / 50 ∧ de ≠ 209 / 200) := by
  obtain ⟨i, hs, hd, -⟩ := bootstrap3d_ising_lambda7_rp_gap_and_nu_bound hP hRP D.single
  have hde : de < 73 / 50 := (D.heps_lowest i hs).trans_lt hd
  have hcol := MixedCorrelator3DSolutionExact.ising_grid_column
    (D.mixed.toExact hR : MixedCorrelator3DSolutionExact (51815 / 100000) de)
  have hn : 2 / 5 < isingNu de := by
    have := isingNu_lt_isingNu D.half_lt_de (by linarith : de < 3)
    unfold isingNu at this ⊢
    norm_num at this ⊢
    linarith
  refine ⟨⟨D.half_lt_de, hde⟩, ⟨hn, ?_⟩, ⟨hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2, ?_⟩⟩
  · have := isingNu_lt_of_lt hde (by norm_num)
    norm_num at this ⊢
    exact this
  · rintro rfl
    exact mixedCert5_excludes_pde hR
      (D.mixed5 : MixedCorrelator3DSolution5PDE (51815 / 100000) (209 / 200))

/-- The PDE-route point is none of the twelve grid points. -/
theorem not_mem_mixedGrid (hR : ∀ ℓ : ℕ, 4 ≤ ℓ → MixedCasimirRatiosExact ℓ)
    (D : IsingIslandDataPDE ds de) : (ds, de) ∉ mixedGridPoints :=
  fun h => mixedGrid_excludes_pde hR h D.mixed

end IsingIslandDataPDE

end IsingIslandBounds

/-! ## C. The closed island: a named gap and the two-sided capstone -/

section IsingIslandClosed

/-- **Named gap: the closed island.** Every `(Δ_σ, Δ_ε)` at which the mixed truncation `Sys` has a
solution lies in the open box `(sLo, sHi) × (eLo, eHi)`. In the literature this holds for the
`σ, ε` system with gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` at derivative orders well above `5`; no such `Sys` is
formalised, and for the `Λ = 3` and `Λ = 5` structures it is not expected to hold. -/
def MixedIslandEnclosure (Sys : ℝ → ℝ → Prop) (sLo sHi eLo eHi : ℝ) : Prop :=
  ∀ ds de : ℝ, Sys ds de → sLo < ds ∧ ds < sHi ∧ eLo < de ∧ de < eHi

/-- **The 3D Ising island capstone.** Let `D` be a CFT as in `IsingIslandData` with `Δ_σ` in the
strip, and suppose its `(Δ_σ, Δ_ε)` also solves a mixed truncation `Sys` that is enclosed in the
box `(sLo, sHi) × (eLo, eHi)`. Then

* `2 sLo - 1 < η < 2 sHi - 1` and `η ≤ 2 · 5184/10000 - 1`;
* `max (2/5) (1 / (3 - eLo)) < ν < 50/77`, and `ν < 1 / (3 - eHi)` when `eHi < 3`;
* if `eLo ≥ 7/5` and `Δ_σ = 0.51815`, a spin-2 primary lies below `307/100` (instead of
  `315/100`).

Only the enclosure is assumed; every upper bound comes from the certified truncations. -/
theorem ising_island_capstone {Sys : ℝ → ℝ → Prop} {sLo sHi eLo eHi ds de : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) (hSys : Sys ds de)
    (D : IsingIslandData ds de) (h0 : b4UniformStripLo ≤ ds) (h1 : ds ≤ b4UniformStripHi) :
    (2 * sLo - 1 < isingEta ds ∧ isingEta ds < 2 * sHi - 1 ∧
        isingEta ds ≤ 2 * b4UniformStripHi - 1) ∧
      (max (2 / 5) (1 / (3 - eLo)) < isingNu de ∧ isingNu de < 50 / 77 ∧
        (eHi < 3 → isingNu de < 1 / (3 - eHi))) ∧
      (ds = ising3dDeltaSigma → 7 / 5 ≤ eLo →
        ∃ i, D.single.spin i = 2 ∧ D.single.dim i < (307 : ℝ) / 100) := by
  obtain ⟨hs0, hs1, he0, he1⟩ := hI ds de hSys
  obtain ⟨⟨-, hde⟩, ⟨hn0, hn1⟩, -, -⟩ := D.strip_bounds h0 h1
  have hde3 : de < 3 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hn1, fun h => isingNu_lt_of_lt he1 h⟩, ?_⟩
  · unfold isingEta; linarith
  · unfold isingEta; linarith
  · unfold isingEta; linarith
  · exact max_lt hn0 (isingNu_lt_isingNu he0 hde3)
  · rintro rfl hlo
    exact bootstrap3d_ising_lambda7_first_spin2_lt_of_gap D.single.toUnitary3DCrossingSolution7
      fun i hi => hlo.trans (he0.le.trans (D.heps_lowest i hi))

end IsingIslandClosed

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
