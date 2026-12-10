/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge

/-!
# Cell exclusion as explicit functional inequalities (`P46-C2B-SLAB-GLUING`)

## 1. Overview

An uncovered cell of the island slabs can be stated as an open hypothesis in two ways: as the
bare statement that the mixed system has no solution on the cell, or as the concrete inequalities
that a dual functional `α` must satisfy on the cell. This module gives the second form,
`CellFunctionalIneq`, and proves that it implies the first (`not_isingMixedODE_of_cellIneq`).

Every condition of `CellFunctionalIneq` is an inequality between explicit real functions of
`(Δ_σ, Δ_ε)`, the exchanged dimension `Δ`, the spin `ℓ` and the OPE-ratio variables `x, y`:
the pairings `evenQuadL`, `oddPsiL` of `α` with the radial term vectors, weighted by the
diagonal-ODE coefficients `evenDiagODECoeff`, `oddRpDiagODECoeff`. No solution structure,
block data or OPE coefficient appears in it. For a fixed rational `α` from an SDPB run it is a
statement one can check numerically, and a pure-kernel tile is exactly a proof of it.

| condition | inequality, for all `(Δ_σ, Δ_ε)` in the cell |
| --- | --- |
| `id` | `0 < α · F_id(Δ_σ, Δ_ε)` |
| `iso` | for all `x, y`: `0 ≤ E_ε(x, y) + x² O_σ`, both radial series summed with ODE weights |
| `even` | `ℓ = 0, Δ ≥ 3` or even `ℓ ≥ 2, Δ ≥ ℓ + 1`, all `x, y`: head `≥ 0`, later terms `≥ 0` |
| `odd` | `ℓ = 0, Δ ≥ 3` or `ℓ ≥ 1, Δ > ℓ + 1`: ODE head `≥ 0`, later terms `≥ 0` |

## 2. Main results

* `CellFunctionalIneq`: the inequalities.
* `not_isingMixedODE_of_cellIneq`: they exclude `isingMixedODE L` at every point of the cell.
* `slabExcluded_of_cellIneq`: the same, as `SlabExcluded` for the island system.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-- The isolated-operator pairing `E_ε(x, y) + x² O_σ` written out through the diagonal ODE:
the `ε` series at dimension `Δ_ε`, normalized to `c₀ = 4^{Δ_ε}`, and the `σ` series at
dimension `Δ_σ`, normalized to `c₀ = 4^{Δ_σ}`. -/
noncomputable def isoPairODE {L : ℕ} (hL : Odd L) (α : MixedVecL L) (ds de x y : ℝ) : ℝ :=
  (4 : ℝ) ^ de * ∑' k : ℕ, evenDiagODECoeff de 0 k * radialPow (de + 2 * k) 0 *
      evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y +
    x ^ 2 * ((4 : ℝ) ^ ds * ∑' k : ℕ, oddRpDiagODECoeff ds 0 (de - ds) k *
      radialPow (ds + k) 0 * oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))

/-- The positivity inequalities of a dual functional `α` of order `L` on the cell
`[sLo, sHi] × [eLo, eHi]`. See the module docstring. -/
structure CellFunctionalIneq (L : ℕ) (hL : Odd L) (α : MixedVecL L)
    (sLo sHi eLo eHi : ℝ) : Prop where
  /-- `Δ_σ` stays in `(1/2, 1)` on the cell, so the `σ` ODE has no resonance. -/
  sig_range : 1 / 2 < sLo ∧ sHi < 1
  /-- Identity positivity. -/
  id : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
    0 < mixedPairL α (mixedIdentityVecL L hL ds de)
  /-- Isolated `ε` and `σ` positivity. -/
  iso : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
    ∀ x y : ℝ, 0 ≤ isoPairODE hL α ds de x y
  /-- `ℤ₂`-even continuum positivity: an ODE head and every later radial term. -/
  even : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
    ∀ (Δ : ℝ) (ℓ : ℕ), (ℓ = 0 ∧ 3 ≤ Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) →
    ∀ x y : ℝ, ∃ K : ℕ,
      0 ≤ ∑ k ∈ Finset.range K, evenDiagODECoeff Δ ℓ k * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y ∧
      ∀ k : ℕ, K ≤ k → 0 ≤ evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y
  /-- `ℤ₂`-odd continuum positivity: an ODE head and every later radial term. -/
  odd : ∀ ds de, sLo ≤ ds → ds ≤ sHi → eLo ≤ de → de ≤ eHi →
    ∀ (Δ : ℝ) (ℓ : ℕ), (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ) →
    ∃ K : ℕ,
      0 ≤ ∑ k ∈ Finset.range K, oddRpDiagODECoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) ∧
      ∀ k : ℕ, K ≤ k → 0 ≤ oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k)

/-- The `ε` pairing of a diagonal-ODE solution, written out through the ODE coefficients. -/
theorem MixedCorrelator3DSolutionODE.eps_pair_eq.{u, v} {L : ℕ} {hL : Odd L} {ds de : ℝ}
    (S : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (α : MixedVecL L) (x y : ℝ) :
    mixedPairL α (S.epsBlock.vec x y) =
      (4 : ℝ) ^ de * ∑' k : ℕ, evenDiagODECoeff de 0 k * radialPow (de + 2 * k) 0 *
        evenQuadL hL α ds de (casimir3d de 0) (de + 2 * k) x y := by
  obtain ⟨-, heq⟩ := mixedPairL_tsum α
    (fun k => S.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0)
    (fun k => evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * k) x y) (S.epsBlock.hsumm x y)
  have hrat : ∀ k : ℕ, S.epsBlock.F.levelSum (2 * k) =
      S.epsBlock.F.levelSum 0 * evenDiagODECoeff de 0 k :=
    S.heps_ode.eq_mul_coeff (fun k hk => (evenDiagODEPivot_pos S.epsBlock.hunit hk).ne')
  rw [show S.epsBlock.vec x y = fun e j => ∑' k : ℕ,
      S.epsBlock.F.levelSum (2 * k) * radialPow (de + 2 * k) 0 *
        evenTermVecL L hL ds de (casimir3d de 0) (de + 2 * k) x y e j from rfl, heq,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hrat k, S.heps_norm]
  simp only [evenQuadL]
  ring

/-- The `σ` pairing of a diagonal-ODE solution, written out through the ODE coefficients. -/
theorem MixedCorrelator3DSolutionODE.sig_pair_eq.{u, v} {L : ℕ} {hL : Odd L} {ds de : ℝ}
    (S : MixedCorrelator3DSolutionODE.{u, v} L hL ds de) (α : MixedVecL L)
    (h0 : 1 / 2 < ds) (h1 : ds < 1) :
    mixedPairL α S.sigBlock.vec =
      (4 : ℝ) ^ ds * ∑' k : ℕ, oddRpDiagODECoeff ds 0 (de - ds) k * radialPow (ds + k) 0 *
        oddPsiL hL α ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k) := by
  obtain ⟨-, heq⟩ := mixedPairL_tsum α
    (fun k => S.sigBlock.F.rpCoeff k * radialPow (ds + k) 0)
    (fun k => oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k))
    S.sigBlock.hsumm
  have hrat : ∀ k : ℕ, S.sigBlock.F.rpCoeff k =
      S.sigBlock.F.rpCoeff 0 * oddRpDiagODECoeff ds 0 (de - ds) k :=
    S.hsig_ode.eq_mul_coeff (fun n hn => oddDiagODEPivot_ne_zero_sig h0 h1 hn)
  rw [show S.sigBlock.vec = fun e j => ∑' k : ℕ,
      S.sigBlock.F.rpCoeff k * radialPow (ds + k) 0 *
        oddTermVecL L hL ds de (casimir3d ds 0) ((-1) ^ (0 + k)) (ds + k) e j from rfl, heq,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hrat k, S.hsig_norm]
  simp only [oddPsiL]
  ring

/-- **Explicit functional inequalities exclude the cell.** If `α` satisfies
`CellFunctionalIneq` on `[sLo, sHi] × [eLo, eHi]`, the order-`L` diagonal-ODE mixed system has
no solution at any point of the cell. -/
theorem not_isingMixedODE_of_cellIneq.{u, v} {L : ℕ} {hL : Odd L} {α : MixedVecL L}
    {sLo sHi eLo eHi : ℝ} (H : CellFunctionalIneq L hL α sLo sHi eLo eHi)
    {ds de : ℝ} (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eLo ≤ de) (he1 : de ≤ eHi) :
    ¬ isingMixedODE.{u, v} L hL ds de := by
  rintro ⟨S⟩
  have h0 : 1 / 2 < ds := lt_of_lt_of_le H.sig_range.1 hs0
  have h1 : ds < 1 := lt_of_le_of_lt hs1 H.sig_range.2
  refine S.toMixedCorrelator3DSolutionL.exclusion α (H.id ds de hs0 hs1 he0 he1) ?_ ?_ ?_
  · intro x y
    have h := H.iso ds de hs0 hs1 he0 he1 x y
    simp only [isoPairODE] at h
    change 0 ≤ mixedPairL α (S.epsBlock.vec x y) + x ^ 2 * mixedPairL α S.sigBlock.vec
    rw [S.eps_pair_eq α x y, S.sig_pair_eq α h0 h1]
    exact h
  · intro i x y
    have hu : (S.ℓE i = 0 ∧ 3 ≤ S.ΔE i) ∨
        (2 ≤ S.ℓE i ∧ Even (S.ℓE i) ∧ (S.ℓE i : ℝ) + 1 ≤ S.ΔE i) := by
      rcases (S.blockE i).hunit with ⟨hl, -⟩ | h
      · exact Or.inl ⟨hl, S.gapE i hl⟩
      · exact Or.inr h
    obtain ⟨K, hhead, htail⟩ := H.even ds de hs0 hs1 he0 he1 _ _ hu x y
    exact (S.blockE i).pair_nonneg_of_diagODE (S.hE_ode i) α K x y hhead htail
  · intro k
    have hu : (S.ℓO k = 0 ∧ 3 ≤ S.ΔO k) ∨ (1 ≤ S.ℓO k ∧ (S.ℓO k : ℝ) + 1 < S.ΔO k) := by
      rcases (S.blockO k).hunit with ⟨hl, -⟩ | h
      · exact Or.inl ⟨hl, S.gapO k hl⟩
      · exact Or.inr h
    obtain ⟨K, hhead, htail⟩ := H.odd ds de hs0 hs1 he0 he1 _ _ hu
    exact (S.blockO k).pair_nonneg_of_diagODE (S.hO_ode k)
      (fun n hn => (oddDiagODEPivot_pos hu hn).ne') α K hhead htail

/-- `CellFunctionalIneq` as a `SlabExcluded` statement for any island system built on
`isingMixedODE L`. -/
theorem slabExcluded_of_cellIneq.{u, v} {L : ℕ} {hL : Odd L} {α : MixedVecL L}
    {sLo sHi eLo eHi : ℝ} (H : CellFunctionalIneq L hL α sLo sHi eLo eHi) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} L hL)) sLo sHi eLo eHi :=
  fun _ _ hs0 hs1 he0 he1 hSys => not_isingMixedODE_of_cellIneq H hs0 hs1 he0 he1 hSys.2.2.2

end Bootstrap3D
end Criticality
end Ising
end StatMech
