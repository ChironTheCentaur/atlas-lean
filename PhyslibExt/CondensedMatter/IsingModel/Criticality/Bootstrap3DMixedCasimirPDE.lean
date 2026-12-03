/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Spin0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Spin1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Spin2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirPDE.Spin3

/-!
# Mixed (`σ × ε`) radial ratios `b_1^{RP}, …, b_5^{RP}` from the Casimir equation

`MixedOddBlockDataExact` (P22) and `MixedOddBlockDataExact5` (P29) take the radial ratios of the
reflection-positive mixed block `G^{RP}` as structure fields (`hc1_eq`, `hc2_*`, …, `hc5_*`),
with the closed forms `rpB1` … `rpB5` found outside Lean by solving the Casimir equation and
fitting. This module derives them from the unequal-external `d = 3` Dolan–Osborn Casimir equation
for `g^{δ/2, δ/2}` (`δ = Δ_ε - Δ_σ`), written on formal `(ρ, ρ̄)` series.

## Results

* `mixedCasimirRatiosExact_of_le_three`: for spins `ℓ = 0, 1, 2, 3`, every formal Casimir solution
  (`MixedCasimirFormalBlock`) in the unitary range and off resonances has
  `c_k = b_k^{RP}(Δ, ℓ; δ) c_0` for `k = 1, …, 5`, with `b_k^{RP}` exactly the existing `rpB1`,
  `rpB2`, `rpB3`, `rpB4`, `rpB5` (spinning) and `rpB2Scalar` … `rpB5Scalar` (spin `0`), for every
  real `δ`.
* Resonances (`mixedResonant`): the only one at `ℓ ≤ 3` in the unitary range is `ℓ = 3`, `Δ = 7`
  (`mixedResonant_spin3_seven`), where `casimir3d 8 0 = casimir3d 7 3` and the formal equations do
  not fix `c_1 / c_0` (a rank check outside Lean confirms that the target is undetermined there).
* `MixedOddBlockDataPDE`: odd block data carrying a formal Casimir solution in place of the ratio
  fields; `toMixedOddBlockDataExact5` turns it into `MixedOddBlockDataExact5` (hence
  `MixedOddBlockDataExact` and the P9/P22 exclusions), with no hypothesis at `ℓ ≤ 3`
  (`toMixedOddBlockDataExact5OfLeThree`) and under the named gap `MixedCasimirRatiosExact ℓ`
  for `ℓ ≥ 4`.

## Method

The operator is cleared by `(ρ - 1)(ρ + 1)⁴(ρ̄ - 1)(ρ̄ + 1)⁴`, which turns it into a 32-term
stencil on the coefficients (`mixed_casimir_monomial_symbol`, proved by `field_simp; ring`).
Each coefficient `a n m` with `n ≤ 5` is then tied to `a 0 (-ℓ)` by one row of the stencil:
level-`n` coefficients with `m ≤ 0` from the left end (shift `(0, 1)`), those with `m > 0` from the
right end (shift `(1, 0)`). The pivot of the coefficient `(n, m)` vanishes only where
`casimir3d (Δ + n) j = casimir3d Δ ℓ` with `j = |m|` or `j = m`, `j ≡ ℓ + n`; in the unitary range
that is a resonance. Each row step is a cleared identity proved by `linear_combination`, with the
common factors cancelled by products of such pivots, which are nonzero on the stated range. The
level sums and the `G^{RP}` prefactor `((1 - ρ)/(1 + ρ))^{2δ}` (Taylor coefficients `rpPref`,
pinned down by the ODE `(1 - ρ²) f' = -4δ f`) then give `c_k`. Rows, multipliers and identities
are generated outside Lean (exact sympy, `derive/` in the work folder) and only checked here; the
generator also re-derives `rpB1` … `rpB5` from the same equations at random rational points.

## Scope

As in `Bootstrap3DCasimirPDE` (P38, equal externals), what is formal is the coefficient algebra:
that the actual conformal block has such a `(ρ, ρ̄)` expansion (convergence, termwise
differentiation) is not formalised, and the ratios for `ℓ ≥ 4` remain the named gap
`MixedCasimirRatiosExact ℓ`. P38's stencil is the `δ = 0`, even-spin specialisation of this one
(after removing the factor `(1 + ρ)(1 + ρ̄)`); this module does not import it.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

/-! ## Resonances, the general-spin gap, and exact block data -/

section MixedCasimirAssembly

/-- A *formal resonance* at levels `1 ≤ n ≤ 5`: `casimir3d (Δ + n) j = casimir3d Δ ℓ` for some
`j ≤ ℓ - n - 2` with `j ≡ ℓ + n (mod 2)`. Such a `j` lies below the spin window `ℓ - n … ℓ + n`
of level `n` but inside the formal support `|m| ≤ ℓ + n`, and the formal equations then allow a
second solution. Every pivot of the chains in `Spin0` … `Spin3` that vanishes in the unitary range
does so at a resonance. -/
def mixedResonant (Δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ n j : ℕ, 1 ≤ n ∧ n ≤ 5 ∧ j + n + 2 ≤ ℓ ∧ (j + n + ℓ) % 2 = 0 ∧
    casimir3d (Δ + n) j = casimir3d Δ ℓ

/-- There is no resonance at spins `ℓ ≤ 2`. -/
theorem not_mixedResonant_of_le_two {Δ : ℝ} {ℓ : ℕ} (hℓ : ℓ ≤ 2) : ¬ mixedResonant Δ ℓ := by
  rintro ⟨n, j, hn, -, hj, -⟩
  omega

/-- The spin-`3` resonance: `Δ = 7` (level `1`, `j = 0`). -/
theorem mixedResonant_spin3_seven : mixedResonant 7 3 :=
  ⟨1, 0, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num [casimir3d]⟩

/-- The exact radial ratios `c_k = b_k^{RP} c_0`, `k = 1, …, 5`, in the scalar and spinning forms
used by `MixedOddBlockDataExact5`. -/
def MixedRatioEqs (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (c : ℕ → ℝ) : Prop :=
  c 1 = rpB1 Δ ℓ δ * c 0 ∧
    (ℓ = 0 → c 2 = rpB2Scalar Δ δ * c 0 ∧ c 3 = rpB3Scalar Δ δ * c 0 ∧
      c 4 = rpB4Scalar Δ δ * c 0 ∧ c 5 = rpB5Scalar Δ δ * c 0) ∧
    (1 ≤ ℓ → c 2 = rpB2 Δ ℓ δ * c 0 ∧ c 3 = rpB3 Δ ℓ δ * c 0 ∧
      c 4 = rpB4 Δ ℓ δ * c 0 ∧ c 5 = rpB5 Δ ℓ δ * c 0)

/-- **Named gap (general spin).** At spin `ℓ`, in the unitary range and off the resonances, every
formal Casimir solution has the exact ratios. Proved for `ℓ ≤ 3`
(`mixedCasimirRatiosExact_of_le_three`); for `ℓ ≥ 4` it is the open input. -/
def MixedCasimirRatiosExact (ℓ : ℕ) : Prop :=
  ∀ (Δ δ : ℝ) (F : MixedCasimirFormalBlock Δ ℓ δ),
    ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)) → ¬ mixedResonant Δ ℓ →
      MixedRatioEqs Δ ℓ δ F.rpCoeff

open MixedCasimirFormalBlock in
theorem mixedCasimirRatiosExact_zero : MixedCasimirRatiosExact 0 := by
  intro Δ δ F hu _
  have hΔ : 1 / 2 < Δ := by
    rcases hu with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  exact ⟨rpCoeff_one_spin0 F hΔ, fun _ => ⟨rpCoeff_two_spin0 F hΔ, rpCoeff_three_spin0 F hΔ,
    rpCoeff_four_spin0 F hΔ, rpCoeff_five_spin0 F hΔ⟩, fun h => absurd h (by norm_num)⟩

open MixedCasimirFormalBlock in
theorem mixedCasimirRatiosExact_one : MixedCasimirRatiosExact 1 := by
  intro Δ δ F hu _
  have hΔ : (2 : ℝ) < Δ := by
    rcases hu with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · push_cast at h; linarith
  exact ⟨rpCoeff_one_spin1 F hΔ, fun h => absurd h (by norm_num), fun _ => ⟨rpCoeff_two_spin1 F hΔ,
    rpCoeff_three_spin1 F hΔ, rpCoeff_four_spin1 F hΔ, rpCoeff_five_spin1 F hΔ⟩⟩

open MixedCasimirFormalBlock in
theorem mixedCasimirRatiosExact_two : MixedCasimirRatiosExact 2 := by
  intro Δ δ F hu _
  have hΔ : (3 : ℝ) < Δ := by
    rcases hu with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · push_cast at h; linarith
  exact ⟨rpCoeff_one_spin2 F hΔ, fun h => absurd h (by norm_num), fun _ => ⟨rpCoeff_two_spin2 F hΔ,
    rpCoeff_three_spin2 F hΔ, rpCoeff_four_spin2 F hΔ, rpCoeff_five_spin2 F hΔ⟩⟩

open MixedCasimirFormalBlock in
theorem mixedCasimirRatiosExact_three : MixedCasimirRatiosExact 3 := by
  intro Δ δ F hu hnr
  have hΔ : (4 : ℝ) < Δ := by
    rcases hu with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · push_cast at h; linarith
  have h7 : Δ ≠ 7 := by
    rintro rfl
    exact hnr mixedResonant_spin3_seven
  exact ⟨rpCoeff_one_spin3 F hΔ h7, fun h => absurd h (by norm_num), fun _ =>
    ⟨rpCoeff_two_spin3 F hΔ h7, rpCoeff_three_spin3 F hΔ h7, rpCoeff_four_spin3 F hΔ h7,
      rpCoeff_five_spin3 F hΔ h7⟩⟩

/-- **Spins `0` to `3`:** the exact ratios `b_1^{RP}, …, b_5^{RP}` follow from the
unequal-external Casimir equation alone. -/
theorem mixedCasimirRatiosExact_of_le_three {ℓ : ℕ} (hℓ : ℓ ≤ 3) : MixedCasimirRatiosExact ℓ := by
  match ℓ, hℓ with
  | 0, _ => exact mixedCasimirRatiosExact_zero
  | 1, _ => exact mixedCasimirRatiosExact_one
  | 2, _ => exact mixedCasimirRatiosExact_two
  | 3, _ => exact mixedCasimirRatiosExact_three
  | _ + 4, h => exact absurd h (by omega)

/-- Odd (`σ × ε`) block data whose radial coefficients are the diagonal `G^{RP}` coefficients of
a formal Casimir solution, with no ratio fields: the ratios are derived
(`toMixedOddBlockDataExact5`). At a resonance (spin `3`: `Δ = 7` only) the formal equations do not
fix them, and `hc_resonant` supplies them. -/
structure MixedOddBlockDataPDE (ds de Δ : ℝ) (ℓ : ℕ) where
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
  /-- Summability of the termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

namespace MixedOddBlockDataPDE

variable {ds de Δ : ℝ} {ℓ : ℕ}

/-- The exact ratios hold for `B.c`, given the general-spin gap at this spin. -/
theorem ratioEqs (B : MixedOddBlockDataPDE ds de Δ ℓ) (hR : MixedCasimirRatiosExact ℓ) :
    MixedRatioEqs Δ ℓ (de - ds) B.c := by
  by_cases hres : mixedResonant Δ ℓ
  · exact B.hc_resonant hres
  · have hc : B.c = B.formal.rpCoeff := funext B.hc_diag
    rw [hc]
    exact hR Δ (de - ds) B.formal B.hunit hres

/-- **Discharging the ratio fields.** PDE block data at a spin where the general-spin gap holds
(every `ℓ ≤ 3`, by `mixedCasimirRatiosExact_of_le_three`) is `MixedOddBlockDataExact5` data. -/
def toMixedOddBlockDataExact5 (B : MixedOddBlockDataPDE ds de Δ ℓ)
    (hR : MixedCasimirRatiosExact ℓ) : MixedOddBlockDataExact5 ds de Δ ℓ where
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
  hc4_scalar := fun h => ((B.ratioEqs hR).2.1 h).2.2.1
  hc4_spin := fun h => ((B.ratioEqs hR).2.2 h).2.2.1
  hc5_scalar := fun h => ((B.ratioEqs hR).2.1 h).2.2.2
  hc5_spin := fun h => ((B.ratioEqs hR).2.2 h).2.2.2

/-- Spins `0` to `3`: PDE block data is `MixedOddBlockDataExact5` data with nothing assumed. -/
def toMixedOddBlockDataExact5OfLeThree (B : MixedOddBlockDataPDE ds de Δ ℓ) (hℓ : ℓ ≤ 3) :
    MixedOddBlockDataExact5 ds de Δ ℓ :=
  B.toMixedOddBlockDataExact5 (mixedCasimirRatiosExact_of_le_three hℓ)

/-- The pairing inequalities `c_k ≤ c_{k+2}` (`k ≤ 3`) of `Bootstrap3DMixedRadialRecursionLambda5`
for PDE block data at spins `ℓ ≤ 3`. -/
theorem c_le_c_add_two (B : MixedOddBlockDataPDE ds de Δ ℓ) (hℓ : ℓ ≤ 3) {k : ℕ} (hk : k ≤ 3) :
    B.c k ≤ B.c (k + 2) :=
  (B.toMixedOddBlockDataExact5OfLeThree hℓ).c_le_c_add_two hk

end MixedOddBlockDataPDE

end MixedCasimirAssembly

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
