/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCGrowingExponentAnnuli
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCGrowingExponentAnnuli`

* The growing exponent is at least `4` and tends to infinity.
* The block count, the smallest block index and the sub-scale count tend to infinity.
* `ρout^{m²} ≤ L` on the trimmed blocks and the sub-scale radii fit in the buffer.
* Unconditional block glue on the growing blocks, and the two headlines run on the trivial
  values `ε ≡ 0` for the vanishing errors.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCGrowingExponentAnnuli

open StatMech.Ising.Triviality Filter

example (L : ℕ) : 4 ≤ ivGrowM L := four_le_ivGrowM L

example : ivGrowM 4 = 4 := by
  unfold ivGrowM
  norm_num [Nat.log]

example (c : ℕ) : ∀ᶠ k : ℕ in atTop, k ^ c ≤ 2 ^ k := eventually_pow_le_two_pow c

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGrowM (L R)) atTop atTop := tendsto_ivGrowM hL

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => (ivGeoIndexTrim (ivGrowM (L R)) (L R)).card) atTop atTop :=
  tendsto_card_ivGeoIndexTrim_grow hL

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivGeoJ (ivGrowM (L R)) (L R) / 2) atTop atTop :=
  tendsto_ivGeoJ_half_grow hL

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => Nat.log 4 (ivGrowM (L R))) atTop atTop :=
  tendsto_log_four_ivGrowM hL

example {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ ivGeoIndexTrim (ivGrowM L) L) :
    ivGeoOut (ivGrowM L) j ^ (ivGrowM L ^ 2) ≤ L :=
  ivGeoOut_pow_le_grow hL hj

example (L i j : ℕ) (hi : i ≤ Nat.log 4 (ivGrowM L)) :
    ivGeoHi (ivGrowM L) j ^ 4 ^ i ≤ ivGeoOut (ivGrowM L) j :=
  ivGeoHi_pow_four_pow_le (four_pow_le_of_le_log (by have := four_le_ivGrowM L; omega) hi) j

example : ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
    InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (ivWideShellEv
        (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
        (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
        fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) γ :=
  infVol4BlockGlue_growingAnnuli

/-- The headline's hypothesis shape, with the four Props as inputs. -/
example {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hcross : InfVol4BufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_growingExponent_twoCrossings hc₀ hc₁ hη hη' hε hη''
    hηt hη't hεt hη''t hon hbad hcross hbuf

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCGrowingExponentAnnuli
