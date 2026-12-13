/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit`

* The pointwise moment-ratio split.
* The two moment Props hold with `η ≡ 1`, and together give `InfVol4WideMomentRatioOn`.
* The #128 headline at `m = 4` with the moment ratio replaced by the two moment Props.
* The finite-graph two-pair bounds (diagonal, disjoint clusters, same cluster, assembly).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

example {Ω : Type*} {w X : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ 7) :
    momentRatioBad w X (1 / 4) ≤ firstMomentBad w X (1 * 3) + secondMomentBad w X (4 * 3 ^ 2) :=
  momentRatioBad_le_first_add_second hw hw0 hX0 hXB one_pos (by norm_num) (by norm_num)
    (by norm_num)

example (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ)
    (Good : IvGoodPoint) :
    InfVol4WideMomentRatioOn L T b rlo rhi Good (1 / 2) fun R => (fun _ => (1 : ℝ)) R + 1 :=
  wideMomentRatioOn_of_first_second (β := fun _ _ => 1) (fun _ _ => one_pos) one_pos
    (C := 2) two_pos (by norm_num) (wideFirstMomentLowerOn_one L T b rlo rhi Good _ 1)
    (wideSecondMomentUpperOn_one L T b rlo rhi Good _ 2)

example {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) {ηL ηU η' ε η'' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R) (hη'' : ∀ R, 0 ≤ η'' R)
    (hηLt : Tendsto ηL atTop (nhds 0)) (hηUt : Tendsto ηU atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut 4 j) η'') :
    Tendsto ivBlockM2 atTop atTop :=
  (adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_momentSplit_four hβ hc hC hηL hηU hη' hε
    hη'' hηLt hηUt hη't hεt hη''t hlow hup hbad hsingle hbuf).2

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)

include hβ hJ

open Classical in
example (u x₂ v w w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v w') ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J v w * expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) :=
  twoPair_diag_le G hβ hJ _ v w w'

open Classical in
example (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v') ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J v w ^ 2 * twoPt G β J v' w' *
            expectationJ G β J (pairSrc u x₂ ∆ pairSrc v' w') +
          twoPt G β J v' w' ^ 2 * twoPt G β J v w *
            expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) :=
  twoPair_disjoint_le G hβ hJ u x₂ v w v' w'

open Classical in
/-- The disjoint event is empty on the diagonal `v = v'`: no self-cancelling term survives. -/
example (u x₂ v w w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v w' ∧
          ¬ CurrentConnected G m v v) = 0 := by
  unfold doubleCurrentEventSum
  refine (tsum_congr fun pq => ?_).trans tsum_zero
  simp [CurrentConnected.refl G]

open Classical in
example (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
          CurrentConnected G m v w' ∧ ¬ CurrentConnected G m u v) ≤
      twoPt G β J u x₂ * doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
          CurrentConnected G m v w') :=
  twoPair_sameCluster_out_le G hβ hJ u x₂ v w v' w'

open Classical in
example (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w') ≤
      (currentSum G β J ∅) ^ 2 *
          (twoPt G β J v w ^ 2 * twoPt G β J v' w' *
              expectationJ G β J (pairSrc u x₂ ∆ pairSrc v' w') +
            twoPt G β J v' w' ^ 2 * twoPt G β J v w *
              expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) +
        twoPt G β J u x₂ * doubleCurrentEventSum G β J ∅ ∅
          (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
            CurrentConnected G m v w') +
        doubleCurrentEventSum G β J (pairSrc u x₂) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m v w ∧
            CurrentConnected G m v v' ∧ CurrentConnected G m v w') :=
  twoPair_le_split G hβ hJ u x₂ v w v' w'

end FiniteGraph

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit
