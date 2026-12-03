/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT`

* The infinite-volume two-point function is translation invariant and equals `G`.
* `InfVol4ImprovedTreeDiagram` holds with `M ≡ 1` for every separation scale.
* With the two named inputs, the block Wick deviation at `L_R = ⌊√R⌋` tends to `0` and the
  block second moment diverges.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT

open StatMech.Ising.Triviality StatMech.Lattice Filter

example (x y : Site 4) :
    ivTwo x y = freePhysTwoPoint 4 (StatMech.Ising.betaC 4) (y - x) :=
  ivTwo_eq x y

example (x : Site 4) : ivTwo x x = 1 := by
  rw [ivTwo_eq, sub_self_eq_origin, Gc_origin]

example : InfVol4ImprovedTreeDiagram (fun R => Nat.sqrt R) (fun _ => 1) :=
  infVol4ImprovedTreeDiagram_one _

example (hχ : InfVol4BallSusceptibilityLowerBound) (M : ℕ → ℝ) (hM : Tendsto M atTop atTop)
    (h : InfVol4ImprovedTreeDiagram (fun R => Nat.sqrt R) M) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero _ M h hχ sqrt_scale_full_rate hM

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeBoxCLT
