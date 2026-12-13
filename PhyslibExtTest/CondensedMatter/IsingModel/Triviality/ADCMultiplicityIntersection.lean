/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiplicityIntersection
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiplicityIntersection`

* `Box4ImprovedTreeDiagram` holds with `M ≡ 1` for every separation scale.
* P28's cluster-form multiplicity hypothesis implies it.
* With `Box4FreeBCComparison`, the improved tree-diagram bound at `L_R = ⌊√R⌋` and `M → ∞`
  gives the Gaussian limit of the normalized 4th cumulant.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCMultiplicityIntersection

open StatMech.Ising.Triviality StatMech.Lattice Filter
open StatMech.Ising (boxFinset betaC)

example : Box4ImprovedTreeDiagram (fun R => Nat.sqrt R) (fun _ => 1) :=
  box4ImprovedTreeDiagram_one _

-- Halving `M` keeps the bound.
example (M : ℕ → ℝ) (hM : ∀ R, 0 < M R) (h : Box4ImprovedTreeDiagram (fun R => R) M) :
    Box4ImprovedTreeDiagram (fun R => R) (fun R => M R / 2) :=
  box4ImprovedTreeDiagram_anti
    (Eventually.of_forall fun R => ⟨by have := hM R; positivity, by linarith [hM R]⟩) h

example (hcmp : Box4FreeBCComparison) (M : ℕ → ℝ) (hM : Tendsto M atTop atTop)
    (h : Box4ImprovedTreeDiagram (fun R => Nat.sqrt R) M) :
    Tendsto
      (fun R : ℕ =>
        let G := StatMech.Sharpness.graphS 4 (boxFinset 4 (2 * R))
        let m2 := StatMech.Ising.isingExpectation G (betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, StatMech.Ising.spin s x) ^ 2)
        let m4 := StatMech.Ising.isingExpectation G (betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, StatMech.Ising.spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) :=
  (adc_4d_critical_box_gaussian_clt_of_freeBC_improved_tree hcmp
    ⟨fun R => Nat.sqrt R, M, sqrt_scale_full_rate, hM, h⟩).1

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCMultiplicityIntersection
