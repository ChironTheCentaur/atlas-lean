/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian`

* The defect-bond identity and the Pfaffian ratio on the `5 × 5` torus, with no hypothesis.
* The weighted Kac–Ward identity at an arbitrary (large) complex weight.
* The McCoy–Wu identity and the lattice magnetization from the two torus `Prop`s.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian

open StatMech.Onsager StatMech.Ising Filter Topology

instance : Fact (2 < 5) := ⟨by norm_num⟩

-- The defect-bond identity at `β = 1`, `N = 3` on the `5 × 5` torus.
example : torusRowTwoPoint 5 1 3 =
    Real.tanh 1 ^ (torusRowPath 5 3).card * torusWeightedX 5 (torusDefectWeight 5 (Real.tanh 1) 3) /
      torusWeightedX 5 (fun _ => Real.tanh 1) :=
  torusRowTwoPoint_eq_defect_ratio 5 1 one_ne_zero 3

-- The ratio of Pfaffians.
example (β : ℝ) (hβ : β ≠ 0) (N : ℕ) :
    (torusRowTwoPoint 5 β N : ℂ) =
      (Real.tanh β : ℂ) ^ (torusRowPath 5 N).card *
        torusSectorCombo 5 (torusDefectWeight 5 (Real.tanh β) N) /
          torusSectorCombo 5 (fun _ => Real.tanh β) :=
  torusRowTwoPoint_eq_pfaffian_ratio 5 β hβ N

-- The weighted Kac–Ward identity holds far outside Sherman's radius (weight `10`).
example (a b : Fin 2) :
    ons_weightedSpinCharacterSum 5 (fun _ => (10 : ℂ)) a b ^ 2 =
      (1 - torusKW 5 (fun _ => (10 : ℂ)) a b).det :=
  weightedSpinCharacterSum_sq 5 _ a b

-- The row path has boundary `{(0,0), (N,0)}` for every `N`, also after wrapping around.
example : StatMech.Sharpness.HasOddBoundary (torusRowPath 5 7)
    (StatMech.Sharpness.sourcePair (torusRowSite 5 0) (torusRowSite 5 7)) :=
  hasOddBoundary_torusRowPath 5 7

-- The McCoy–Wu identity and Yang's magnetization from the two torus `Prop`s.
example (β : ℝ) (hβ : β ≠ 0) (h1 : TorusRowThermodynamicLimit β)
    (h2 : TorusPfaffianToeplitzLimit β) : McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_torus hβ h1 h2

example (β : ℝ) (hβ : ons_betaC < β) (h1 : TorusRowThermodynamicLimit β)
    (h2 : TorusPfaffianToeplitzLimit β) : magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_torus hβ h1 h2

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian
