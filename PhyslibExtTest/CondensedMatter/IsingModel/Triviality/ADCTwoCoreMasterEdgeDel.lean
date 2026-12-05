/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterEdgeDel
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterEdgeDel`

* The two Core 2 definitions are definitionally the same proposition.
* The one-edge Prop gives Core 2 in the master's form, and every larger constant.
* The axioms of the restated master.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterEdgeDel

open StatMech.Ising.Triviality

/-- #154's and #155's Core 2 definitions are definitionally equal. -/
example (C : ℝ) : K3Perm6BoundHyp C = K3Perm6Bound C := rfl

/-- The one-edge Prop gives Core 2 with any constant `C₃ ≥ 1`. -/
example (hM : K2SlackEdgeDelMono) {C : ℝ} (hC : 1 ≤ C) : K3Perm6BoundHyp C :=
  (k3Perm6BoundHyp_one_of_edgeDel hM).mono hC

/-- The restriction Prop follows from the one-edge Prop. -/
example (hM : K2SlackEdgeDelMono) : K3Perm6BoundHyp 1 :=
  k3Perm6BoundHyp_one_of_slackRestrictMono (k2SlackRestrictMono_of_edgeDel hM)

#print axioms adc_4d_two_core_master_of_edgeDel
#print axioms adc_4d_two_core_master_of_slackRestrictMono
#print axioms k3Perm6BoundHyp_one_of_edgeDel

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterEdgeDel
