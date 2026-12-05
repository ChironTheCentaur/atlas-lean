/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveThreeCoreHeadline
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveThreeCoreHeadline`

* The block-summed bad weight on `GoodHarnack4Box` with rate `K / L(R)³ → 0` (0 Props).
* `K3ClusterSlack` gives `K3Perm6BoundHyp 1`, and the constant can be raised.
* The headline with `hbad` discharged.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveThreeCoreHeadline

open Filter Finset Topology
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice StatMech.Ising.Infrared

example : ∃ K : ℝ, 0 < K ∧
    InfVol4BlockBadWeight5 adL (fun R _ => GoodHarnack4Box R) (fun R => K / (adL R : ℝ) ^ 3) :=
  blockBadWeight5_goodHarnack4Box

example (K : ℝ) : Tendsto (fun R => K / (adL R : ℝ) ^ 3) atTop (𝓝 0) := tendsto_tc_badRate K

example (S : Finset (Site 4)) {M : ℕ} (hM : 1 ≤ M) :
    ∑ u ∈ S.filter (fun u => M < supNorm4 u), (1 : ℝ) / (supNorm4 u : ℝ) ^ 5 ≤ 216 / M :=
  tc_shell_sum_inv_five S hM

example {C₃ : ℝ} (h : K3Perm6BoundHyp C₃) (hC : C₃ ≤ 2 * C₃) : K3Perm6BoundHyp (2 * C₃) :=
  h.mono hC

example (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
      ∀ x y u v w : W, K3ClusterSlack H β J x y u v w) :
    K3Perm6BoundHyp 1 :=
  k3Perm6BoundHyp_one_of_clusterSlack h

example (hSM : DoubleCurrentSourceMono) : ShellLowerCoreHyp := shellLowerCoreHyp_of_sourceMono hSM

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCAdaptiveThreeCoreHeadline
