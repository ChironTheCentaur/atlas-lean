/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof

/-!
# The two-core master on the one-edge Core 2 Prop (P35-C22-wire)

The adaptive two-core master `adc_4d_two_core_master` (P35-C21a) takes Core 2 as
`K3Perm6BoundHyp C₃` (#154's name). The `k = 2` reduction chain of #160 and #162 ends in
`K3Perm6Bound 1` (#155's name), from `K2SlackRestrictMono` and then from the one-edge Prop
`K2SlackEdgeDelMono`. This file joins the two stacks and restates the master on the one-edge
Prop. There is no new mathematics.

## Main results

* `k3Perm6BoundHyp_iff_k3Perm6Bound`: the two Core 2 definitions are the same proposition
  (`Iff.rfl`; the bodies are identical, both under `open Classical in`).
* `k3Perm6BoundHyp_one_of_slackRestrictMono`, `k3Perm6BoundHyp_one_of_edgeDel`: Core 2 in the
  master's form, with `C₃ = 1`, from the two `k = 2` named Props.
* `adc_4d_two_core_master_of_slackRestrictMono`, `adc_4d_two_core_master_of_edgeDel`: the master
  with `K3Perm6BoundHyp C₃` replaced by `K2SlackRestrictMono` and by `K2SlackEdgeDelMono`.
  The remaining inputs are those of `adc_4d_two_core_master` (Core 3 on the three tower-2
  families and the summed rate).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- The critical free-boundary two-point function in `d = 4` (as in the master's file). -/
local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **The two Core 2 definitions agree.** #154's `K3Perm6BoundHyp` and #155's `K3Perm6Bound`
have the same body. -/
theorem k3Perm6BoundHyp_iff_k3Perm6Bound (C₃ : ℝ) : K3Perm6BoundHyp C₃ ↔ K3Perm6Bound C₃ := by
  exact Iff.rfl

/-- **Core 2 in the master's form from `K2SlackRestrictMono` (#160).** -/
theorem k3Perm6BoundHyp_one_of_slackRestrictMono (hM : K2SlackRestrictMono) :
    K3Perm6BoundHyp 1 := by
  exact (k3Perm6BoundHyp_iff_k3Perm6Bound 1).mpr (k3Perm6Bound_one_of_slackRestrictMono hM)

/-- **Core 2 in the master's form from the one-edge Prop `K2SlackEdgeDelMono` (#162).** -/
theorem k3Perm6BoundHyp_one_of_edgeDel (hM : K2SlackEdgeDelMono) : K3Perm6BoundHyp 1 := by
  exact k3Perm6BoundHyp_one_of_slackRestrictMono (k2SlackRestrictMono_of_edgeDel hM)

open Filter Topology Finset in
/-- **The adaptive two-core master on `K2SlackRestrictMono`.** `adc_4d_two_core_master` with
Core 2 taken from #160's `k = 2` restriction Prop (`C₃ = 1`). -/
theorem adc_4d_two_core_master_of_slackRestrictMono (hM : K2SlackRestrictMono)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    (δm ε₁ θD' : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R),
      (δm R i + ε₁ R i + (t2M R : ℝ) ^ 2 * θD' R i)) atTop (𝓝 0))
    (hmixI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i) c₁ ε₁ δm)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hmixO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i) c₁ ε₁ δm)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hmixM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i) c₁ ε₁ δm)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_two_core_master zero_le_one (k3Perm6BoundHyp_one_of_slackRestrictMono hM)
    hc₁ hc₁₁ δm ε₁ θD' hδm hε₁ hθD' hrate hmixI hclI hmixO hclO hmixM hclM

open Filter Topology Finset in
/-- **The adaptive two-core master on the one-edge Prop (P35-C22-wire).**
`adc_4d_two_core_master` with `K3Perm6BoundHyp C₃` replaced by `K2SlackEdgeDelMono` (#162):
deleting one coupling does not increase the normalized `k = 2` slack. The other inputs are
Core 3 (`InfVol4BallInterMixing2`, `InfVol4InterClusterTwoCrossings2`) on the three tower-2
families, with `Σ_{i<M} (δm + ε₁ + M² θ_D') → 0`. -/
theorem adc_4d_two_core_master_of_edgeDel (hM : K2SlackEdgeDelMono)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    (δm ε₁ θD' : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R),
      (δm R i + ε₁ R i + (t2M R : ℝ) ^ 2 * θD' R i)) atTop (𝓝 0))
    (hmixI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i) c₁ ε₁ δm)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hmixO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i) c₁ ε₁ δm)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hmixM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i) c₁ ε₁ δm)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_two_core_master zero_le_one (k3Perm6BoundHyp_one_of_edgeDel hM)
    hc₁ hc₁₁ δm ε₁ θD' hδm hε₁ hθD' hrate hmixI hclI hmixO hclO hmixM hclM

end Triviality
end Ising
end StatMech
