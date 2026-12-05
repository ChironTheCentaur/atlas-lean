/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoreRandomCurrentBounds
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoreRandomCurrentBounds`

* (M2) from `ConnMono1`, with `S = univ`.
* Core 1 from the two Props, and from #151's Prop.
* The 0-Prop instances and the Core 2 interface.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCoreRandomCurrentBounds

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice
open scoped symmDiff

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
/-- (M2) with `S = univ`, from `ConnMono1`. -/
example (hCM : ConnMono1) (A : Finset V) (a b : V) :
    currentSum G β J (A ∆ pairSrc a b) * currentSum G β J ∅ *
        twoPt G β (couplingIn J Finset.univ) a b ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G Finset.univ m a b) :=
  dce_connIn_ge_of_connMono G hCM hβ hJ Finset.univ A a b

open Classical in
/-- Core 1 at `S = T`, from the two Props. -/
example (hCM : ConnMono1) (hM1 : ShellPairSourceMono) (S : Finset V) (x₁ u v x₂ : V) :
    (currentSum G β J ∅) ^ 2 * twoPt G β J u x₂ *
        (twoPt G β J x₁ v * twoPt G β J u v -
          twoPt G β J x₁ v * (twoPt G β J u v - twoPt G β (couplingIn J S) u v) -
          (twoPt G β J x₁ v - twoPt G β (couplingIn J S) x₁ v) * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G S m u v ∧ ConnIn G S m v x₁) :=
  dce_shell_lower_of_cores G hCM hM1 hβ hJ S S x₁ u v x₂

open Classical in
/-- `ConnMono1` for re-rooted pairs holds with no hypothesis. -/
example (x₁ u x₂ v : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) ∅ (fun m => CurrentConnected G m u v) *
        currentSum G β J (pairSrc u x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected G m u v) * currentSum G β J ∅ :=
  connMono1_reRooted G hβ hJ x₁ u x₂ v

open Classical in
/-- `ShellPairSourceMono` at `S = T = univ` holds with no hypothesis. -/
example (x₁ u v x₂ : V) :
    twoPt G β J u x₂ * doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
        (fun m => ConnIn G Finset.univ m u v ∧ ConnIn G Finset.univ m v x₁) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G Finset.univ m u v ∧ ConnIn G Finset.univ m v x₁) :=
  shellPairSourceMono_univ G hβ hJ x₁ u v x₂

open Classical in
/-- Core 2 on the diagonal `v = u`. -/
example (x y u w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u u ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u u w :=
  dce_k3_le_perm6_left_self G hβ hJ x y u w

end FiniteGraph

/-- Core 1 from the two Props. -/
example (hCM : ConnMono1) (hM1 : ShellPairSourceMono) : ShellLowerCore :=
  shellLowerCore_of_cores hCM hM1

/-- The two Props are instances of #151's Prop. -/
example (hSM : DoubleCurrentSourceMono) : ConnMono1 ∧ ShellPairSourceMono :=
  ⟨connMono1_of_sourceMono hSM, shellPairSourceMono_of_sourceMono hSM⟩

/-- Core 2: a larger constant is weaker. -/
example (h : K3Perm6Bound 1) : K3Perm6Bound 2 :=
  h.mono (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCCoreRandomCurrentBounds
