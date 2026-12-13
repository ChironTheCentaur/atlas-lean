/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent`

* Few global hits imply few local hits up to the one-sided glue weight.
* The concrete shells are inner/outer local on the sparse scales.
* A local family needs no localization Prop: box mixing gives outer mixing with `2δ`.
* Shell moment ratio + box mixing + glue give the 4D block-spin Wick limit.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter

open Classical in
example {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E E' : ℕ → Ω → Prop) (I : Finset ℕ) (M : ℝ) :
    wInt w (fun ω => if ((hitPattern E I ω).card : ℝ) < M then 1 else 0) ≤
      wInt w (fun ω => if ((hitPattern E' I ω).card : ℝ) < M then 1 else 0) +
        ∑ k ∈ I, wInt w (fun ω => if E' k ω ∧ ¬ E k ω then 1 else 0) :=
  wInt_count_lt_le_glue hw hw0 E E' I M

example (L : ℕ → ℕ) :
    IvEvLocal (fun R => ivSparseScaleSet (L R)) (ivShellEv (ivShellLo L) (ivShellHi L))
      (ivShellHi L) (ivShellOut L) :=
  ivShell_local L

example {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivShellH (L R)) atTop atTop :=
  tendsto_ivShellH hL

example {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {Ev : IvEventFamily} {ρin ρout : ℕ → ℕ → ℕ}
    {δ : ℕ → ℝ} (hloc : IvEvLocal S Ev ρin ρout)
    (hM : InfVol4ReRootedBoxMixing L S ρin ρout δ) :
    InfVol4EvOuterMixing L S Ev fun R => 2 * δ R :=
  evOuterMixing_of_boxMixing hloc hM

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    InfVol4EvGlue L S (fun _ n x₁ x₃ u k q => ivHit n x₁ x₃ u k q) fun _ => 0 :=
  evGlue_ivHit L S

example (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ) (c₀ : ℝ) :
    InfVol4ShellMomentRatio L S rlo rhi c₀ fun _ => 1 :=
  shellMomentRatio_one L S rlo rhi c₀

example {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ γ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R)
    (hδ : ∀ R, 0 ≤ δ R) (hγ : ∀ R, 0 ≤ γ R) (hηt : Tendsto η atTop (nhds 0))
    (hδt : Tendsto δ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    (hmom : InfVol4ShellMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellLo fun R => Nat.sqrt (Nat.sqrt R)) (ivShellHi fun R => Nat.sqrt (Nat.sqrt R)) c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellHi fun R => Nat.sqrt (Nat.sqrt R)) (ivShellOut fun R => Nat.sqrt (Nat.sqrt R)) δ)
    (hglue : InfVol4EvGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivSparseScaleSet (Nat.sqrt (Nat.sqrt R)))
      (ivShellEv (ivShellLo fun R => Nat.sqrt (Nat.sqrt R))
        (ivShellHi fun R => Nat.sqrt (Nat.sqrt R))) γ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_shellMomentRatio_of_boxMixing_of_glue
    hc₀ hc₁ hη hδ hγ hηt hδt hγt hmom hmix hglue

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent
