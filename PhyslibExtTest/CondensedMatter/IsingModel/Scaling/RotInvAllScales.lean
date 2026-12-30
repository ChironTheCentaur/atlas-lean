/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvAllScales
public import Mathlib

/-!
# Tests for `Scaling.RotInvAllScales`

Axiom audit of 3 declarations (standard axioms only), and two consequences: any two limits, one for
the tests and one for the rotated tests along the same scales, agree; and moment scales exist inside
the powers of two, so the parameter `MomentScales 3` is not tied to one choice of scales.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvAllScales

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tendsto_fieldMoment_rot_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.tendsto_fieldMoment_rot_sub

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tendsto_fieldMoment_rot_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.tendsto_fieldMoment_rot_of_tendsto

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.frequently_fieldMoment_separated_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.frequently_fieldMoment_separated_ge

open Filter Topology StatMech.Ising.Scaling.Transfer in
/-- Two limits along the same scales, of the tests and of the rotated tests, agree. -/
example {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (k : ℕ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : IsOrth O) (A A' : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i)
    (t : Fin k → (Fin 3 → ℝ) → ℝ) (hc : ∀ i, Continuous (t i))
    (hs : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y')
    (h1 : ∀ i, SupportedIn (A i : ℝ) (t i))
    (h2 : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) {L L' : ℝ}
    (hL : Tendsto (fun n => fieldMoment 3 (φ n) k A t) atTop (𝓝 L))
    (hL' : Tendsto (fun n => fieldMoment 3 (φ n) k A' fun i z => t i (O.transpose.mulVec z))
      atTop (𝓝 L')) : L' = L :=
  tendsto_nhds_unique hL' (StatMech.Ising.Scaling.Law.TwoSep.tendsto_fieldMoment_rot_of_tendsto
    hφ hO hA hA' hc hs h1 h2 hL)

open Filter StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer in
/-- There are moment scales all of which are powers of two. -/
example : ∃ s : MomentScales 3, ∀ n, ∃ m, s.scale n = 2 ^ m := by
  obtain ⟨s, θ, -, h⟩ := exists_momentScales_comp (d := 3) (by norm_num)
    (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num))
  exact ⟨s, fun n => ⟨θ n, h n⟩⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RotInvAllScales
