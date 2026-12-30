/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactRotInv
public import Mathlib

/-!
# Tests for `Scaling.ContactRotInv`

Axiom audit (standard axioms only), and a case the separated theorem does not cover: the same test in
both slots, whose supports coincide, with a second moment of at least `8` at every scale. So the
rotation statement for equal tests is not `0 = 0`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactRotInv

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_confSum_rot_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_confSum_rot_sub

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_fieldMoment_rot_sub_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_fieldMoment_rot_sub_all

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_fieldMoment_rot_all_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_fieldMoment_rot_all_of_tendsto

/--
info: 'StatMech.Ising.Scaling.Contact.isingMoment_rot_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.isingMoment_rot_all

open Filter Topology StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Contact in
/-- Equal tests: the limit of the second moment is at least `8`, and the rotated test has the same
limit. -/
example {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O)
    (A A' : ℕ) (hA : 2 ≤ A) (f : (Fin 3 → ℝ) → ℝ) (hc : Continuous f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, (∀ i, |y i| ≤ 2) → f y = 1) (hs : SupportedIn (A : ℝ) f)
    (hs' : SupportedIn (A' : ℝ) fun z => f (O.transpose.mulVec z)) {L : ℝ}
    (hL : Tendsto (fun n => fieldMoment 3 (φ n) 2 (fun _ => A) fun _ => f) atTop (𝓝 L)) :
    2 ^ 3 ≤ L ∧ Tendsto (fun n => fieldMoment 3 (φ n) 2 (fun _ => A')
      fun _ z => f (O.transpose.mulVec z)) atTop (𝓝 L) :=
  ⟨limit_second_moment_ge (by norm_num) hφ hA h0 h1 hL,
    tendsto_fieldMoment_rot_all_of_tendsto hφ hO (fun _ => hc) (fun _ => hs) (fun _ => hs') hL⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactRotInv
