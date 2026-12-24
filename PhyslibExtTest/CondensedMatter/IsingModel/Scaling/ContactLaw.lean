/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLaw
public import Mathlib

/-!
# Tests for `Scaling.ContactLaw`

Axiom audit (standard axioms only), and the law statement with the rotated family supplied: for every
family of box-supported tests and every sequence of scales tending to infinity there is a further
subsequence on which the fields of the tests and of the rotated tests converge to one law.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLaw

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_charFn_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_charFn_sub

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_charFn_rot_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_charFn_rot_sub

/--
info: 'StatMech.Ising.Scaling.Contact.tendsto_latticeLaw_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.tendsto_latticeLaw_rot

/--
info: 'StatMech.Ising.Scaling.Contact.isingLaw_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.isingLaw_rot

/--
info: 'StatMech.Ising.Scaling.Contact.exists_rotFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.exists_rotFamily

/--
info: 'StatMech.Ising.Scaling.Contact.isingLaw_second_moment_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Contact.isingLaw_second_moment_ge

open MeasureTheory Filter Topology StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact in
/-- The hypotheses of the law theorem can be met along every sequence of scales. -/
example {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O)
    (T : TestFamily 3) (hs : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) :
    ∃ T' : TestFamily 3, (∀ j, T'.f j = fun z => T.f j (O.transpose.mulVec z)) ∧
      ∃ (μ : ProbabilityMeasure (ℕ → ℝ)) (θ : ℕ → ℕ), StrictMono θ ∧
        Tendsto (fun n => latticeLaw T (φ (θ n))) atTop (𝓝 μ) ∧
        Tendsto (fun n => latticeLaw T' (φ (θ n))) atTop (𝓝 μ) := by
  obtain ⟨T', hT, hs'⟩ := exists_rotFamily hO T hs
  obtain ⟨μ, θ, hθ, hμ⟩ := exists_subseq_latticeLaw (by norm_num) T hφ
  exact ⟨T', hT, μ, θ, hθ, hμ, tendsto_latticeLaw_rot hO hT hs hs' (hφ.comp hθ.tendsto_atTop) hμ⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContactLaw
