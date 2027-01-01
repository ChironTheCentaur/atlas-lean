/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamStep6ii3D

/-! Axiom guards for `TrueFamStep6ii3D`: at every height `η ∈ (0, 1/40]`, a smooth compactly
supported field in `M ∩ region` whose ray transform along a kept launch of a true family is not
zero. -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamStep6ii3D

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.TrueFamStep6ii3D
open scoped ContDiff

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamStep6ii3D.rayI_fbump_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayI_fbump_ne

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamStep6ii3D.step6ii_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step6ii_all

/-- The statement, at every height `η ≤ 1/40` of the headline's chart. -/
example : ∀ η (hη : η ∈ Set.Ioc 0 K₁.ηbar), η ≤ 1 / 40 →
    ∃ fam : ScatTensorDefs3D.CurveFamily (chart₁ η hη).ch, TrueFam K₁' fam ∧
      ∃ f : ScatTensorDefs3D.E3 → ScatTensorDefs3D.Sym6, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        Function.support f ⊆ (chart₁ η hη).M ∩ (chart₁ η hη).ch.region ∧
        ∃ z lam θ, K₁'.χ lam ≠ 0 ∧ rayI fam f z lam θ ≠ 0 :=
  step6ii_all

end MathlibExtTest.Analysis.Scattering.TrueFamStep6ii3D
