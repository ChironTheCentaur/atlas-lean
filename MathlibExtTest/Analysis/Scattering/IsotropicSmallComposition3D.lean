/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D

/-!
# Axiom Verification for `IsotropicSmallComposition3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.exists_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.exists_small

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.of_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_eq_sum

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_apply_eq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.of_deriv

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.Small.sum

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.norm_vecOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.norm_vecOf_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.exists_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_vecOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.fderiv_vecOf

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.small_comp_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallComposition3D.small_comp_sub
