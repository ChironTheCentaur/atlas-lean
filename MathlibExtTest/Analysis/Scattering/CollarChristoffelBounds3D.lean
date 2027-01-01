/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D

/-! Axiom guards for `CollarChristoffelBounds3D`. -/

namespace MathlibExtTest.Analysis.Scattering.CollarChristoffelBounds3D

open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.fderiv_inv_gmat' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_inv_gmat

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.abs_fderiv_chr_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_fderiv_chr_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.norm_fderiv_chr_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_chr_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.abs_fderiv_dg_pull_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_fderiv_dg_pull_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.fderiv3_Ψ_O' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv3_Ψ_O

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.exists_D3' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_D3

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.norm_fderiv_chr_pull_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_chr_pull_le

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.exists_X1_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_X1_class

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.chr_bounds_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_bounds_class

/--
info: 'MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D.chr_bounds_class_at' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_bounds_class_at

end MathlibExtTest.Analysis.Scattering.CollarChristoffelBounds3D
