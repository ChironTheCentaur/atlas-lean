/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovFarFieldDiagonal3D

open MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D.farFieldSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldSum_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D.norm_farFieldSum_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldSum_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D.tendsto_rate_add_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_rate_add_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D.tendsto_farFieldSum_of_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farFieldSum_of_approx

/--
info: 'MathlibExt.Analysis.Scattering.NovikovFarFieldDiagonal3D.exists_contrastDependent_farFieldSums_tendsto_fourier_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_contrastDependent_farFieldSums_tendsto_fourier_3D

end MathlibExtTest.Analysis.Scattering.NovikovFarFieldDiagonal3D
