/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapLaunchAC3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapLaunchAC3D`
-/

namespace MathlibExtTest.CapLaunchAC3D

open MathlibExt.Analysis.Scattering.CapLaunchAC3D

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.ae_curve_null_of_qi'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_curve_null_of_qi

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.ae_curve_null'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_curve_null

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.preimage_null_of_isInvPair'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preimage_null_of_isInvPair

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.curveMeasure_le_μ'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curveMeasure_le_μ

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.ae_integral_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_integral_congr

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.GeoLaunchFamily.ae_null'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GeoLaunchFamily.ae_null

/--
info: 'MathlibExt.Analysis.Scattering.CapLaunchAC3D.GeoLaunchFamily.ae_integral_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GeoLaunchFamily.ae_integral_congr

end MathlibExtTest.CapLaunchAC3D
