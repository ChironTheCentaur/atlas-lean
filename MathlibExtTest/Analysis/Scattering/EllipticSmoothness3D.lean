/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.EllipticSmoothness3D

/-!
# Axiom Verification for `EllipticSmoothness3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_dd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_dd

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.dd_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.dd_mul

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.dd_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.dd_add

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.tsupport_dd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.tsupport_dd

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.hat_dd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.hat_dd

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.norm_ew_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.norm_ew_real

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.decays_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.decays_zero

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.Decays.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.Decays.step

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_of_decays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_of_decays

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.laplace_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.laplace_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.decay_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.decay_all

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_cutoff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.contDiff_cutoff_mul

/-- info: 'MathlibExt.Analysis.Scattering.EllipticSmoothness3D.exists_smooth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.EllipticSmoothness3D.exists_smooth_eq
