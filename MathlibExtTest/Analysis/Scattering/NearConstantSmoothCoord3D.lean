/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D

/-!
# Axiom Verification for `NearConstantSmoothCoord3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.integrable_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.integrable_of_ball

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.hat_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.hat_two_pi

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.ae_eq_fourier_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.ae_eq_fourier_hat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.exists_smooth_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D.exists_smooth_rep
