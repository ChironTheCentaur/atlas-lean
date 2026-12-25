/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D

/-! Axiom checks for `AdjacentFaceSwap3D` (AH106a Theorem B, rung B4). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.affineLayer_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.affineLayer_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.pairing_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.pairing_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.isBoxBdryPoint_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.isBoxBdryPoint_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.sepIn_comp_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D.sepIn_comp_swap01
