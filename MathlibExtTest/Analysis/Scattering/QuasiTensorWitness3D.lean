/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorWitness3D

/-!
# Tests for the non-vacuity witness of the tensor line

Axiom guard for `exists_ne_neumannCloseT`.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_ne_neumannCloseT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_neumannCloseT
