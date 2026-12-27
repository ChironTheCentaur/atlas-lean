/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointPatchReduction3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D

/-! # Disjoint patches: magnetic patch stability (3D, possibly unbounded potentials)

`UnboundedMagPatchStabV2` holds: Theorem A (`unboundedMagStabThmA`) through the known-collar reduction
`patchStabV2_of_thmA`. The statement assumes the Dirichlet problem is uniformly solvable over the class with
bound `K` (`DirichletSolvLe`); solvability is assumed, not proved. -/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.DisjointPatchStability3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-- Disjoint-patch stability for the magnetic Schrödinger problem in 3D. -/
theorem unboundedMagPatchStabV2 : UnboundedMagPatchStabV2 :=
  DisjointPatchReduction3D.patchStabV2_of_thmA UnboundedMagneticThmA3D.unboundedMagStabThmA

end MathlibExt.Analysis.Scattering.DisjointPatchStability3D
