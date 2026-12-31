/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
public import MathlibExt.Analysis.Scattering.VecThinCapAmp3D
public import MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D
public import MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D
public import MathlibExt.Analysis.Scattering.VecThinCapTransfer3D
public import MathlibExt.Analysis.Scattering.ThinCapA2Proof3D
public import MathlibExt.Analysis.Scattering.ThinCapChart3D
public import MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
public import MathlibExt.Analysis.Scattering.ChordV2Proof3D

/-!
# Wiring the curved vector thin-cap line (`BR-13c-WIRE`)

Every piece of `curvedVectorRigidity_of_pieces` is proved. `curvedVectorRigidity` is the
unconditional theorem; `curvedVectorRigidity_of_v2` keeps the form that names `V2` (the hybrid form
is the two-sheet kernel form). `curvedVectorRigidity_of_v2` plugs in the proofs `v1c`, `v4`, `v5`,
`v7`, `a2`, `a4`, `a5_chart`, `a5_geodesic` and the bound of `normL`, and `v2` closes it.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.VecThinCapWire3D

open MathlibExt.Analysis.Scattering

open MathlibExt.Analysis.Scattering.VecThinCapAssembly3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-- The bound of `normL`, from `VecThinCapNormLBound3D`. -/
theorem normL_bound : NormLBoundStatement :=
  MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_bound_statement

/-- **Conformal rigidity of the outer shell on a curved background, from `V2` alone.** -/
theorem curvedVectorRigidity_of_v2 (h2 : V2Statement) : CurvedVectorRigidityStatement :=
  curvedVectorRigidity_of_pieces VecThinCapAmp3D.v1c h2 VecThinCapCoercivity3D.v4
    VecThinCapTransfer3D.v5 VecThinCapRigidityExit3D.v7 ThinCapA2Proof3D.a2
    ThinCapDifferenceKernel3D.a4 ThinCapChart3D.a5_chart ThinCapChart3D.a5_geodesic normL_bound

/-- **Conformal rigidity of the outer shell on a curved background**, with every piece proved
(`V2` from `ChordV2Proof3D`). Nonlinear: the same lens data on `S_R` force `f = 0` on the shell,
with no smallness of `f`. -/
theorem curvedVectorRigidity : CurvedVectorRigidityStatement :=
  curvedVectorRigidity_of_v2 ChordV2Proof3D.v2

end MathlibExt.Analysis.Scattering.VecThinCapWire3D
