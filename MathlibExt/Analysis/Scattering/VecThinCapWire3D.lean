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

## Hypotheses that remain

"No hypotheses" means no named `Prop` pieces. The theorem still asks: `g₁ ∈ C⁴` with the collar
bounds up to `R' > R` and the convexity condition `3 M R' / (2 c₀) < 1` (`hconv`), a smallness of
`∇g₁` relative to `g₁` that is stronger than a strictly convex foliation; the conformal factor
vanishing outside `B_R`; and lens data on `S_R` only for the chords that stay in the shell.

## References

No mathematical novelty is claimed. The theorem is a three-dimensional case of
Stefanov–Uhlmann–Vasy's global lens rigidity in a conformal class under a strictly convex
foliation (2016), here with the foliation by spheres, a convexity condition stronger than theirs,
and only the chords that stay in the shell. Uniqueness of a conformal factor from boundary data goes
back to Mukhometov and to Croke (for simple metrics, with all chords).

* R. G. Mukhometov, *On a problem of reconstructing Riemannian metrics*, Siberian Math. J. 22
  (1981), 420–433.
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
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
with no smallness of `f`. The background still carries the convexity condition `hconv`,
`3 M R' / (2 c₀) < 1`, a smallness of `∇g₁` relative to `g₁`. -/
theorem curvedVectorRigidity : CurvedVectorRigidityStatement :=
  curvedVectorRigidity_of_v2 ChordV2Proof3D.v2

end MathlibExt.Analysis.Scattering.VecThinCapWire3D
