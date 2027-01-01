/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.NormalOpAdjoint3D
public import MathlibExt.Analysis.Scattering.NormalOpPsiCut3D

/-!
# `kernelCoVAE` for `Nt = ntAdj` (the `GlobalTensorRigidity3D` wrapper)

`NormalOpAdjoint3D.normalKernelCoVAE_ntAdj_body` is the body of `NormalKernelCoVAE`; this file only
binds it to the definition, so that `TensorRigidityInputs.kernelCoVAE` can be filled by
`fun m _ => normalKernelCoVAE_ntAdj (Kof m)` once `Nt m := ntAdj (Kof m)`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D

open MathlibExt.Analysis.Scattering.NormalOpAdjoint3D

/-- **Row kernelCoVAE** for `Nt = ntAdj K`, every class. -/
theorem normalKernelCoVAE_ntAdj (K : LocalInjectivity3D.ChartClass) :
    GlobalTensorRigidity3D.NormalKernelCoVAE K (ntAdj K) :=
  normalKernelCoVAE_ntAdj_body K

/-- Its 5d form. -/
theorem normalKernelCoV_ntAdj (K : LocalInjectivity3D.ChartClass) :
    LocalInjectivity3D.NormalKernelCoV K (ntAdj K) :=
  (normalKernelCoVAE_ntAdj K).toCoV

/-- **Row kernelCoVAE for the ruled Nt** (RULING_1805_NT_SECOND (c)): the ψ-cut operator, for any
weight family supported in `{K.χ ≠ 0}`. -/
theorem normalKernelCoVAE_ntPsi (K : LocalInjectivity3D.ChartClass)
    {Wt : LocalInjectivity3D.ChartAt K → ℝ → ScatTensorDefs3D.E3 → ℝ → ℝ → ℝ}
    (hW : ∀ c F z l θ, Wt c F z l θ ≠ 0 → K.χ l ≠ 0) :
    GlobalTensorRigidity3D.NormalKernelCoVAE K (NormalOpPsiCut3D.ntPsi K Wt) :=
  NormalOpPsiCut3D.normalKernelCoVAE_ntPsi_body K hW

end MathlibExt.Analysis.Scattering.NormalOpAdjointWired3D
