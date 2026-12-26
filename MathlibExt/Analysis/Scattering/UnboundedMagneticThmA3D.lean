/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Cutoffs3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D

/-!
# Theorem A, final join (no hypotheses)

`UnboundedMagStabThmA` (statement: `UnboundedMagneticStability3D`, MS0) from the cutoffs
(`UnboundedMagneticA24Cutoffs3D.exists_thmA_cutoffs`) and piece (f)
(`UnboundedMagneticFHQ3D.hq_holds`, the frozen `F_HQ_FREEZE` statement).

Theorem A is **possibly new**; it is not called proved before the independent review of this head.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D

/-- The input of the join is the frozen (f) theorem as proved by piece (f). -/
theorem hqTheoremR_holds : UnboundedMagneticA24Cutoffs3D.HQTheoremR := by
  exact UnboundedMagneticFHQ3D.hq_holds

/-- **Theorem A** (unbounded real magnetic Calderón stability in 3D, Haberman class), with no
hypotheses. -/
theorem unboundedMagStabThmA : UnboundedMagStabThmA := by
  exact UnboundedMagneticA24Cutoffs3D.unboundedMagStabThmA_of_HQ hqTheoremR_holds

end MathlibExt.Analysis.Scattering.UnboundedMagneticThmA3D
