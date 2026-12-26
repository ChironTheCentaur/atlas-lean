/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3MaxwellTheoremT3D
public import MathlibExt.Analysis.Scattering.Chi3R4Core3D

/-!
# Theorem T (χ⁽³⁾ Maxwell stability), with no hypotheses

`Chi3StabThmT` (statement: `Chi3MaxwellStability3D`) from the assembly
`chi3Stab_of_T2 : lemmaT2Stmt → Chi3StabThmT` and Lemma T₂, `Chi3R4Core.lemmaT2 : lemmaT2Stmt`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.Chi3TheoremT3D

/-- **Theorem T** (stability of the χ⁽³⁾ tensor from the Maxwell data), with no hypotheses. -/
theorem chi3StabThmT : MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D.Chi3StabThmT :=
  MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.chi3Stab_of_T2
    MathlibExt.Analysis.Scattering.Chi3R4Core.lemmaT2

end MathlibExt.Analysis.Scattering.Chi3TheoremT3D
