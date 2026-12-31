/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttA3
public import MathlibExt.Analysis.Scattering.ThinCapWRatio3D
public import MathlibExt.Analysis.Scattering.ThinCapA2Proof3D

/-!
# `WA3`, unconditional (`BR-13n`)

`wa3_proved : WA3Statement`: `wa3` with #1624's proved `A2` (`ThinCapA2Proof3D.a2`) and the
proved amplitude bounds of the launch-normalised weight (`ThinCapWRatio3D.wRatio_bounds`, #1664).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- **`WA3`, unconditional.** On small caps the weighted cap form is the two-sheet kernel form,
with entrywise amplitudes that have `A4`'s bounds and diagonal value `δᵢⱼ`. -/
theorem wa3_proved : WA3Statement :=
  ThinCapAttA3.wa3 ThinCapA2Proof3D.a2 ThinCapWRatio3D.wRatio_bounds

end MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D
