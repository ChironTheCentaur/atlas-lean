/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Disc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_9Cert

/-!
# Ladder file `pairs/22-9`: the discount conditions

The named input `Cert.Disc` of the discount file `22-9`, from one `decide +kernel` of `LDisc.discOK` on the
file's own discount table (`tabM.mode`) and `ū`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.F22_9.DiscP

/-- **The discount conditions of `22-9`.** -/
theorem disc : Cert.Disc :=
  LDisc.discountOK_of Cert.sys ubar Cert.hh tabM _ rfl (by decide +kernel)

end D4Packing.CasePairs.Ladder.F22_9.DiscP
