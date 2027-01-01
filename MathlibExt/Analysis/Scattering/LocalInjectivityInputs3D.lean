/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalInjectivityWired3D
public import MathlibExt.Analysis.Scattering.ClosedRangePotClass3D
public import MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

/-!
# The 5d headline with input 2 discharged and input 5 in per-box form

* `localInjectivity_four`: `LocalInjectivity K Nt` from inputs 1, 3, 4, 5;
  input 2 (`ClosedRangePot K`) is `ClosedRangePotClass3D.closedRangePot K`, for every class.
* `localInjectivity_of_boxes`: the same with input 5 as `HZeroBoxes` (per-box H-zero plus overlap).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

variable {K : ChartClass} {Nt : NormalOps K} {Bx : BoxSystem K}

/-- **The 5d headline from four inputs**: input 2 holds for every class. -/
theorem localInjectivity_four (hCoV : NormalKernelCoV K Nt) (hStar : StarSolBound K Bx Nt)
    (hNUB : NormalUpperBound K Bx Nt) (hHZ : HZero K Bx) : LocalInjectivity K Nt :=
  LocalInjectivityWired3D.localInjectivity_five hCoV (ClosedRangePotClass3D.closedRangePot K)
    hStar hNUB hHZ

/-- **The 5d headline with input 5 in per-box form.** -/
theorem localInjectivity_of_boxes (hCoV : NormalKernelCoV K Nt) (hStar : StarSolBound K Bx Nt)
    (hNUB : NormalUpperBound K Bx Nt) (hHZB : HZeroBoxes K Bx) : LocalInjectivity K Nt :=
  localInjectivity_four hCoV hStar hNUB (hZero_of_boxes hHZB)

end MathlibExt.Analysis.Scattering.LocalInjectivityInputs3D
