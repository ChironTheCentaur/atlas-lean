/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.36-0.4096_a-0.09-0.1.json`: exact elimination of the `Z̃`, part 1. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r09psd6 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 6) 6 = true := by
  decide +kernel

theorem r09psd7 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 7) 6 = true := by
  decide +kernel

theorem r09psd8 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 8) 6 = true := by
  decide +kernel

theorem r09psd9 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 9) 6 = true := by
  decide +kernel

theorem r09psd10 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 10) 6 = true := by
  decide +kernel

theorem r09psd11 :
    blockOK (fun k => psdN 24 (ztQ r09E k)) r09E.zt.length (6 * 11) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
