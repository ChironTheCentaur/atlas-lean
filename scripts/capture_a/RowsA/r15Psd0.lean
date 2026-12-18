/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.3844-0.4096_a-0.07-0.075.json`: exact elimination of the `Z̃`, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r15psd0 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 0) 6 = true := by
  decide +kernel

theorem r15psd1 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 1) 6 = true := by
  decide +kernel

theorem r15psd2 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 2) 6 = true := by
  decide +kernel

theorem r15psd3 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 3) 6 = true := by
  decide +kernel

theorem r15psd4 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 4) 6 = true := by
  decide +kernel

theorem r15psd5 :
    blockOK (fun k => psdN 24 (ztQ r15E k)) r15E.zt.length (6 * 5) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
