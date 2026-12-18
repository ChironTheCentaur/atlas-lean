/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.4096-0.4356_a-0.05-0.06.json`: exact elimination of the `Z̃`, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r16psd0 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 0) 6 = true := by
  decide +kernel

theorem r16psd1 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 1) 6 = true := by
  decide +kernel

theorem r16psd2 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 2) 6 = true := by
  decide +kernel

theorem r16psd3 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 3) 6 = true := by
  decide +kernel

theorem r16psd4 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 4) 6 = true := by
  decide +kernel

theorem r16psd5 :
    blockOK (fun k => psdN 24 (ztQ r16E k)) r16E.zt.length (6 * 5) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
