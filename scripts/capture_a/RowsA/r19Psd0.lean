/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json`: exact elimination of the `Z̃`, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r19psd0 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 0) 6 = true := by
  decide +kernel

theorem r19psd1 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 1) 6 = true := by
  decide +kernel

theorem r19psd2 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 2) 6 = true := by
  decide +kernel

theorem r19psd3 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 3) 6 = true := by
  decide +kernel

theorem r19psd4 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 4) 6 = true := by
  decide +kernel

theorem r19psd5 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 5) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
