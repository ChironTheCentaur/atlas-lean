/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json`: exact elimination of the `Z̃`, part 1. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r19psd6 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 6) 6 = true := by
  decide +kernel

theorem r19psd7 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 7) 6 = true := by
  decide +kernel

theorem r19psd8 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 8) 6 = true := by
  decide +kernel

theorem r19psd9 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 9) 6 = true := by
  decide +kernel

theorem r19psd10 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 10) 6 = true := by
  decide +kernel

theorem r19psd11 :
    blockOK (fun k => psdN 24 (ztQ r19E k)) r19E.zt.length (6 * 11) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
