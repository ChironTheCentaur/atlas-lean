/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.4624-0.49_a-0.16-0.2.json`: exact elimination of the `Z̃`, part 1. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r46psd6 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 6) 6 = true := by
  decide +kernel

theorem r46psd7 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 7) 6 = true := by
  decide +kernel

theorem r46psd8 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 8) 6 = true := by
  decide +kernel

theorem r46psd9 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 9) 6 = true := by
  decide +kernel

theorem r46psd10 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 10) 6 = true := by
  decide +kernel

theorem r46psd11 :
    blockOK (fun k => psdN 24 (ztQ r46E k)) r46E.zt.length (6 * 11) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
