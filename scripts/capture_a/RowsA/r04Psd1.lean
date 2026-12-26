/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Enc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastSide

/-! Class A row `low_t-0.36-0.4096_a-0.05-0.06.json`: exact elimination of the `Z̃`, part 1. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

open FastEng

theorem r04psd6 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 6) 6 = true := by
  decide +kernel

theorem r04psd7 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 7) 6 = true := by
  decide +kernel

theorem r04psd8 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 8) 6 = true := by
  decide +kernel

theorem r04psd9 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 9) 6 = true := by
  decide +kernel

theorem r04psd10 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 10) 6 = true := by
  decide +kernel

theorem r04psd11 :
    blockOK (fun k => psdN 24 (ztQ r04E k)) r04E.zt.length (6 * 11) 6 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
