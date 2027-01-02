/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA27.T000L

/-!
# Proposition 3.7 of Jaswal (2026), `mixed/a_n27_R1.100.json`: triple chart 000: binding of chunk 0
-/

@[expose] public section

set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.Reduction.MixedA27.T000

open PackedBernstein D4Packing.Reduction D4Packing.Reduction.MixedA27

theorem bind0 : bindLoF cfgP x0 300 356 ax0 ax1 ax2 (chunk 600 0 PT) = true := by
  decide +kernel

end D4Packing.Reduction.MixedA27.T000
