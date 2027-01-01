/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.PoleCharts

/-!
# Guards: `chartFExOKP` at the pole vertex of `ball_2.06.json`

Class `1` of the file has `ū = 0`. On type `0,0,1` the vertex `2` is a pole vertex: the FastFEx
side condition accepts a chart only when that mark is fixed at `0` (`some false`), and refuses the
charts that put it at `ū` (`some true`) or leave it free (`none`), whose pieces would use the
weight `1 − u/ū` as if `ū ≠ 0`. A type `0,0,0` chart (no pole vertex) is unaffected.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.Triples.B2_06F.PoleGuards

open D4Packing.CasePairs.T2a.FExBridge

theorem pole_some_false_ok :
    chartFExOKP Tab.P Tab.fastTab Tab.t001 Tab.L001 ![none, some false, some false] {0} = true := by
  decide +kernel

theorem pole_some_true_refused :
    chartFExOKP Tab.P Tab.fastTab Tab.t001 Tab.L001 ![none, some false, some true] {0} = false := by
  decide +kernel

theorem pole_free_refused :
    chartFExOKP Tab.P Tab.fastTab Tab.t001 Tab.L001 ![none, some false, none] {0, 1} = false := by
  decide +kernel

theorem nonpole_ok :
    chartFExOKP Tab.P Tab.fastTab Tab.t000 Tab.L000 ![none, some false, some true] {0} = true := by
  decide +kernel

end D4Packing.CasePairs.T2d.Triples.B2_06F.PoleGuards
