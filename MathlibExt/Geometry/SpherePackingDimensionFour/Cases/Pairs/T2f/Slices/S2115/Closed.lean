/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Tab
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T011

/-!
# Slice S2115 (row 1 of Table 4): the certificate, closed

`Assembly.cert` proves `StepCertF` for the slice from the box pieces of the three triple rows
(`Assembly.Open`); these are `T000.piece`, `T001.piece` and `T011.piece`, each from the 63 box charts
of its type.

**`cert`: row 1 of `Cert2624F2`, with no hypotheses.**
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.S2115.Closed

open D4Packing.PackingBounds D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.S2115 D4Packing.Cases

theorem L000_eq : Tab.L000 = rowL tab.ts upT (0, 0, 0) := by decide +kernel

theorem L001_eq : Tab.L001 = rowL tab.ts upT (0, 0, 1) := by decide +kernel

theorem L011_eq : Tab.L011 = rowL tab.ts upT (0, 1, 1) := by decide +kernel

/-- **The three triple rows of the slice**, from the box charts. -/
theorem triples : Assembly.Open where
  t000 := by unfold Assembly.Piece; rw [← L000_eq]; exact T000.piece
  t001 := by unfold Assembly.Piece; rw [← L001_eq]; exact T001.piece
  t011 := by unfold Assembly.Piece; rw [← L011_eq]; exact T011.piece

/-- **Row 1 of `Cert2624F2`**: the certificate of the slice `2.115246 ≤ v ≤ 2.25`, unconditionally. -/
theorem cert : StepCertF cls26 aSl (vSl (9/4 : ℝ)) (dSl PackingBounds.G 0 (9/4 : ℝ)) :=
  Assembly.cert triples

end D4Packing.CasePairs.T2f.S2115.Closed
