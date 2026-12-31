/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Tab
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T001
import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T011

/-!
# Slice S2250 (`slice_2.25-2.275`, row 2 of Table 4): the whole certificate

`Assembly.cert` proves `BentCertF2` for the slice from the three triple rows (`Assembly.Open`). The
slice has no bends (`γ = 0`) and no inner floor (`ℓ₀ = 0`), so each triple row follows from its
single box piece (`T000.piece`, `T001.piece`, `T011.piece`, from the 63 box charts of the type).

**`cert`: row 2 of `Cert2624F2`, with no hypotheses.**
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.S2250.Closed

open D4Packing.PackingBounds D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.S2250 D4Packing.Cases

/-- The slice has no bends. -/
theorem flat (r s : Fin 2) : S2250.G r s = 0 := by fin_cases r <;> fin_cases s <;> rfl

theorem L000_eq : Tab.L000 = rowL tab.ts upT (0, 0, 0) := by decide +kernel

theorem L001_eq : Tab.L001 = rowL tab.ts upT (0, 0, 1) := by decide +kernel

theorem L011_eq : Tab.L011 = rowL tab.ts upT (0, 1, 1) := by decide +kernel

/-- **The three triple rows of the slice**, from the box pieces. -/
theorem triples : Assembly.Open where
  t000 := by
    rw [← L000_eq]
    exact sweep_of_box (flat 0 0) (flat 0 0) (flat 0 0) T000.piece
  t001 := by
    rw [← L001_eq]
    exact sweep_of_box (flat 0 0) (flat 0 1) (flat 0 1) T001.piece
  t011 := by
    rw [← L011_eq]
    exact sweep_of_box (flat 0 1) (flat 0 1) (flat 1 1) T011.piece

/-- **Row 2 of `Cert2624F2`**: the certificate of the slice `2.25 ≤ v ≤ 2.275`, unconditionally. -/
theorem cert :
    BentCertF2 aSl (vSl (91/40 : ℝ)) (dSl PackingBounds.G 0 (91/40 : ℝ)) 0
      (224081/1000000 : ℝ) :=
  Assembly.cert triples

end D4Packing.CasePairs.T2f.S2250.Closed
