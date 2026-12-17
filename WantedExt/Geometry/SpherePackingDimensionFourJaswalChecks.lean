/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import WantedExt.Geometry.SpherePackingDimensionFourJaswal
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri9Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri10Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri11Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineRowsProof
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.ExclChecksProof

/-!
# Sphere packing in dimension four (Jaswal 2026): the discharged certificate checks

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026),
doi:10.5281/zenodo.25255648; Lean package doi:10.5281/zenodo.25255650, `HYPOTHESES.md`.

`SpherePackingDimensionFourJaswal` states the hypotheses of the package's main theorems as
`JaswalHypotheses C`: 34 certificate checks and two Tammes values. Five of the checks are proved
in `MathlibExt`, from the package's own definitions restated token for token, by kernel-checked
certificates generated from the deposit:

| field | check | proof |
|---|---|---|
| `tri9` | `D4Packing.Bridge.TriM9Check` | `D4Packing.Bridge.Tri9Cert.triM9Check` |
| `tri10` | `D4Packing.Bridge.TriM10Check` | `D4Packing.Bridge.Tri10Cert.triM10Check` |
| `tri11` | `D4Packing.Bridge.TriM11Check` | `D4Packing.Bridge.Tri11Cert.triM11Check` |
| `lines` | `D4Packing.Bridge.LineRowsCheck` | `D4Packing.Bridge.lineRowsCheck` |
| `exclusions` | `D4Packing.Bridge.ExclChecks` | `D4Packing.Bridge.exclChecks` |

This file wires them in: `jaswalHypotheses_iff_open` shows that `JaswalHypotheses C` is exactly
`JaswalOpen C`, the 31 fields still open (the 25 propositions of `C`, the four restated reduction
checks and the two Tammes values), and `jaswalCapstone_iff` restates the conditional capstone
with `JaswalOpen C` as its hypothesis. Nothing here proves an open field.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks

open WantedExt.Geometry.SpherePackingDimensionFourJaswal

/-- **`HYPOTHESES.md` row `tri9`, discharged.** The grid test of (D.3) for `m = 9`. -/
theorem tri9 : D4Packing.Bridge.TriM9Check := D4Packing.Bridge.Tri9Cert.triM9Check

/-- **`HYPOTHESES.md` row `tri10`, discharged.** The grid test of (D.3) for `m = 10`. -/
theorem tri10 : D4Packing.Bridge.TriM10Check := D4Packing.Bridge.Tri10Cert.triM10Check

/-- **`HYPOTHESES.md` row `tri11`, discharged.** The grid test of (D.3) for `m = 11`. -/
theorem tri11 : D4Packing.Bridge.TriM11Check := D4Packing.Bridge.Tri11Cert.triM11Check

/-- **`HYPOTHESES.md` row `lines`, discharged.** The line-table rows of Section D.6. -/
theorem lines : D4Packing.Bridge.LineRowsCheck := D4Packing.Bridge.lineRowsCheck

/-- **`HYPOTHESES.md` row `exclusions`, discharged.** The six gaps by exclusion at `R² = 3/4`. -/
theorem exclusions : D4Packing.Bridge.ExclChecks := D4Packing.Bridge.exclChecks

/-- The open fields and the five discharged checks give the hypotheses of the package. -/
theorem jaswalHypotheses_of_open {C : JaswalCheckProps} (h : JaswalOpen C) :
    JaswalHypotheses C :=
  { h with tri9 := tri9, tri10 := tri10, tri11 := tri11, lines := lines,
    exclusions := exclusions }

/-- The hypotheses of the package give its open fields (forgetting the five discharged checks). -/
theorem jaswalOpen_of_hypotheses {C : JaswalCheckProps} (h : JaswalHypotheses C) :
    JaswalOpen C :=
  { h with }

/-- **The wiring.** The hypotheses of the package's main theorems are exactly the fields still
open in ATLAS: the five discharged checks drop out. -/
theorem jaswalHypotheses_iff_open (C : JaswalCheckProps) :
    JaswalHypotheses C ↔ JaswalOpen C :=
  ⟨jaswalOpen_of_hypotheses, jaswalHypotheses_of_open⟩

/-- **The conditional capstone with the discharged checks removed.** `JaswalCapstone C` holds iff
the 31 open fields imply Theorems 1.1 and 1.2. -/
theorem jaswalCapstone_iff (C : JaswalCheckProps) :
    JaswalCapstone C ↔ (JaswalOpen C → Theorem11 ∧ Theorem12) :=
  ⟨fun h o => h (jaswalHypotheses_of_open o), fun h o => h (jaswalOpen_of_hypotheses o)⟩

end WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks
