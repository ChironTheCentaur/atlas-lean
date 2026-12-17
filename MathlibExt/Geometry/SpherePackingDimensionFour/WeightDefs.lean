/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The weights `G` and `K₁` (Jaswal 2026): definitions

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026), doi:10.5281/zenodo.25255648,
(1.1); Lean package doi:10.5281/zenodo.25255650, file `D4Packing/Basic/Weight.lean`.

Washburn's weight `G` and the weight `K₁` of (1.1), restated token for token: only these two
definitions, so that the certificate checks that use them (`…/Reduction/CheckDefs.lean`) and a
port of the rest of `D4Packing/Basic/Weight.lean` (Lemma 2.1, `δ₀`, `ζ`) can share one copy.

Changes from the package: the file imports `Mathlib.Basic.Real.Basic` instead of `Mathlib`.

NOTICE: Copyright (c) 2026 Manvir Jaswal, Apache License 2.0. Docstrings are the package's.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.PackingBounds

open Real Set

/-- Washburn's weight `G(s) = ((2.64 - s)₊/0.64)²`. -/
noncomputable def G (s : ℝ) : ℝ := (max (2.64 - s) 0 / 0.64) ^ 2

/-- The weight `K₁` of (1.1), with `δ = s - 2`; the decimals are exact. -/
noncomputable def K1 (s : ℝ) : ℝ :=
  max 0 (G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2)
    - (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2))

end D4Packing.PackingBounds
