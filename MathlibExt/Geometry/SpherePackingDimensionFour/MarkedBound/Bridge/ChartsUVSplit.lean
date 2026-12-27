/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

@[expose] public section

/-!
# Splitting one strip's sign test into pieces

A deep strip test `chk2 f true P` can need more memory than one declaration should take. These lemmas
assemble it from its two halves (`chk2_x`, `chk2_y`) and turn the assembled test into `stripOK`
(`stripOK_k0`, `stripOK_k1`), so each subtree can be its own `decide +kernel` declaration.
-/

namespace D4Packing.MarkedBridge.UVK

open D4Packing.Scalar

/-- A test that halves in `ξ` passes when both halves pass. -/
theorem chk2_x {f : ℕ} {P : List (List ℤ)} (hl : chk2 f false (hxL P) = true)
    (hr : chk2 f false (hxR P) = true) : chk2 (f + 1) true P = true := by
  simp [chk2, hl, hr]

/-- A test that halves in `η` passes when both halves pass. -/
theorem chk2_y {f : ℕ} {P : List (List ℤ)} (hl : chk2 f true (hyL P) = true)
    (hr : chk2 f true (hyR P) = true) : chk2 (f + 1) false P = true := by
  simp [chk2, hl, hr]

namespace UVRow

variable (r : UVRow)

theorem stripOK_k0 (st : Strip) (h0 : 0 ≤ st.α1) (hk : st.kind = 0)
    (h : chk2 st.f true (r.strip0Poly st) = true) : r.stripOK st = true := by
  simp [stripOK, hk, h, h0]

theorem stripOK_k1 (st : Strip) (h0 : 0 ≤ st.α1) (hw : 0 < r.W2) (hk : st.kind = 1)
    (h : chk2 st.f true (r.strip1Poly st) = true) : r.stripOK st = true := by
  simp [stripOK, hk, h, h0, hw]

end UVRow

end D4Packing.MarkedBridge.UVK
