/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.SliceFields
public import MathlibExt.Geometry.JaswalSlices.FileText

/-!
# Names of certificate entries, read off their characters

Jaswal's checker finds the entries of a certificate by name: the free integers `idg_j`, `b_t`,
`wrow` and `id4_i_j_k`, the latter parsed by `id4Tup`. The kernel does not evaluate the string
functions involved inside a module, so here the answers are derived from the characters of the
names: `id4Tup_eq_some` and `id4Tup_eq_none` for `id4Tup`, and `freeZ_of_idx` for a lookup in the
free list (as `block_of_idx` for the blocks).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices

open D4Packing.Capture.Files

/-- A name `id4_i_j_k`, given by its characters, parses to `(i, j, k)`. -/
theorem id4Tup_eq_some {nm : String} {i j k : ℕ}
    (h : nm.toList = "id4_".toList ++ ((String.singleton '_').intercalate
      [toString i, toString j, toString k]).toList) :
    id4Tup nm = some (i, j, k) := by
  unfold id4Tup
  have hs : nm.startsWith "id4_" = true :=
    String.startsWith_string_iff.mpr (by rw [h]; exact List.prefix_append _ _)
  simp only [hs, ↓reduceIte]
  have hd : (nm.drop 4).toString = (String.singleton '_').intercalate
      [toString i, toString j, toString k] := by
    rw [String.Slice.toString_eq, ← String.toList_inj, String.toList_copy_drop, h]
    simp
  have hu : ("_" : String) = String.singleton '_' := by decide
  rw [hd, hu, String.splitOn_intercalate_single '_' (by simp)]
  · simp
  · intro t ht h'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simpa using String.mem_toString_nat h'

/-- A name that does not start with `id4_` does not parse. -/
theorem id4Tup_eq_none {nm : String} (h : ¬ "id4_".toList <+: nm.toList) :
    id4Tup nm = none := by
  unfold id4Tup
  have hs : nm.startsWith "id4_" = false := String.startsWith_string_eq_false_iff.mpr h
  simp only [hs, Bool.false_eq_true, ↓reduceIte]

/-- A free integer of a certificate by its index in the file (as `block_of_idx`). -/
theorem freeZ_of_idx {c : Cert} {nm x : String} (s : String) {i : ℕ} {z : ℤ}
    (hn : nm.toList = s.toList) (hi : c.free.findIdx (fun b => b.1.toList == s.toList) = i)
    (hx : c.free[i]? = some (x, z)) : c.freeZ nm = z := by
  rw [← hn] at hi
  have hp : (fun b : String × ℤ => decide (b.1 = nm)) = fun b => b.1.toList == nm.toList := by
    funext b
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, String.toList_inj]
  unfold Cert.freeZ
  rw [hp, List.find?_eq_getElem?_findIdx, hi, hx]
  rfl

end MathlibExt.Geometry.JaswalSlices
