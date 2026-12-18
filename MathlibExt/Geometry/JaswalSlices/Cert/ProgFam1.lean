/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The data below are read from `data/slices/programme.txt` of M. Jaswal, "The sphere packing
problem in dimension 4" (2026), certificate and Lean packages, doi:10.5281/zenodo.25255650,
copyright (c) 2026 Manvir Jaswal, released under the Apache License 2.0.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Cert.ProgFile
public import MathlibExt.Geometry.JaswalSlices.Kron.Eps1

/-!
# The multiplier of family `1` of `programme.txt`

The decoded program file has one multiplier of family `1` (`fam1_eq`), named `sos1`
(`mult1_name`), and its weights and vectors are constants (`famConst1`). So `r1P` is a constant
for every certificate read with this program (`Kron.l1_r1P`).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.ProgText

open D4Packing.Capture.Files MathlibExt.Geometry.JaswalSlices.Kron

/-- The multiplier of family `1` of the decoded program file. -/
noncomputable def mult1 : Mult := (progRaw.toProg.mults.filter (·.fam = 1)).headD ⟨"", 0, []⟩

theorem fam1_length : (progRaw.toProg.mults.filter (·.fam = 1)).length = 1 := by
  decide +kernel

/-- The decoded program file has exactly one multiplier of family `1`. -/
theorem fam1_eq : progRaw.toProg.mults.filter (·.fam = 1) = [mult1] := by
  have h := fam1_length
  unfold mult1
  revert h
  generalize progRaw.toProg.mults.filter (·.fam = 1) = l
  intro h
  match l, h with
  | [_], _ => rfl

/-- Its name is `sos1`. -/
theorem mult1_name : mult1.name.toList = "sos1".toList := by decide +kernel

theorem famConst1_bool : (progRaw.toProg.mults.all fun m =>
    m.fam != 1 || m.parts.all fun wv => ConstP wv.1 && wv.2.all ConstP) = true := by
  decide +kernel

/-- The weights and vectors of the multipliers of family `1` are constants. -/
theorem famConst1 : FamConst progRaw.toProg 1 := by
  intro m hm h1 wv hwv
  have h := List.all_eq_true.1 famConst1_bool m hm
  simp only [h1, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.and_eq_true] at h
  exact ⟨(h wv hwv).1, (h wv hwv).2⟩

end MathlibExt.Geometry.JaswalSlices.ProgText
