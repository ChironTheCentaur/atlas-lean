/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Theorem612
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.FieldsBase
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.FieldsT

@[expose] public section

set_option autoImplicit false

/-!
# Theorem 6.12 with its four ladder fields reduced to triple rows

`thm_cases_of_ladder_triples` is `thm_cases_of_certs` with the four ladder fields `CertLadder21F`,
`CertLadder22F`, `Cert22F` and `Cert23StepsF` replaced by what is left to prove of them:

* `LadderInputs.t21_*`, `t22_*`, `t23_*`: the bounds of the triple rows of the ladder files, one per
  file (from the box charts of `21-8`, `21-9`, `22-6` .. `22-9`, `23-5` .. `23-8` and the cut cells of
  `21-5` .. `21-7`, `22-3` .. `22-5`, `23-3`, `23-4`).

Pair rows, forms, one-point conditions, caps and moments of all 18 files are proved.
-/

namespace D4Packing.CasePairs.Ladder.Capstone

open D4Packing.PackingBounds D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData

/-- **What is left of the four ladder fields.** -/
structure LadderInputs : Prop where
  /-- The triple rows of `N21/m5`. -/
  t21_5 : F21_5.Cert.Triples
  /-- The triple rows of `N21/m6`. -/
  t21_6 : F21_6.Cert.Triples
  /-- The triple rows of `N21/m7`. -/
  t21_7 : F21_7.Cert.Triples
  /-- The triple rows of `N21/m8`. -/
  t21_8 : F21_8.Cert.Triples
  /-- The triple rows of `N21/m9`. -/
  t21_9 : F21_9.Cert.Triples
  /-- The triple rows of `N22/m3`. -/
  t22_3 : F22_3.Cert.Triples
  /-- The triple rows of `N22/m4`. -/
  t22_4 : F22_4.Cert.Triples
  /-- The triple rows of `N22/m5` (with its forms of Lemma 4.4 (b)). -/
  t22_5 : F22_5.Cert.Triples
  /-- The triple rows of `N22/m6`, under its cosine ceilings. -/
  t22_6 : F22_6.Cert.Triples
  /-- The triple rows of `N22/m7`, under its cosine ceilings. -/
  t22_7 : F22_7.Cert.Triples
  /-- The triple rows of `N22/m8`, under its cosine ceilings. -/
  t22_8 : F22_8.Cert.Triples
  /-- The triple rows of `N22/m9`, under its cosine ceilings. -/
  t22_9 : F22_9.Cert.Triples
  /-- The triple rows of `N23/m3`, under its cosine ceilings. -/
  t23_3 : F23_3.Cert.Triples
  /-- The triple rows of `N23/m4`, under its cosine ceilings. -/
  t23_4 : F23_4.Cert.Triples
  /-- The triple rows of `N23/m5`, under its cosine ceilings. -/
  t23_5 : F23_5.Cert.Triples
  /-- The triple rows of `N23/m6`, under its cosine ceilings. -/
  t23_6 : F23_6.Cert.Triples
  /-- The triple rows of `N23/m7`, under its cosine ceilings. -/
  t23_7 : F23_7.Cert.Triples
  /-- The triple rows of `N23/m8`, under its cosine ceilings. -/
  t23_8 : F23_8.Cert.Triples

namespace LadderInputs

variable (H : LadderInputs)

include H

/-- The ladder of 21 inner points (Lemma E.1 (a)). -/
theorem ladder21 : CertLadder21F :=
  FieldsBase.certLadder21F_of_triples H.t21_5 H.t21_6 H.t21_7 H.t21_8 H.t21_9

/-- The ladder of 22 inner points (Lemma E.1 (b)). -/
theorem ladder22 : CertLadder22F :=
  FieldsT.certLadder22F_of_triples H.t22_6 H.t22_7 H.t22_8 H.t22_9

/-- The three step certificates of 22 inner points (Section E.4). -/
theorem steps22 : Cert22F :=
  FieldsBase.cert22F_of_triples H.t22_3 H.t22_4 H.t22_5

/-- The step certificates of 23 inner points (Lemma E.1 (c)). -/
theorem steps23 : Cert23StepsF :=
  FieldsT.cert23Steps_of_triples (FieldsBase.cut23_of_triples H.t23_3 H.t23_4)
    H.t23_5 H.t23_6 H.t23_7 H.t23_8

end LadderInputs

/-- **Theorem 6.12 with the ladder fields reduced to their triple rows**: `thm_cases_of_certs` with
`CertLadder21F`, `CertLadder22F`, `Cert22F` and `Cert23StepsF` supplied by `LadderInputs`. -/
theorem thm_cases_of_ladder_triples (HL : LadderInputs) (hT : D4Packing.Radial.TammesValues)
    (hnear : D4Packing.Reduction.NearCheck)
    (hB : D4Packing.Reduction.MixedACheck) (hC : D4Packing.Reduction.MixedBCheck)
    (hstab : LemStabpoleRestricted)
    (C2302 : Cert2302F) (C241 : Cert241F) (C25i : Cert25iF) (C2725 : Cert2725F)
    (C2724 : Cert2724F) (Cstd : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N)
    (C2824 : Cert2824F) (C2720 : Cert2720F) (C2820 : Cert2820F) (CR : RadCert3121)
    (CLv : LevelCert2920) (C2624 : Cert2624F2) : ThmCases :=
  thm_cases_of_certs hT hnear hB hC hstab C2302 C241 C25i C2725 C2724 HL.ladder21 HL.ladder22
    HL.steps22 HL.steps23 Cstd C2824 C2720 C2820 CR CLv C2624

end D4Packing.CasePairs.Ladder.Capstone
