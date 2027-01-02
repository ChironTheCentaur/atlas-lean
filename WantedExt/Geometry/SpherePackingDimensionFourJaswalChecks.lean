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
public import MathlibExt.Geometry.Spherical.TammesSmall
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxesProof
public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Cover
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Near
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.ThirtyThree
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Radial3121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Closed
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.CaptureA
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cert2724F
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cert2824F
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Cert2720F
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cert2820F
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CapstoneWired
import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.ScalarTree.ScalarTreeAll
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCheckY
import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Rem.All
import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Cover
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.M2Final
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedA
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.MixedB

/-!
# Sphere packing in dimension four (Jaswal 2026): the discharged certificate checks

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026),
doi:10.5281/zenodo.25255648; Lean package doi:10.5281/zenodo.25255650, `HYPOTHESES.md`.

`SpherePackingDimensionFourJaswal` states the hypotheses of the package's main theorems as
`JaswalHypotheses C`: 34 certificate checks and two Tammes values. Twenty-eight of the checks are proved
in `MathlibExt`, from the package's own definitions restated token for token, by kernel-checked
certificates generated from the deposit, and so are both Tammes values (exact Bachoc–Vallentin
three-point certificates on `S²`):

| field | check | proof |
|---|---|---|
| `tri9` | `D4Packing.Bridge.TriM9Check` | `D4Packing.Bridge.Tri9Cert.triM9Check` |
| `tri10` | `D4Packing.Bridge.TriM10Check` | `D4Packing.Bridge.Tri10Cert.triM10Check` |
| `tri11` | `D4Packing.Bridge.TriM11Check` | `D4Packing.Bridge.Tri11Cert.triM11Check` |
| `lines` | `D4Packing.Bridge.LineRowsCheck` | `D4Packing.Bridge.lineRowsCheck` |
| `exclusions` | `D4Packing.Bridge.ExclChecks` | `D4Packing.Bridge.exclChecks` |
| `boxes` | `D4Packing.Bridge.BoxesCheck` | `D4Packing.Bridge.boxesCheck` |
| `cover18` | `…RoundingSearch.C18CoverCheck` | `…RoundingSearch.C18.cover` |
| `near` | `D4Packing.Reduction.NearCheck` | `D4Packing.Reduction.Near.nearCheck` |
| `thirtyThree` | `D4Packing.Reduction.ThirtyThreeCheck` | `…ThirtyThree.thirtyThreeCheck` |
| `mixedA` | `D4Packing.Reduction.MixedACheck` | `D4Packing.Reduction.Mixed.mixedACheck` |
| `mixedB` | `D4Packing.Reduction.MixedBCheck` | `D4Packing.Reduction.Mixed.mixedBCheck` |
| `radial` | `D4Packing.CasePairs.RadCert3121` | `…CasePairs.Radial3121.radCert3121` |
| `level` | `D4Packing.CasePairs.LevelCert2920` | `…CasePairs.Level2920.levelCert2920` |
| `c2725` | `D4Packing.CasePairsData.Cert2725F` | `D4Packing.CasePairs.T2a.cert2725F` |
| `ordinary` | `CertStdF n N` on `stdPairs` | `D4Packing.CasePairs.Ordinary.ordinary` |
| `captureA` | `SpherePackingDimensionFour.Capture.CapADataCheck` | `…Capture.RowsA.capADataCheck_fast` |
| `c2724` | `D4Packing.CasePairsData.Cert2724F` | `D4Packing.CasePairs.T2b.cert2724F` |
| `c2824` | `D4Packing.CasePairsData.Cert2824F` | `D4Packing.CasePairs.T2b.cert2824F` |
| `c2720` | `D4Packing.CasePairsData.Cert2720F` | `D4Packing.CasePairs.T2a.cert2720F` |
| `c2820` | `D4Packing.CasePairsData.Cert2820F` | `D4Packing.CasePairs.RootB.cert2820F` |
| `c25i` | `D4Packing.CasePairsData.Cert25iF` | `D4Packing.CasePairs.T2d.Triples.B2_06F.cert` |
| `scalar` | `Ineq25Check ∨ D4Packing.Scalar.VPos` | `Or.inr …Scalar.Dep.Root.T0.vPos_scalar` |
| `cover26` | `…RoundingSearch.C26CoverCheck` | `…RoundingSearch.C26.cover` |
| `captureB` (`C = capBC`) | `CapBDataCheck ∨ CapBOrbitYDataCheck` | `Or.inr …Capture.Files.capBOrbitYDataCheck`, contract `capB_orbitY_sound` |
| `ladder21` | `D4Packing.CasePairsData.CertLadder21F` | `…CasePairs.Ladder.Capstone.ladderInputs.ladder21` |
| `ladder22` | `D4Packing.CasePairsData.CertLadder22F` | `…CasePairs.Ladder.Capstone.ladderInputs.ladder22` |
| `c22` | `D4Packing.CasePairsData.Cert22F` | `…CasePairs.Ladder.Capstone.ladderInputs.steps22` |
| `steps23` | `D4Packing.CasePairsData.Cert23StepsF` | `…CasePairs.Ladder.Capstone.ladderInputs.steps23` |
| `c2302` | `D4Packing.CasePairsData.Cert2302F` | `D4Packing.CasePairs.T2d.M2Final.cert` |
| `tammes7` | `Tammes7` | `MathlibExt.Geometry.BachocVallentin.tammes7` |
| `tammes8` | `Tammes8` | `MathlibExt.Geometry.BachocVallentin.tammes8` |

This file wires them in: `jaswalHypotheses_iff_open` shows that `JaswalHypotheses C` is exactly
`JaswalOpen C`, the 6 fields still open (`captureB` and 5 restated checks), and
`jaswalCapstone_iff` restates the conditional capstone with `JaswalOpen C` as its hypothesis.
The field `captureB` is discharged here for one choice of `C`, `capBC` (with its contract,
`capB_contract`); `JaswalOpen C` keeps it for a general `C`. Nothing else here proves an open field.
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

/-- **`HYPOTHESES.md` row `b.2`, discharged.** Among any 8 points of `S²`, two have cosine at
least `0.2612`. -/
theorem tammes8 : Tammes8 := MathlibExt.Geometry.BachocVallentin.tammes8

/-- **`HYPOTHESES.md` row `b.1`, discharged.** Among any 7 points of `S²`, two have cosine at
least `0.210`. -/
theorem tammes7 : Tammes7 := MathlibExt.Geometry.BachocVallentin.tammes7

/-- **`HYPOTHESES.md` row `cases.c2725`, discharged.** Proposition 6.1 for the pair (27,25). -/
theorem c2725 : D4Packing.CasePairsData.Cert2725F := D4Packing.CasePairs.T2a.cert2725F

/-- **`HYPOTHESES.md` row `cases.ordinary`, discharged.** Proposition 6.1 for the 23 ordinary pairs
`(n, N) ∈ stdPairs`. -/
theorem ordinary :
    ∀ n N, (n, N) ∈ D4Packing.CasePairs.stdPairs → D4Packing.CasePairsData.CertStdF n N :=
  D4Packing.CasePairs.Ordinary.ordinary

/-- **`HYPOTHESES.md` row `captureA`, discharged.** The rational certificates of the 48 class A cell
identities and the three ladder rows (Section D.6). -/
theorem captureA : SpherePackingDimensionFour.Capture.CapADataCheck :=
  SpherePackingDimensionFour.Capture.RowsA.capADataCheck_fast

/-- **`HYPOTHESES.md` row `cases.c2724`, discharged.** Proposition 6.1 for the pair (27,24). -/
theorem c2724 : D4Packing.CasePairsData.Cert2724F := D4Packing.CasePairs.T2b.cert2724F

/-- **`HYPOTHESES.md` row `cases.c2824`, discharged.** Proposition 6.1 for the pair (28,24). -/
theorem c2824 : D4Packing.CasePairsData.Cert2824F := D4Packing.CasePairs.T2b.cert2824F

/-- **`HYPOTHESES.md` row `cases.c2720`, discharged.** Proposition 6.1 for the pair (27,20). -/
theorem c2720 : D4Packing.CasePairsData.Cert2720F := D4Packing.CasePairs.T2a.cert2720F

/-- **`HYPOTHESES.md` row `cases.c2820`, discharged.** Table 5 (`Cert2820F`), the pair (28,20):
the twelve triple rows of `F28_20_m6`, `m7` and `m8` from the 988 kernel-checked cells. -/
theorem c2820 : D4Packing.CasePairsData.Cert2820F := D4Packing.CasePairs.RootB.cert2820F

/-- **`HYPOTHESES.md` row `cases.c25i`, discharged.** Proposition 6.10 (i) (`Cert25iF`): the pole
certificate of `ball_2.06.json`, from its two triple rows (`FB2_06.TriplesOK`). -/
theorem c25i : D4Packing.CasePairsData.Cert25iF := D4Packing.CasePairs.T2d.Triples.B2_06F.cert

/-- **`HYPOTHESES.md` row `scalar`, discharged on its second branch.** The inequality `VPos` of
the package's `Flags/Scalar/Ineq25.lean` (Appendix A.5), from the 215 leaf tests of the
subdivision tree `tree0` (`vPos_of_tree0`; the generated `ScalarTree` modules, imported
privately so that importers of this file do not load the leaves). -/
theorem scalar : D4Packing.Scalar.Ineq25Check ∨ D4Packing.Scalar.VPos :=
  Or.inr D4Packing.Scalar.Dep.Root.T0.vPos_scalar

/-- **`HYPOTHESES.md` row `cover26`, discharged.** The rounding-search cover of `class2` at
`13/50`, from the 692 generated `RoundingSearch/C26` modules (staged into `MathlibExt` from
`scripts/rounding_search/C26` by `stage_c26_lib.sh`, checked against `C26_LIB.SHA256SUMS`; imported
privately so that importers of this file do not load the steps). -/
theorem cover26 : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck :=
  MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.cover

/-- **The other class B certificate of `captureB`** (Sky's directive of 2026-12-18): the
orbit-reduced check `CapBOrbitYDataCheck` of `…/Capture/OrbitCheckY.lean`. -/
def capBC : JaswalCheckProps := ⟨D4Packing.Capture.Files.CapBOrbitYDataCheck⟩

/-- **`HYPOTHESES.md` row `captureB`, discharged on its second branch for `C = capBC`.** The
class B rows by the orbit-reduced certificate: the 1,337 generated `Capture/S0` modules
(`reynS0B1`–`reynS0B3`) and the 446 generated `Capture/Rem` modules (`checkBB1`–`checkBB3`), joined
in `Capture/Rem/All.lean` (generated by `scripts/captureb_rem/gen_rem.py`, checked against
`MANIFEST.sha256`; imported privately so that importers of this file do not load the rows). -/
theorem captureB : D4Packing.Capture.Files.CapBDataCheck ∨ capBC.capBOrbit :=
  Or.inr D4Packing.Capture.Files.capBOrbitYDataCheck

/-- **The open contract of the second `captureB` branch holds for `capBC`.** The orbit-reduced
format yields data passing Jaswal's own `CheckB` on the three class B intervals
(`capB_orbitY_sound`), so `captureB` above counts with no hypothesis left. -/
theorem capB_contract : JaswalCapBContract capBC :=
  D4Packing.Capture.Files.capB_orbitY_sound

/-- **`HYPOTHESES.md` row `ladder21`, discharged.** The five certificates of the ladder of 21 inner points
(Lemma E.1 (a)). -/
theorem ladder21 : D4Packing.CasePairsData.CertLadder21F :=
  D4Packing.CasePairs.Ladder.Capstone.ladderInputs.ladder21

/-- **`HYPOTHESES.md` row `ladder22`, discharged.** The four certificates of the ladder of 22 inner points
(Lemma E.1 (b)). -/
theorem ladder22 : D4Packing.CasePairsData.CertLadder22F :=
  D4Packing.CasePairs.Ladder.Capstone.ladderInputs.ladder22

/-- **`HYPOTHESES.md` row `c22`, discharged.** The three step certificates of 22 inner points
(Section E.4). -/
theorem c22 : D4Packing.CasePairsData.Cert22F :=
  D4Packing.CasePairs.Ladder.Capstone.ladderInputs.steps22

/-- **`HYPOTHESES.md` row `steps23`, discharged.** The step certificates of the rungs of Lemma E.1 (c)
(Table 3, 23 inner points). -/
theorem steps23 : D4Packing.CasePairsData.Cert23StepsF :=
  D4Packing.CasePairs.Ladder.Capstone.ladderInputs.steps23

/-- **`HYPOTHESES.md` row `c2302`, discharged.** `ladders/N23/m2.json` (Lemma 6.6): the three triple
rows of the ladder cut file `F23_2` (240 cut cells, kernel-checked), assembled in `T2d.Triples.M2Final`. -/
theorem c2302 : D4Packing.CasePairsData.Cert2302F := D4Packing.CasePairs.T2d.M2Final.cert

/-- **`HYPOTHESES.md` row `boxes`, discharged.** The box cells of Section D.6. -/
theorem boxes : D4Packing.Bridge.BoxesCheck := D4Packing.Bridge.boxesCheck

/-- **`HYPOTHESES.md` row `cover18`, discharged.** The rounding-search cover for `c = 18`
(Lemma D.6). -/
theorem cover18 : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C18CoverCheck :=
  MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.cover

/-- **`HYPOTHESES.md` row `reduction.near`, discharged.** -/
theorem near : D4Packing.Reduction.NearCheck := D4Packing.Reduction.Near.nearCheck

/-- **`HYPOTHESES.md` row `reduction.thirtyThree`, discharged.** -/
theorem thirtyThree : D4Packing.Reduction.ThirtyThreeCheck :=
  D4Packing.Reduction.ThirtyThree.thirtyThreeCheck

/-- **`HYPOTHESES.md` row `reduction.mixedA`, discharged.** Proposition 3.7 (a): the rows
`(25, 1.021)`, `(26, 1.070)` and `(27, 1.100)`. -/
theorem mixedA : D4Packing.Reduction.MixedACheck := D4Packing.Reduction.Mixed.mixedACheck

/-- **`HYPOTHESES.md` row `reduction.mixedB`, discharged.** Proposition 3.7 (b): the rows
`MixedB28` to `MixedB32`. -/
theorem mixedB : D4Packing.Reduction.MixedBCheck := D4Packing.Reduction.Mixed.mixedBCheck

/-- **`HYPOTHESES.md` row `cases.radial`, discharged.** Proposition E.4 for the pair (31,21). -/
theorem radial : D4Packing.CasePairs.RadCert3121 := D4Packing.CasePairs.Radial3121.radCert3121

/-- **`HYPOTHESES.md` row `cases.level`, discharged.** Proposition E.5 for the pair (29,20). -/
theorem level : D4Packing.CasePairs.LevelCert2920 := D4Packing.CasePairs.Level2920.levelCert2920

/-- **Jaswal's branch of `captureB` needs no contract.** When the other class B certificate
`C.capBOrbit` is refuted (e.g. `False`, the package's case), `JaswalCapBContract C` holds. -/
theorem jaswalCapBContract_of_not {C : JaswalCheckProps} (h : ¬ C.capBOrbit) :
    JaswalCapBContract C :=
  fun hO => (h hO).elim

/-- The open fields and the thirty discharged facts give the hypotheses of the package. -/
theorem jaswalHypotheses_of_open {C : JaswalCheckProps} (h : JaswalOpen C) :
    JaswalHypotheses C :=
  { h with
    tri9 := tri9
    tri10 := tri10
    tri11 := tri11
    lines := lines
    exclusions := exclusions
    tammes8 := tammes8
    boxes := boxes
    cover18 := cover18
    near := near
    mixedA := mixedA
    mixedB := mixedB
    thirtyThree := thirtyThree
    radial := radial
    level := level
    c2725 := c2725
    ordinary := ordinary
    captureA := captureA
    c2724 := c2724
    c2824 := c2824
    c2720 := c2720
    c2820 := c2820
    c25i := c25i
    scalar := scalar
    cover26 := cover26
    ladder21 := ladder21
    ladder22 := ladder22
    c22 := c22
    steps23 := steps23
    c2302 := c2302
    tammes7 := tammes7 }

/-- The hypotheses of the package give its open fields (forgetting the thirty discharged
facts). -/
theorem jaswalOpen_of_hypotheses {C : JaswalCheckProps} (h : JaswalHypotheses C) :
    JaswalOpen C :=
  { h with }

/-- **The wiring.** The hypotheses of the package's main theorems are exactly the fields still
open in ATLAS: the thirty discharged facts drop out. -/
theorem jaswalHypotheses_iff_open (C : JaswalCheckProps) :
    JaswalHypotheses C ↔ JaswalOpen C :=
  ⟨jaswalOpen_of_hypotheses, jaswalHypotheses_of_open⟩

/-- **The conditional capstone with the discharged checks removed.** `JaswalCapstone C` holds iff
the 6 open fields imply Theorems 1.1 and 1.2. -/
theorem jaswalCapstone_iff (C : JaswalCheckProps) :
    JaswalCapstone C ↔ (JaswalOpen C → Theorem11 ∧ Theorem12) :=
  ⟨fun h o => h (jaswalHypotheses_of_open o), fun h o => h (jaswalOpen_of_hypotheses o)⟩

end WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks
