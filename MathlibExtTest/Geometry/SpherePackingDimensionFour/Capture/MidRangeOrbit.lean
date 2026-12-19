/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRangeOrbit

@[expose] public section

/-!
# Tests for `Capture.MidRangeOrbit`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRangeOrbit`: each
proved declaration of the module uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. Then type checks: `capB_orbit_sound` plugs into `prop_capture_of_data_or`, an orbit
certificate gives the row conclusion through `capB_concl`, and the central inversion `v ↦ −v` is a
class B symmetry whose conditions `decide` checks.
-/

/--
info:
'D4Packing.Capture.Files.frIB_orth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.frIB_orth

/--
info:
'D4Packing.Capture.Files.frIB_ckI'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.frIB_ckI

/--
info:
'D4Packing.Capture.Files.FB_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.FB_inner

/--
info:
'D4Packing.Capture.Files.FB_inner_U'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.FB_inner_U

/--
info:
'D4Packing.Capture.Files.inner_eB_U'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_eB_U

/--
info:
'D4Packing.Capture.Files.inner_eB_FB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_eB_FB

/--
info:
'D4Packing.Capture.Files.xOf_eB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.xOf_eB

/--
info:
'D4Packing.Capture.Files.norm_sq_eB'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.norm_sq_eB

/--
info:
'D4Packing.Capture.Files.adj_iff_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.adj_iff_inner

/--
info:
'D4Packing.Capture.Files.adj_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.adj_symm

/--
info:
'D4Packing.Capture.Files.not_adj_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.not_adj_self

/--
info:
'D4Packing.Capture.Files.capB_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.capB_symm

/--
info:
'D4Packing.Capture.Files.sum_adj_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_adj_lt

/--
info:
'D4Packing.Capture.Files.inner_Om'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.inner_Om

/--
info:
'D4Packing.Capture.Files.stat_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.stat_inner

/--
info:
'D4Packing.Capture.Files.stat_coord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.stat_coord

/--
info:
'D4Packing.Capture.Files.XBSym.g_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_apply

/--
info:
'D4Packing.Capture.Files.XBSym.g_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_add

/--
info:
'D4Packing.Capture.Files.XBSym.orth_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.orth_real

/--
info:
'D4Packing.Capture.Files.XBSym.inner_g'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.inner_g

/--
info:
'D4Packing.Capture.Files.XBSym.norm_g'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.norm_g

/--
info:
'D4Packing.Capture.Files.XBSym.g_U'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_U

/--
info:
'D4Packing.Capture.Files.XBSym.g_U_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_U_symm

/--
info:
'D4Packing.Capture.Files.XBSym.adj_perm_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.adj_perm_iff

/--
info:
'D4Packing.Capture.Files.XBSym.adj_symm_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.adj_symm_iff

/--
info:
'D4Packing.Capture.Files.XBSym.eB_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.eB_act

/--
info:
'D4Packing.Capture.Files.XBSym.n_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.n_act

/--
info:
'D4Packing.Capture.Files.XBSym.tauSq_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.tauSq_act

/--
info:
'D4Packing.Capture.Files.XBSym.tB_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.tB_act

/--
info:
'D4Packing.Capture.Files.XBSym.MB_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.MB_act

/--
info:
'D4Packing.Capture.Files.XBSym.onV_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.onV_act

/--
info:
'D4Packing.Capture.Files.XBSym.inner_g_Om'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.inner_g_Om

/--
info:
'D4Packing.Capture.Files.XBSym.statB_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.statB_act

/--
info:
'D4Packing.Capture.Files.XBSym.capB_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.capB_act

/--
info:
'D4Packing.Capture.Files.XBSym.cbar_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.cbar_act

/--
info:
'D4Packing.Capture.Files.XBSym.bval_act'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.bval_act

/--
info:
'D4Packing.Capture.Files.XBSym.bok_pullF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.bok_pullF

/--
info:
'D4Packing.Capture.Files.XBSym.g_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.g_one

/--
info:
'D4Packing.Capture.Files.XBSym.act_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.XBSym.act_one

/--
info:
'D4Packing.Capture.Files.reynolds_nn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.reynolds_nn

/--
info:
'D4Packing.Capture.Files.sum_x96_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_x96_sq

/--
info:
'D4Packing.Capture.Files.sum_beta96'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_beta96

/--
info:
'D4Packing.Capture.Files.perron96'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.perron96

/--
info:
'D4Packing.Capture.Files.orb_sum_flatMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.orb_sum_flatMap

/--
info:
'D4Packing.Capture.Files.toBData_grams'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.toBData_grams

/--
info:
'D4Packing.Capture.Files.toBData_wts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.toBData_wts

/--
info:
'D4Packing.Capture.Files.toBData_prods'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.toBData_prods

/--
info:
'D4Packing.Capture.Files.phiB_toBData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.phiB_toBData

/--
info:
'D4Packing.Capture.Files.phiOrb_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.phiOrb_one

/--
info:
'D4Packing.Capture.Files.checkB_of_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.checkB_of_orbit

/--
info:
'D4Packing.Capture.Files.capB_orbit_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.capB_orbit_sound

/--
info:
'D4Packing.Capture.Files.prop_capture_of_orbit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.prop_capture_of_orbit

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.MidRangeOrbit

open D4Packing.Capture D4Packing.Capture.Files

/-- `capB_orbit_sound` plugs into `prop_capture_of_data_or` of `CaptureDataOrbit`. -/
example (hA : CapADataCheck) (hB : CapBOrbitDataCheck) : PropCapture :=
  prop_capture_of_data_or capB_orbit_sound hA (Or.inr hB)

/-- The same, through `prop_capture_of_orbit`. -/
example (hA : CapADataCheck) (hB : CapBOrbitDataCheck) : PropCapture :=
  prop_capture_of_orbit hA hB

/-- An orbit certificate excludes its interval, through Jaswal's `capB_concl`. -/
example {T0 T1 : ℝ} {OD : OrbitBData} (h : CheckBOrbit T0 T1 OD) : CapBRowConcl T0 T1 :=
  capB_concl T0 T1 (checkB_of_orbit h)

/-- The root permutation of the central inversion `v ↦ −v`. -/
def negPerm : Fin 24 → Fin 24 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]

/-- The central inversion `v ↦ −v` as a class B symmetry; `decide` checks its conditions. -/
def negSym : XBSym where
  M k m := if k = m then -2 else 0
  perm := ⟨negPerm, negPerm, by intro i; revert i; decide, by intro i; revert i; decide⟩
  orth := by decide
  root := by decide

/-- The central inversion keeps `V`, the stationarity equations, `t` and `M`. -/
example (x : XB) (hV : OnV x) (hS : StatB x) :
    OnV (negSym.act x) ∧ StatB (negSym.act x) ∧ tB (negSym.act x) = tB x ∧
      MB (negSym.act x) = MB x :=
  ⟨negSym.onV_act hV, negSym.statB_act hS, negSym.tB_act x, negSym.MB_act x⟩

/-- The identity symmetry acts trivially. -/
example (x : XB) : XBSym.one.act x = x := XBSym.act_one x

/-- The Reynolds weights are nonnegative. -/
example : ∀ p ∈ reynolds [XBSym.one, negSym], 0 ≤ p.2 := reynolds_nn _

end MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.MidRangeOrbit
