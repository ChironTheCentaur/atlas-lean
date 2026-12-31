/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D`

* Axiom guards for every theorem of the module (`flat_conformal_rigidity` uses `a4`, so its guard
  also checks that the thin-cap `A4` is proved with the standard axioms only).
* The headline statement, written out.
* The data hypothesis is satisfiable: for `f = 0` the two metrics are equal and have the same lens
  data (`sameShellLensData_zero`), so the theorem is not vacuous on the data side.
* The instance with `f ≠ 0`: #1636's bump, which is not zero on the shell, meets every other
  hypothesis; the theorem then says its lens data are not the flat ones.
* Negative controls: the headline needs the data and the vanishing of `f` outside the ball; the
  conditional form needs `A4`.
-/

namespace MathlibExtTest.Analysis.Scattering.FlatConformalOuterShellRigidity3D

open Set
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
  (euclid3D SameShellLensData)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D (conformalChange)
open MathlibExt.Analysis.Scattering.ThinCapDefs3D (A4Statement)
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
  (bumpF contDiff_bumpF bumpF_ne_zero_on_shell)
open MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.reflL_eq_householderR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflL_eq_householderR

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.exitTime_eq_of_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exitTime_eq_of_exits

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.vecChordTransform_euclid_eq_chord6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecChordTransform_euclid_eq_chord6

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.launchInv_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchInv_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.exists_norm_launchInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_norm_launchInv_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.norm_householderCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_householderCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.norm_nLaunch_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_nLaunch_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.householderR_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms householderR_symm

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.vecCapForm_eq_nVecCapForm6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecCapForm_eq_nVecCapForm6

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.conformal_euclid_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_euclid_apply

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.exists_bounds_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bounds_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.collarMetricBounds_conformal_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarMetricBounds_conformal_euclid

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.conformalC2Extension_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalC2Extension_euclid

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.lensCap_subset_ball_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCap_subset_ball_of_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.le_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_height

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.vecLensCapCoercivity_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecLensCapCoercivity_conformal

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.perCapVanishing_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perCapVanishing_conformal

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.flat_conformal_rigidity_of_A4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_conformal_rigidity_of_A4

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.flat_conformal_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_conformal_rigidity

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.bumpF_eq_zero_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpF_eq_zero_of_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D.bump_not_sameShellLensData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_not_sameShellLensData

/-! ## The headline, written out -/

example : ∀ {f : E3 → ℝ} {r₀ R : ℝ}, 0 < r₀ → r₀ < R → ContDiff ℝ 4 f →
    (∀ z, R ≤ ‖z‖ → f z = 0) →
    SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f) r₀ R →
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  fun hr₀ hrR hf hf0 hdata => flat_conformal_rigidity hr₀ hrR hf hf0 hdata

example : A4Statement → ∀ {f : E3 → ℝ} {r₀ R : ℝ}, 0 < r₀ → r₀ < R → ContDiff ℝ 4 f →
    (∀ z, R ≤ ‖z‖ → f z = 0) →
    SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f) r₀ R →
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  fun hA4 _ _ _ hr₀ hrR hf hf0 hdata => flat_conformal_rigidity_of_A4 hA4 hr₀ hrR hf hf0 hdata

/-! ## The data hypothesis is satisfiable -/

theorem conformalChange_zero : conformalChange (fun _ : E3 => (0 : ℝ)) euclid3D = euclid3D := by
  funext x
  simp [conformalChange]

theorem confDg_zero : confDg (fun _ : E3 => (0 : ℝ)) = fun _ _ _ => 0 := by
  funext x a b
  simp [confDg]

/-- For `f = 0` the data hypothesis holds: every chord is its own partner. -/
theorem sameShellLensData_zero (r₀ R : ℝ) :
    SameShellLensData euclid3D (conformalChange (fun _ : E3 => (0 : ℝ)) euclid3D)
      (fun _ _ _ => 0) (confDg fun _ : E3 => (0 : ℝ)) r₀ R := by
  rw [conformalChange_zero, confDg_zero]
  intro γ γ' γ'' T hγ _ _
  exact ⟨γ, γ', γ'', hγ, rfl, rfl, rfl, rfl⟩

/-- With `f = 0` every hypothesis of the headline holds, and so does its conclusion. -/
example : ∀ z ∈ outerShell3D (1 / 2 : ℝ) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  flat_conformal_rigidity (by norm_num) (by norm_num) contDiff_const (fun _ _ => rfl)
    (sameShellLensData_zero _ _)

/-! ## The instance with `f ≠ 0` -/

/-- The bump is not zero on the shell `1/2 ≤ ‖z‖ ≤ 1`. -/
example : ∃ x ∈ outerShell3D (1 / 2 : ℝ) 1, bumpF x ≠ 0 := bumpF_ne_zero_on_shell

/-- It meets every hypothesis of the headline other than the data. -/
example : ContDiff ℝ 4 bumpF ∧ ∀ z : E3, 1 ≤ ‖z‖ → bumpF z = 0 :=
  ⟨contDiff_bumpF, fun _ hz => bumpF_eq_zero_of_le hz⟩

/-- So its lens data on the unit sphere are not the flat ones. -/
example : ¬ SameShellLensData euclid3D (conformalChange bumpF euclid3D) (fun _ _ _ => 0)
    (confDg bumpF) (1 / 2) 1 :=
  bump_not_sameShellLensData

/-! ## Negative controls -/

/-- The headline needs the data and the vanishing of `f` outside the ball. -/
example {f : E3 → ℝ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hf : ContDiff ℝ 4 f)
    (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f)
      r₀ R) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  fail_if_success
    clear hdata
    exact flat_conformal_rigidity hr₀ hrR hf hf0 ‹_›
  fail_if_success
    clear hf0
    exact flat_conformal_rigidity hr₀ hrR hf ‹_› hdata
  exact flat_conformal_rigidity hr₀ hrR hf hf0 hdata

/-- The conditional form needs `A4`. -/
example (hA4 : A4Statement) {f : E3 → ℝ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f)
      r₀ R) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  fail_if_success
    clear hA4
    exact flat_conformal_rigidity_of_A4 ‹_› hr₀ hrR hf hf0 hdata
  exact flat_conformal_rigidity_of_A4 hA4 hr₀ hrR hf hf0 hdata

end MathlibExtTest.Analysis.Scattering.FlatConformalOuterShellRigidity3D
