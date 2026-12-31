/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UCOnTau3D
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for `GlueCapsWeak3D` and `UCOnTau3D`

* `glue_ae` glues two overlapping fields on `ℝ` that agree on the overlap.
* The shell instance at `R = 3`, `R₀ = 2`, `τ = 1/2`, `σ = 1`: `Ω_τ` is the annulus, it is open and
  preconnected, and the collar `Ω_σ \ closure M` is nonempty for `M = closedBall 0 2`.
* Control: the collar is empty when `M` fills the shell (`R₀ = R`), so the strict `R₀ < R` is used.
* The cutoff on the shell at `τ = 1`, `ε = 3`: `χ = 0` at radius `2`.
* Axiom guards for every theorem of both modules; `euclid_uc_needs_connected` is the in-module
  control that unique continuation fails on two disjoint annuli.
-/

namespace MathlibExtTest.Analysis.Scattering.UCOnTau3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.GlueCapsWeak3D MathlibExt.Analysis.Scattering.UCOnTau3D

example : ∃ w : ℝ → ℝ, ∀ i : Bool, ∀ᵐ p ∂volume,
    p ∈ (if i then Iio (1 : ℝ) else Ioi 0) → w p = 0 :=
  glue_ae (w := fun _ _ => 0) (fun _ _ => Filter.Eventually.of_forall fun _ _ _ => rfl)

example : Omega (shellXt 3) (1 / 2) = {z : E3 | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} :=
  omega_shell (by norm_num)

example : IsOpen (Omega (shellXt 3) (1 / 2)) ∧ IsPreconnected (Omega (shellXt 3) (1 / 2)) :=
  ⟨isOpen_omega_shell (by norm_num), isPreconnected_omega_shell (by norm_num)⟩

example : (Omega (shellXt 3) 1 \ closure (Metric.closedBall (0 : E3) 2)).Nonempty :=
  collar_shell_nonempty subset_rfl (by norm_num) (by norm_num) (by norm_num)

/-- Control: with `M = closedBall 0 3` the collar of the shell `R = 3` is empty. -/
example : Omega (shellXt 3) 1 \ closure (Metric.closedBall (0 : E3) 3) = ∅ := by
  ext z
  simp only [mem_diff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro hz
  rw [omega_shell (by norm_num)] at hz
  exact subset_closure (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hz.2.le))

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.glue_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.glue_ae

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.HasWeakGradOn.sub''
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.HasWeakGradOn.sub'

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.conjGrad_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.conjGrad_sub

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.wdsF_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.wdsF_sub

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.glueCaps_wdsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.glueCaps_wdsF

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.hasWeakGradOn_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.hasWeakGradOn_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.GlueCapsWeak3D.wdsF_cutoff_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlueCapsWeak3D.wdsF_cutoff_eq

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.wds_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.wds_add

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.sub

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.mono

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.weakGrad_ae_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.weakGrad_ae_zero

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.collar_zero_of_extByZero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.collar_zero_of_extByZero

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.collar_isOpen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.collar_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.isPreconnected_annulus'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.isPreconnected_annulus

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.omega_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.omega_shell

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.isOpen_omega_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.isOpen_omega_shell

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.isPreconnected_omega_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.isPreconnected_omega_shell

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.collar_shell_nonempty'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.collar_shell_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_shell

example (z : E3) (hz : ‖z‖ ≤ 2) : radCut ((1 + 3 / 3) ^ 2) ((1 + 2 * 3 / 3) ^ 2) z = 0 :=
  radCut_support_shell (by norm_num) (by norm_num) (by norm_num at hz ⊢; linarith)

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_eq_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.contDiff_radCut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.contDiff_radCut

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.fderiv_radCut_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.fderiv_radCut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.AdmOn.cut

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.cutField_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.cutField_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.cutField_eq_self'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.cutField_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.cutoffAt_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.cutoffAt_shell

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_support_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.radCut_support_shell

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.edsE_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.edsE_add

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.AdmE.sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.AdmE.sub

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.AdmE.mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.AdmE.mono

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.euclid_uc'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.euclid_uc

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_euclid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_euclid

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_shell_euclid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.ucOnTau_shell_euclid

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.glue_euclid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.glue_euclid

/--
info: 'MathlibExt.Analysis.Scattering.UCOnTau3D.euclid_uc_needs_connected'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.UCOnTau3D.euclid_uc_needs_connected

end MathlibExtTest.Analysis.Scattering.UCOnTau3D
