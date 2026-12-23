/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D

set_option autoImplicit false

/-! # Tests for `ConformalClassDtNToSchrodinger3D`

Axiom guards for every main theorem, and a non-vacuity check: the curved CTA exact theorem
applies with all its hypotheses discharged (flat `μ = 0`, `c₁ = c₂ = 1`, equal DtN by
reflexivity, constant solutions).
-/

open MeasureTheory
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conformal_liouville_bilin_identity_C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_liouville_bilin_identity_C

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.divAnisoOpND_conf_liouville' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpND_conf_liouville

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.h1AnisoBilinC_lift_eq_of_hasEqualWeakH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilinC_lift_eq_of_hasEqualWeakH1

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.h1AnisoBilinC_lift_congr_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms h1AnisoBilinC_lift_congr_right

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.norm_h1AnisoBilinC_lift_err_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_h1AnisoBilinC_lift_err_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conformal_weak_dtn_quasimode_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_weak_dtn_quasimode_bound

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conformal_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conformal_weak_dtn_schrodinger_quasimode_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_weak_dtn_schrodinger_quasimode_bound

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conformal_weak_dtn_schrodinger_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_weak_dtn_schrodinger_exact

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.confPotential_cta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms confPotential_cta

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.conf_schrodinger_cta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conf_schrodinger_cta

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.cta_weak_dtn_schrodinger_quasimode_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_weak_dtn_schrodinger_quasimode_bound

/--
info: 'MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D.cta_weak_dtn_schrodinger_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_weak_dtn_schrodinger_exact

section NonVacuity

private lemma ctaLap_const (μ : R2 → ℝ) (a : ℂ) (x : R3) : ctaLaplacian μ (fun _ => a) x = 0 := by
  unfold ctaLaplacian dirDeriv; simp

private lemma ctaPot_one (μ : R2 → ℝ) (x : R3) : ctaPotential μ (fun _ => 1) x = 0 := by
  unfold ctaPotential
  have : realCondSqrt (fun _ : R3 => (1 : ℝ)) = fun _ => (1 : ℂ) := by
    funext z; simp [realCondSqrt]
  rw [this, ctaLap_const]; simp

private lemma isAnisoElliptic_cta_flat :
    IsAnisoElliptic 1 1 (ctaAnisoMatR (fun _ => 0) (fun _ => 1)) := fun x => by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun v => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ctaAnisoMatR]
  · have h : dotProduct v ((ctaAnisoMatR (fun _ => 0) (fun _ => 1) x).mulVec v) =
        ∑ i : Fin 3, v i ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ctaAnisoMatR]; ring
    rw [h]; constructor <;> linarith

example : ∫ x in boxSetND b3 1, ((Real.exp (2 * (0 : ℝ)) : ℝ) : ℂ) *
    (ctaPotential (fun _ => 0) (fun _ => 1) x - ctaPotential (fun _ => 0) (fun _ => 1) x) *
      (1 : ℂ) * (1 : ℂ) = 0 :=
  cta_weak_dtn_schrodinger_exact (R := 0) (v₁ := fun _ => 1) (v₂ := fun _ => 1) one_pos (by norm_num) one_pos contDiff_const
    contDiff_const contDiff_const (fun _ => one_pos) (fun _ => one_pos) (by simp) (by simp)
    _ _ isAnisoElliptic_cta_flat isAnisoElliptic_cta_flat
    (hasEqualWeakH1AnisoDtN_refl one_pos one_pos
      (fun i j => (contDiff_ctaAnisoMatR (n := 2) contDiff_const contDiff_const i j).continuous)
      isAnisoElliptic_cta_flat)
    contDiff_const contDiff_const
    (fun x _ => by rw [ctaLap_const, ctaPot_one]; simp)
    (fun x _ => by rw [ctaLap_const, ctaPot_one]; simp)

end NonVacuity
