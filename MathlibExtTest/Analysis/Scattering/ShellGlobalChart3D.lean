/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellGlobalChart3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellGlobalChart3D`
-/

namespace MathlibExtTest.Analysis.Scattering.ShellGlobalChart3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e chr Form3D)
open MathlibExt.Analysis.Scattering.ShellGlobalChart3D

/-- The Euclidean metric. -/
noncomputable def euc : Form3D := fun _ => innerSL ℝ

theorem euc_smooth : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric euc where
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  coercive _ := ⟨1, one_pos, fun u => by
    rw [one_mul]; exact (real_inner_self_eq_norm_mul_norm u).ge⟩

/-- The Euclidean metric has vanishing Christoffel symbols. -/
theorem chr_euc (z : E3) (k i j : Fin 3) : chr euc z k i j = 0 := by
  have h : fderiv ℝ euc z = 0 := fderiv_const_apply _
  simp [chr, MathlibExt.Analysis.Scattering.PolarCapScatChart3D.chrL,
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.dg, h]

/-- Non-vacuity of `IsGGeodesicOn`: straight lines are geodesics of the Euclidean metric. -/
theorem line_geodesicOn (a b : E3) (s t : ℝ) :
    IsGGeodesicOn euc (fun t => a + t • b) (fun _ => b) s t := fun u _ => by
  refine ⟨?_, ?_⟩
  · simpa using (((hasDerivAt_id u).smul_const b).const_add a).hasDerivWithinAt
  · have h0 : (WithLp.toLp 2 fun k => -∑ i, ∑ j, chr euc (a + u • b) k i j * b i * b j : E3) =
        0 := by
      ext k; simp [chr_euc]
    rw [h0]; exact (hasDerivAt_const u b).hasDerivWithinAt

/-- Non-vacuity of `IsChord`: a diameter of the unit ball, from `-2 e₀` to `2 e₀`. -/
example : IsChord 1 euc (fun t => (0 : E3) + t • e 0) (fun _ => e 0) (-2) 2 := by
  refine ⟨by norm_num, line_geodesicOn 0 (e 0) (-2) 2, ?_, ?_⟩ <;>
    simp [e, norm_smul]

/-- The zero tensor has vanishing transform. -/
example (R : ℝ) : NullG R euc 0 := fun γ γ' a b _ => by simp [IgRay]

/-- For the Euclidean metric `dsG` is the plain symmetrised derivative. -/
example (R : ℝ) (v : E3 → Vec3C) (z : E3) :
    dsG R euc euc_smooth v z = toSym6 fun i j =>
      (fderiv ℝ (fun y => v y j) z (e i) + fderiv ℝ (fun y => v y i) z (e j)) / 2 := by
  rw [dsG_apply]; simp [chr_euc]

/-- The link's `Γ` is `C¹` for the Euclidean metric, as `ucOnTau_shell_euclid` needs. -/
example : ContDiff ℝ 1 (chrBil euc) := contDiff_chrBil euc_smooth

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.shellChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shellChart

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.dsG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsG_apply

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.isCoframe_shellChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCoframe_shellChart

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.isGGeodesicOn_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGGeodesicOn_of_family

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.nullG_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nullG_family

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.nullG_BF_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nullG_BF_zero

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.edsE_eFieldOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edsE_eFieldOf

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.dsG_eq_half_edsE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsG_eq_half_edsE

/--
info: 'MathlibExt.Analysis.Scattering.ShellGlobalChart3D.contDiff_chrBil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_chrBil

end MathlibExtTest.Analysis.Scattering.ShellGlobalChart3D
