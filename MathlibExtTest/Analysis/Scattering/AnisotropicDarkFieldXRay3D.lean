/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.AnisotropicDarkFieldXRay3D

/-!
# Tests for `AnisotropicDarkFieldXRay3D`: axiom guard and non-vacuity checks

Confirms that all main exports of `AnisotropicDarkFieldXRay3D` depend only on the standard
axioms `[propext, Classical.choice, Quot.sound]`, and checks concrete non-vacuity across all
five sections: Fokker–Planck haze bias & optimal distance `z*`, two-distance tensor recovery,
3D TRT stability, single-axis Airy-tensor kernel obstruction, and curved outer-shell stability.
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.AnisotropicDarkFieldXRay3D

open MathlibExt.Analysis.Scattering.AnisotropicDarkFieldXRay3D
open MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D
  (eb paganinFilter)
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D (quadIndex)
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  (quadIndex_isC2SimpleHerglotzRadial)

private theorem touch {P : Prop} (_ : P) : True := trivial

/-! ## Concrete non-vacuity checks -/

private def sampleTensor2 : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then (if i = 0 then (1 : ℝ) else 4) else 0

private theorem sampleTensor2_isSymm : sampleTensor2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleTensor2]

private theorem quadForm2_sample_e0 : quadForm2 sampleTensor2 (eb 0) = 1 := by
  rw [quadForm2_eb]
  simp [sampleTensor2]

/-- Non-vacuity: 3-direction polarization recovers `sampleTensor2` identically. -/
example : sym2FromQuad (quadForm2 sampleTensor2) = sampleTensor2 :=
  sym2FromQuad_quadForm2 sampleTensor2_isSymm

/-- Non-vacuity: exact coherent Paganin bias at `z = 1` under `sampleTensor2`. -/
example :
    ‖paganinFilter 1 1 1
        (fun η => (anisoFPMult 1 1 1 sampleTensor2 η : ℂ) * 1) (eb 0) - 1‖ =
      1 - Real.exp (-4 * Real.pi ^ 2) := by
  have hq : 0 ≤ quadForm2 sampleTensor2 (eb 0) := by rw [quadForm2_sample_e0]; norm_num
  have h := paganinFilter_anisoFP_bias (z := 1) (δ := 1) (μ := 1)
    zero_le_one zero_le_one zero_le_one (D := sampleTensor2) (fun _ => (1 : ℂ)) hq
  simpa only [darkFieldDamp, quadForm2_sample_e0, one_pow, mul_one, norm_one] using h

/-- Non-vacuity: strict optimality of `optPropDist 1` over `z = 1`. -/
example : phaseContrastGain 1 1 1 < phaseContrastGain 1 1 (optPropDist 1) := by
  refine phaseContrastGain_lt_opt zero_lt_one zero_lt_one zero_lt_one ?_
  intro h
  have hsq := sq_optPropDist zero_lt_one
  rw [← h, one_pow, mul_one] at hsq
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h8 : (1 : ℝ) < 8 * Real.pi ^ 2 := by nlinarith
  have hlt : (8 * Real.pi ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h8
  linarith

/-- Non-vacuity: two-distance recovery at `z₁ = 1 < z₂ = 2` extracts both `q` and `Ahat`. -/
example :
    twoDistQuadEst 1 2 1 1
      (fun η => (anisoFPMult 1 1 1 sampleTensor2 η : ℂ) * 1)
      (fun η => (anisoFPMult 2 1 1 sampleTensor2 η : ℂ) * 1) (eb 0) = 1 ∧
    twoDistContactEst 1 2 1 1
      (fun η => (anisoFPMult 1 1 1 sampleTensor2 η : ℂ) * 1)
      (fun η => (anisoFPMult 2 1 1 sampleTensor2 η : ℂ) * 1) (eb 0) = 1 := by
  refine ⟨?_, twoDistContactEst_exact zero_le_one (by norm_num) zero_le_one zero_le_one
    sampleTensor2 one_ne_zero⟩
  rw [twoDistQuadEst_exact zero_le_one (by norm_num) zero_le_one zero_le_one sampleTensor2
    one_ne_zero, quadForm2_sample_e0]

/-- Non-vacuity: `airyKernel3D` is nonzero at `0` yet vanishes under single-axis TRT. -/
example : airyKernel3D 0 0 0 = ((-6 : ℝ) : ℂ) ∧ trt3D airyKernel3D (e3 0) (e3 1) 0 = 0 := by
  refine ⟨airyKernel3D_zero_zero_at_zero, ?_⟩
  have h2 : (e3 0) 2 = 0 := by simp [e3, PiLp.single_apply]
  have horth : inner ℝ (e3 1) (e3 0) = 0 := by
    simp [e3, EuclideanSpace.inner_single_left, PiLp.single_apply]
  exact airyKernel3D_single_axis_trt_eq_zero (norm_e3 0) h2 horth 0

/-- Non-vacuity: curved outer-shell stability bridge yields `C_K > 0` on `quadIndex 1 10`. -/
example : ∃ C_K : ℝ, 0 < C_K := by
  obtain ⟨C_K, hCK_pos, _⟩ :=
    unpolarized_darkfield_outer_shell_holder_stability (n := quadIndex 1 10)
      (r₀ := 1 / 2) (R := 1) 2 (by norm_num) (by norm_num)
      (quadIndex_isC2SimpleHerglotzRadial zero_lt_one zero_lt_one (by norm_num))
  exact ⟨C_K, hCK_pos⟩

/-! ## Consolidated axiom guard -/

/-- Combined axiom guard touching all main exports of `AnisotropicDarkFieldXRay3D` in one
traversal. -/
theorem all_exports_axiom_guard :
    (True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧
    (True ∧ True ∧ True) :=
  ⟨⟨touch @paganinFilter_anisoFP_apply, touch @paganinFilter_anisoFP_bias,
    touch @paganinFilter_anisoFP_bias_strictMono_z, touch @phaseContrastGain_lt_opt,
    touch @phaseContrastGain_le_opt, touch @hasDerivAt_phaseContrastGain,
    touch @deriv_phaseContrastGain_opt_eq_zero⟩,
   ⟨touch @twoDistQuadEst_exact, touch @twoDistContactEst_exact,
    touch @twoDistQuadEst_stability, touch @sym2FromQuad_isSymm,
    touch @sym2FromQuad_quadForm2, touch @sym2FromQuad_frobenius_sq_stability,
    touch @twoDistTensorEst_frobenius_sq_stability⟩,
   ⟨touch @norm_trtProbeVec, touch @sym3_frobenius_sq_le_five_mul_probes,
    touch @trt3D_fourier_slice, touch @exists_perp_ray_3D,
    touch @exists_perp_ray_3D_family, touch @trt3D_fourier_pointwise_stability,
    touch @trt3D_L2_stability, touch @trt3D_injective⟩,
   ⟨touch @hasDerivAt_bump1, touch @airyKernel3D_symm,
    touch @airyKernel3D_ne_zero, touch @airyKernel3D_continuous,
    touch @airyKernel3D_hasCompactSupport, touch @airyKernel3D_single_axis_trt_eq_zero,
    touch @single_axis_trt_nontrivial_kernel⟩,
   ⟨touch @transverse_trace_identity_3D,
    touch @unpolarizedDarkFieldIntegral_eq_neg_sym2TensorXRayIntegral,
    touch @unpolarized_darkfield_outer_shell_holder_stability⟩⟩

/--
info: 'MathlibExtTest.Analysis.Scattering.AnisotropicDarkFieldXRay3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Analysis.Scattering.AnisotropicDarkFieldXRay3D
