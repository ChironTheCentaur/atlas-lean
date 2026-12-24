/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwoPatchRoughJump3D
public import MathlibExt.Analysis.Scattering.JumpConstantRecoveryWitness3D

/-!
# AH105b witness: the two-disc theorem is non-vacuous

Every hypothesis of `TwoPatchRoughJump3D.rough_jump_constant_calderon_3D_of_two_discs` holds for
the `AH102a-K` witness (`L = 20`, rough background `betaW`, cap `D = B(0, 9) ∩ {x₀ > 7}`,
`γ = 2 b` inside with `b` rough) with sources on `B((10, 5, 0), ρ)` and receivers on
`B((10, -5, 0), ρ)`, for every `ρ > 0`. Both centres are on the front face. For `ρ ≤ 5` the discs
are disjoint, and both data classes contain a function equal to `1` at the centre of its disc.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TwoPatchRoughJumpWitness3D

open MeasureTheory Filter Topology Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.IsakovTopology3D (isPreconnected_shell)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D
open MathlibExt.Analysis.Scattering.JumpConstantRecovery3D

open MathlibExt.Analysis.Scattering.JumpConstantRecoveryWitness3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.TwoPatchRoughJump3D

/-- The source centre `(10, 5, 0)`. -/
def pSrc : R3 := (10 : ℝ) • e0 + (5 : ℝ) • e1K

/-- The receiver centre `(10, -5, 0)`. -/
def pRec : R3 := (10 : ℝ) • e0 + (-5 : ℝ) • e1K

theorem pSrc_mem : pSrc ∈ bdryCube3 20 := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · fin_cases k <;> simp [pSrc, e0, e1K] <;> norm_num
  · simp [pSrc, e0, e1K]; norm_num

theorem pRec_mem : pRec ∈ bdryCube3 20 := by
  refine ⟨fun k => ?_, 0, ?_⟩
  · fin_cases k <;> simp [pRec, e0, e1K] <;> norm_num
  · simp [pRec, e0, e1K]; norm_num

/-- For `ρ ≤ 5` the two discs are disjoint. -/
theorem disjoint_discs {ρ : ℝ} (hρ : ρ ≤ 5) : Disjoint (ball pSrc ρ) (ball pRec ρ) := by
  refine Set.disjoint_left.mpr fun x h1 h2 => ?_
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h1' := (coord_le_norm (x - pSrc) 1).trans_lt h1
  have h2' := (coord_le_norm (x - pRec) 1).trans_lt h2
  have e1 : pSrc 1 = 5 := by simp [pSrc, e0, e1K]
  have e2 : pRec 1 = -5 := by simp [pRec, e0, e1K]
  rw [PiLp.sub_apply, e1] at h1'
  rw [PiLp.sub_apply, e2] at h2'
  linarith [(abs_lt.mp h1').1, (abs_lt.mp h2').2]

/-- The cap is compactly contained in the open cube of side `20`. -/
theorem closure_DW_subset_openCube :
    closure DW ⊆ {x : R3 | ∀ k : Fin 3, |x k| < (20 : ℝ) / 2} := fun x hx k => by
  have h := mem_closedBall_zero_iff.mp (closure_DW_subset_closedBall hx)
  linarith [coord_le_norm x k]

/-- **The AH105b headline is non-vacuous**, for every disc radius `ρ > 0`. -/
theorem rough_jump_constant_calderon_3D_of_two_discs_nonvacuous {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) = 2 ∧ DW = DW ∧ gammaI =ᵐ[volume] gammaI :=
  rough_jump_constant_calderon_3D_of_two_discs (L := 20) (c_min := 1) (C_max := 3)
    (R₁ := 2) (R₂ := 3)
    (k₁ := 2) (k₂ := 2) (c := cI) (r₁ := 1 / 4) (r₂ := 1 / 2) (R' := 9)
    (by norm_num) (by norm_num) measurable_gammaI measurable_gammaI gammaI_bounds gammaI_bounds
    elliptic_gammaI elliptic_gammaI betaW_habConductivityW13 betaW_habConductivityW13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Ω := ball 0 9) (p := pW)
    isOpen_ball ball9_subset_box inter_subset_left inter_subset_left
    (ball_subset_ball (by norm_num)) isOpen_DW.measurableSet isOpen_DW.measurableSet
    regular_DW regular_DW disjoint_closure_DW disjoint_closure_DW isPreconnected_exterior
    isPreconnected_exterior (by rw [norm_pW]; norm_num) (by rw [norm_pW]; norm_num)
    (fun _ hx => gammaI_of_not_mem hx) (fun _ hx => gammaI_of_not_mem hx)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaI_jump hx.1⟩)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaI_jump hx.1⟩)
    (fun _ hx => isCorkscrewAt_DW hx) (fun _ hx => isCorkscrewAt_DW hx)
    coreRegion_witness_nonempty
    bI_habConductivityW13 bI_habConductivityW13 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [norm_cI]; norm_num) ball_subset_DW
    (fun _ hx => gammaI_of_mem hx) (fun _ hx => gammaI_of_mem hx)
    (fun _ hx => bI_eq_one hx) (fun _ hx => bI_eq_one hx)
    isOpen_WI isPreconnected_WI shellI_subset_WI WI_meets_core WI_ae
    isOpen_VK isPreconnected_VK VK_meets_core VK_ae (z := zK) (s := 1 / 10) (by norm_num)
    ballK_subset_DW ballK_far_cI annK_subset_VK holeK
    closure_DW_subset_openCube closure_DW_subset_openCube pSrc_mem pRec_mem hρ
    (fun g h hg hh _ _ => hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num)
      elliptic_gammaI g h hg hh)

/-- Two disjoint discs whose data classes are both nontrivial. -/
theorem two_discs_data_nontrivial {ρ : ℝ} (hρ : 0 < ρ) (hρ5 : ρ ≤ 5) :
    Disjoint (ball pSrc ρ) (ball pRec ρ) ∧
    (∃ g : R3 → ℝ, ContDiff ℝ 2 g ∧ VanishesOnBdryOutside3D 20 (ball pSrc ρ) g ∧ g pSrc = 1) ∧
    ∃ h : R3 → ℝ, ContDiff ℝ 2 h ∧ VanishesOnBdryOutside3D 20 (ball pRec ρ) h ∧ h pRec = 1 :=
  ⟨disjoint_discs hρ5, exists_vanishesOnBdryOutside3D_eq_one isOpen_ball (mem_ball_self hρ),
    exists_vanishesOnBdryOutside3D_eq_one isOpen_ball (mem_ball_self hρ)⟩

end MathlibExt.Analysis.Scattering.TwoPatchRoughJumpWitness3D
