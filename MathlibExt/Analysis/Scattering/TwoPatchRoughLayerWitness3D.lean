/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwoPatchRoughLayer3D
public import MathlibExt.Analysis.Scattering.TwoPatchTouchingJumpWitness3D

/-!
# Witness: the two-patch theorem with a layer that is not Lipschitz

Every hypothesis of `TwoPatchRoughLayer3D.rough_jump_constant_calderon_3D_two_patch_rough_layer`
holds for the conductivity `gammaI` of `TwoPatchTouchingJumpWitness3D` in the cube of side `18`,
with the unknown ball centred at `c = (8, -1/4, 0)` and `r₁ = 1/8`. The singular point `(8, 0, 0)`
of the interior factor is then in the layer, and in the connecting set `W`. On `B((8,0,0), 1/8)`,
which lies in `D \ B(c, 1/8)` and in `W`, the conductivity is not Lipschitz
(`layer_not_lipschitz`), so the constant-layer hypothesis fails for this choice
(`layer_not_constant`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TwoPatchRoughLayerWitness3D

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
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D (openBox3 openBox3_subset)
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D
open MathlibExt.Analysis.Scattering.TwoPatchTouchingJumpWitness3D
open MathlibExt.Analysis.Scattering.TwoPatchRoughLayer3D

/-! ## Section 1: the unknown ball beside the singular point -/

/-- The centre `(8, -1/4, 0)`. -/
def cL : R3 := (8 : ℝ) • e0 + (-(1 / 4) : ℝ) • e1K

theorem cL_coords : cL 0 = 8 ∧ cL 1 = -(1 / 4) ∧ cL 2 = 0 := by
  simp [cL, e0, e1K]

theorem norm_e1K : ‖e1K‖ = 1 := by simp [e1K]

theorem dist_cI_cL : dist cI cL = 1 / 4 := by
  rw [dist_eq_norm, cL, cI, sub_add_cancel_left, norm_neg, norm_smul, norm_e1K]
  norm_num

theorem norm_cL_le : ‖cL‖ ≤ 33 / 4 := by
  have h := norm_le_norm_add_norm_sub' cL cI
  rw [norm_cI, ← dist_eq_norm, dist_comm, dist_cI_cL] at h
  linarith

/-- Points far from `c` in one coordinate are far from `c`. -/
theorem le_dist_cL {x : R3} (k : Fin 3) {a : ℝ} (h : a ≤ |x k - cL k|) : a ≤ dist x cL := by
  have := coord_le_norm (x - cL) k
  rw [← dist_eq_norm, PiLp.sub_apply] at this
  exact h.trans this

theorem ballL_subset_DW : ball cL (1 / 2) ⊆ DW := fun x hx => by
  rw [mem_ball] at hx
  have h0 := (coord_le_norm (x - cL) 0).trans_lt (dist_eq_norm x cL ▸ hx)
  rw [PiLp.sub_apply, cL_coords.1] at h0
  have hn := norm_le_norm_add_norm_sub' x cL
  rw [← dist_eq_norm] at hn
  refine ⟨mem_ball_zero_iff.mpr (by linarith [norm_cL_le]), ?_⟩
  change 7 < x 0
  linarith [(abs_lt.mp h0).1]

/-! ## Section 2: the connecting sets -/

/-- The shell around `c`. It contains the singular point `(8, 0, 0)`. -/
def shellL : Set R3 := ball cL (1 / 2) \ closedBall cL (1 / 8)

/-- The shell together with the thin box across the flat face. -/
def WL : Set R3 := shellL ∪ tubeI

theorem isOpen_WL : IsOpen WL :=
  (isOpen_ball.sdiff isClosed_closedBall).union isOpen_tubeI

theorem shellL_eq :
    shellL = (fun y => y + cL) '' (ball (0 : R3) (1 / 2) \ closedBall 0 (1 / 8)) := by
  ext x
  simp only [shellL, Set.image_add_right, mem_preimage, Set.mem_sdiff, mem_ball, mem_closedBall,
    dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]

theorem isPreconnected_shellL : IsPreconnected shellL := by
  rw [shellL_eq]
  exact (isPreconnected_shell (by norm_num)).image _
    (continuous_id.add continuous_const).continuousOn

theorem q_mem_shellL : (153 / 20 : ℝ) • e0 ∈ shellL := by
  have h1 : dist ((153 / 20 : ℝ) • e0) cL ^ 2 = 37 / 200 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [cL_coords, PiLp.smul_apply, smul_eq_mul, e0_apply_zero, e0_one, e0_two,
      Real.dist_eq, sq_abs]
    norm_num
  have h0 : 0 ≤ dist ((153 / 20 : ℝ) • e0) cL := dist_nonneg
  refine ⟨mem_ball.mpr ?_, fun h => ?_⟩
  · nlinarith
  · rw [mem_closedBall] at h
    nlinarith

theorem isPreconnected_WL : IsPreconnected WL :=
  IsPreconnected.union ((153 / 20 : ℝ) • e0) q_mem_shellL
    (smul_e0_mem_tubeI (by norm_num) (by norm_num)) isPreconnected_shellL
    convex_tubeI.isPreconnected

theorem WL_meets_region : (WL ∩ cubeRegion 18 DW DW 2 pW).Nonempty := by
  have h := smul_e0_mem_tubeI (t := 13 / 2) (by norm_num) (by norm_num)
  refine ⟨_, subset_union_right h, mem_cubeRegion_of_ball (norm_lt_nine_of_tube h) ?_ ?_⟩ <;>
  · simp only [PiLp.smul_apply, smul_eq_mul, e0_apply_zero]; norm_num

theorem WL_ae_region : ∀ᵐ x ∂volume, x ∈ WL → x ∉ cubeRegion 18 DW DW 2 pW →
    x ∈ DW ∧ 1 / 8 ≤ dist x cL := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr volume_face) fun x hx7 hxW hxc => ?_
  have hx7' : x 0 ≠ 7 := hx7
  rcases hxW with hs | ht
  · exact ⟨ballL_subset_DW hs.1, le_of_lt (not_le.mp fun h => hs.2 (mem_closedBall.mpr h))⟩
  · have ht' := ht
    simp only [tubeI, mem_inter_iff, Set.mem_ofPred_eq] at ht'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
    rcases lt_or_gt_of_ne hx7' with hlt | hgt
    · exact (hxc (mem_cubeRegion_of_ball (norm_lt_nine_of_tube ht) h1 hlt)).elim
    · refine ⟨⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_tube ht), hgt⟩, le_dist_cL 0 ?_⟩
      rw [cL_coords.1, abs_of_neg (by linarith)]
      linarith

theorem ballK_far_cL : ∀ x ∈ ball zK (4 * (1 / 10)), 1 / 8 ≤ dist x cL := fun x hx => by
  obtain ⟨-, h1, -⟩ := coords_of_dist (mem_ball.mp hx)
  have h1' := (abs_lt.mp h1).1
  refine le_dist_cL 1 ?_
  rw [cL_coords.2.1]
  exact le_trans (by linarith) (le_abs_self _)

theorem VK_ae_region_cL : ∀ᵐ x ∂volume, x ∈ VK → x ∉ cubeRegion 18 DW DW 2 pW →
    x ∈ DW ∧ 1 / 8 ≤ dist x cL := by
  filter_upwards [VK_ae_region] with x hx hxV hxc
  refine ⟨(hx hxV hxc).1, ?_⟩
  rcases hxV with ha | ht
  · exact ballK_far_cL x ha.1
  · simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq] at ht
    refine le_dist_cL 1 ?_
    rw [cL_coords.2.1]
    exact le_trans (by linarith [ht.1.1.1.2]) (le_abs_self _)

/-! ## Section 3: the layer is rough -/

/-- The ball `B((8,0,0), 1/8)` lies in the layer and in the connecting set. -/
theorem ball_cI_subset_layer :
    ball cI (1 / 8) ⊆ {x | x ∈ DW ∧ 1 / 8 ≤ dist x cL} ∩ WL := fun x hx => by
  rw [mem_ball] at hx
  have h1 : 1 / 8 < dist x cL := by
    have := dist_triangle_left cI cL x
    rw [dist_cI_cL] at this; linarith
  have h2 : dist x cL < 1 / 2 := by
    have := dist_triangle x cI cL
    rw [dist_cI_cL] at this; linarith
  exact ⟨⟨ballL_subset_DW (mem_ball.mpr h2), h1.le⟩,
    Or.inl ⟨mem_ball.mpr h2, fun h => absurd (mem_closedBall.mp h) (not_le.mpr h1)⟩⟩

/-- **The conductivity is not Lipschitz in the layer**, with any constant. -/
theorem layer_not_lipschitz (K : ℝ) :
    ∃ x y : R3, x ∈ ball cI (1 / 8) ∧ y ∈ ball cI (1 / 8) ∧
      K * dist x y < |gammaI x - gammaI y| := by
  obtain ⟨z, -, hz⟩ := exists_steep_betaW (max 1 (K / 8))
  have hb : ∀ y, 1 ≤ betaW y ∧ betaW y ≤ 5 / 4 := fun y =>
    ⟨betaW_habConductivityW13.lower y, betaW_habConductivityW13.upper y⟩
  have hz4 : ‖z‖ < 1 / 4 := by
    have h1 : |betaW z - betaW 0| ≤ 1 / 4 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hb z).2, (hb 0).1], by linarith [(hb z).1, (hb 0).2]⟩
    have h2 : 1 * ‖z‖ ≤ max 1 (K / 8) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
    linarith
  have hzK : K / 8 * ‖z‖ < |betaW z - betaW 0| :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)).trans_lt hz
  set x : R3 := cI + (1 / 4 : ℝ) • z with hxdef
  have hxc : dist x cI = ‖z‖ / 4 := by
    simp only [x, dist_eq_norm, add_sub_cancel_left, norm_smul]; norm_num; ring
  have hx4 : (4 : ℝ) • (x - cI) = z := by
    simp only [x, add_sub_cancel_left, smul_smul]; norm_num
  have hxb : x ∈ ball cI (1 / 8) := mem_ball.mpr (by rw [hxc]; linarith)
  have hcb : cI ∈ ball cI (1 / 8) := mem_ball_self (by norm_num)
  refine ⟨x, cI, hxb, hcb, ?_⟩
  rw [gammaI_of_mem (ball_cI_subset_layer hxb).1.1, gammaI_of_mem (ball_cI_subset_layer hcb).1.1,
    bI, bI, hx4, sub_self, smul_zero, hxc, ← mul_sub, abs_mul, abs_two]
  linarith

/-- The interior factor is not constant in the layer, so the constant-layer hypothesis of
`TwoPatchTouchingJump3D` fails for this ball. -/
theorem layer_not_constant : ¬ ∀ x, 1 / 8 ≤ dist x cL → bI x = 1 := fun h => by
  obtain ⟨x, y, hx, hy, hxy⟩ := layer_not_lipschitz 0
  have hx' := ball_cI_subset_layer hx
  have hy' := ball_cI_subset_layer hy
  rw [gammaI_of_mem hx'.1.1, gammaI_of_mem hy'.1.1, h x hx'.1.2, h y hy'.1.2] at hxy
  simp at hxy

/-! ## Section 4: the headline is non-vacuous -/

/-- **The headline is non-vacuous with a rough layer**, for every disc radius `ρ > 0`: `L = 18`,
discs at `(9, ±6, 0)`, the cap touching the front face, and the singular point `(8, 0, 0)` of the
interior in the layer. -/
theorem rough_jump_constant_calderon_3D_two_patch_rough_layer_nonvacuous {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) = 2 ∧ DW = DW ∧ gammaI =ᵐ[volume] gammaI :=
  rough_jump_constant_calderon_3D_two_patch_rough_layer (L := 18) (c_min := 1) (C_max := 3)
    (R₁ := 2) (R₂ := 3)
    (k₁ := 2) (k₂ := 2) (c := cL) (r₁ := 1 / 8) (r₂ := 1 / 2) (R' := 17 / 2)
    (by norm_num) (by norm_num) measurable_gammaI measurable_gammaI gammaI_bounds gammaI_bounds
    elliptic_gammaI_eighteen elliptic_gammaI_eighteen betaW_habConductivityW13
    betaW_habConductivityW13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Ω := ball 0 9) (p := pW)
    isOpen_ball (ball9_subset_openBox3.trans (openBox3_subset 18)) inter_subset_left
    inter_subset_left
    (ball_subset_ball (by norm_num)) isOpen_DW.measurableSet isOpen_DW.measurableSet
    regular_DW regular_DW disjoint_closure_DW disjoint_closure_DW isPreconnected_exterior
    isPreconnected_exterior (by rw [norm_pW]; norm_num) (by rw [norm_pW]; norm_num)
    (fun _ hx => gammaI_of_not_mem hx) (fun _ hx => gammaI_of_not_mem hx)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaI_jump hx.1⟩)
    (fun _ _ => ⟨1, one_pos, 1, one_pos, 1, Or.inl rfl, fun _ hx => gammaI_jump hx.1⟩)
    (fun _ hx => isCorkscrewAt_DW hx) (fun _ hx => isCorkscrewAt_DW hx)
    bI_habConductivityW13_eighteen bI_habConductivityW13_eighteen (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith [norm_cL_le]) ballL_subset_DW
    (fun _ hx => gammaI_of_mem hx) (fun _ hx => gammaI_of_mem hx)
    (fun _ _ => rfl)
    isOpen_WL isPreconnected_WL subset_union_left WL_meets_region WL_ae_region
    isOpen_VK isPreconnected_VK VK_meets_region VK_ae_region_cL (z := zK) (s := 1 / 10)
    (by norm_num) ballK_subset_DW ballK_far_cL annK_subset_VK holeK
    (UD := ball (pSide 1 9) ρ) (UN := ball (pSide (-1) 9) ρ) isOpen_ball isOpen_ball
    (mem_ball_self hρ) (side_mem_bdry (.inl rfl)) (side_mem_closure (.inl rfl))
    (side_not_mem (.inl rfl)) (mem_ball_self hρ) (side_mem_bdry (.inr rfl))
    (side_mem_closure (.inr rfl)) (side_not_mem (.inr rfl))
    (fun g h hg hh _ _ => hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num)
      elliptic_gammaI_eighteen g h hg hh)

end MathlibExt.Analysis.Scattering.TwoPatchRoughLayerWitness3D
