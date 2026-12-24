/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D
public import MathlibExt.Analysis.Scattering.JumpConstantRecoveryWitness3D

/-!
# Witness: the two-patch theorem without clearance, with an inclusion touching the boundary

Every hypothesis of `TwoPatchTouchingJump3D.rough_jump_constant_calderon_3D_two_patch_touching`
holds for the AH102a-K conductivity (rough background `betaW`, cap `D = B(0, 9) ∩ {x₀ > 7}`,
`γ = 2 b` inside with `b` rough) in the cube of side `L = 18`. There the closed cap contains the
point `(9, 0, 0)` of the front face (`touch_mem`), so the clearance hypothesis
`closure D ⊆ {x | ∀ k, |x k| < L / 2}` of AH105b fails (`not_closure_DW_subset_openCube`). The
contact is that single point.

Sources sit on `B((9, 6, 0), ρ)` and receivers on `B((9, -6, 0), ρ)`, any `ρ > 0`; for `ρ ≤ 6` the
two discs are disjoint.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TwoPatchTouchingJumpWitness3D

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

/-! ## Section 1: the cap touches the cube of side `18` -/

theorem mem_openBox3_18 {x : R3} (h : ∀ k, |x k| < 9) : x ∈ openBox3 18 :=
  mem_openBox3_iff.mpr fun k => by linarith [h k]

theorem ball9_subset_openBox3 : ball (0 : R3) 9 ⊆ openBox3 18 := fun x hx =>
  mem_openBox3_18 fun k => (coord_le_norm x k).trans_lt (mem_ball_zero_iff.mp hx)

/-- The contact point `(9, 0, 0)`. -/
def pTouch : R3 := (9 : ℝ) • e0

/-- **The closed cap touches `∂Q₁₈`.** -/
theorem touch_mem : pTouch ∈ closure DW ∩ bdryCube3 18 := by
  refine ⟨?_, fun k => ?_, 0, ?_⟩
  · refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    set t := min (ε / 2) 1 with ht
    have ht0 : 0 < t := lt_min (by positivity) one_pos
    have ht1 : t ≤ 1 := min_le_right _ _
    have hte : t ≤ ε / 2 := min_le_left _ _
    refine ⟨(9 - t) • e0, ⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ?_⟩
    · rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · change 7 < ((9 - t) • e0) 0
      simp only [PiLp.smul_apply, smul_eq_mul, e0_apply_zero]; linarith
    · rw [pTouch, dist_smul_e0, sub_sub_cancel, abs_of_pos ht0]; linarith
  · fin_cases k <;> simp [pTouch, e0] <;> norm_num
  · simp [pTouch, e0]; norm_num

/-- **The clearance hypothesis of AH105b fails here.** -/
theorem not_closure_DW_subset_openCube :
    ¬ closure DW ⊆ {x : R3 | ∀ k : Fin 3, |x k| < (18 : ℝ) / 2} := fun h =>
  not_mem_openBox3_of_bdry touch_mem.2 (mem_openBox3_iff.mpr (h touch_mem.1))

/-! ## Section 2: the region inside the cube -/

/-- The part of `WW` inside the open cube. -/
def WC : Set R3 := {x | 2 < ‖x‖ ∧ x 0 < 7 ∧ ∀ k, |x k| < 9}

theorem isPreconnected_WC : IsPreconnected WC := by
  refine isPreconnected_of_radial (r₁ := 2) (r₂ := 3) (by norm_num) (by norm_num) ?_
    (fun y hy => hy.1) ?_
  · rintro x ⟨hx3, hx2⟩
    have hx3' := mem_ball_zero_iff.mp hx3
    have hx2' : 2 < ‖x‖ := by
      by_contra h; exact hx2 (mem_closedBall_zero_iff.mpr (not_lt.mp h))
    refine ⟨hx2', ?_, fun k => ?_⟩
    · linarith [coord_le_norm x 0, le_abs_self (x 0)]
    · linarith [coord_le_norm x k]
  · rintro y ⟨-, hy, hyb⟩ t ht1 ht2
    have ht0 := pos_of_lt_mul (norm_nonneg y) ht2
    refine ⟨by rw [norm_smul_of_pos ht0]; exact ht2, smul_coord_lt ht0 ht1 hy, fun k => ?_⟩
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
    nlinarith [hyb k, abs_nonneg (y k)]

theorem WC_subset_cubeRegion : WC ⊆ cubeRegion 18 DW DW 2 pW := by
  refine isPreconnected_WC.subset_connectedComponentIn ⟨pW_mem_WW.1, pW_mem_WW.2, fun k => ?_⟩ ?_
  · have h := coord_le_norm pW k
    rw [norm_pW] at h; linarith
  · exact fun x hx => ⟨mem_openBox3_18 hx.2.2, WW_subset_compl ⟨hx.1, hx.2.1⟩⟩

/-- A thin open box running to the front face past the cap, near `x₁ = 6 σ`. -/
def sideTube (σ : ℝ) : Set R3 :=
  {x | 6 < x 0} ∩ {x | x 0 < 9} ∩ {x | 6 * σ - 1 / 5 < x 1} ∩ {x | x 1 < 6 * σ + 1 / 5} ∩
    {x | -(1 / 5) < x 2} ∩ {x | x 2 < 1 / 5}

theorem convex_sideTube (σ : ℝ) : Convex ℝ (sideTube σ) := by
  unfold sideTube
  exact (((((convex_halfSpace_gt (isLinearMap_coord 0) _).inter
    (convex_halfSpace_lt (isLinearMap_coord 0) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 2) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 2) _)

/-- A point `(a, 6 σ, 0)`. -/
def pSide (σ a : ℝ) : R3 := a • e0 + (6 * σ) • e1K

theorem pSide_coords (σ a : ℝ) :
    pSide σ a 0 = a ∧ pSide σ a 1 = 6 * σ ∧ pSide σ a 2 = 0 := by
  simp [pSide, e0, e1K]

theorem pSide_mem_sideTube (σ : ℝ) {a : ℝ} (h6 : 6 < a) (h9 : a < 9) :
    pSide σ a ∈ sideTube σ := by
  obtain ⟨c0, c1, c2⟩ := pSide_coords σ a
  simp only [sideTube, mem_inter_iff, Set.mem_ofPred_eq, c0, c1, c2]
  refine ⟨⟨⟨⟨⟨h6, h9⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith

/-- Points with `x₀ ≥ 7` and `|x₁| ≥ 29/5` are off the closed cap. -/
theorem not_mem_closure_DW_of_side {x : R3} (h0 : 7 ≤ x 0) (h1 : 29 / 5 ≤ |x 1|) :
    x ∉ closure DW := fun hx => by
  have h := mem_closedBall_zero_iff.mp (closure_DW_subset_closedBall hx)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)] at h
  simp only [Real.norm_eq_abs] at h
  rw [sq_abs (x 0)] at h
  nlinarith [sq_nonneg |x 2|]

theorem abs_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : ℝ} (h1 : 6 * σ - 1 / 5 < y)
    (h2 : y < 6 * σ + 1 / 5) : 29 / 5 ≤ |y| ∧ |y| < 9 := by
  rcases hσ with rfl | rfl
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith

theorem sideTube_subset_cubeRegion {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sideTube σ ⊆ cubeRegion 18 DW DW 2 pW := by
  refine subset_cubeRegion_of_meets (convex_sideTube σ).isPreconnected ?_ ?_
  · intro x hx
    simp only [sideTube, mem_inter_iff, Set.mem_ofPred_eq] at hx
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
    obtain ⟨hl, hu⟩ := abs_side hσ h3 h4
    refine ⟨mem_openBox3_18 fun k => ?_, ?_⟩
    · fin_cases k
      · exact abs_lt.mpr ⟨by change -9 < x 0; linarith, h2⟩
      · exact hu
      · exact abs_lt.mpr ⟨by change -9 < x 2; linarith, by change x 2 < 9; linarith⟩
    · have hD : x ∉ closure DW := by
        rcases lt_or_ge (x 0) 7 with h | h
        · exact not_mem_closure_DW_of_coord h
        · exact not_mem_closure_DW_of_side h hl
      rintro ((h | h) | h)
      · exact hD h
      · exact hD h
      · have := mem_closedBall_zero_iff.mp h
        linarith [coord_le_norm x 1]
  · refine ⟨pSide σ (13 / 2), pSide_mem_sideTube σ (by norm_num) (by norm_num),
      WC_subset_cubeRegion ?_⟩
    obtain ⟨c0, c1, c2⟩ := pSide_coords σ (13 / 2)
    obtain ⟨hl, hu⟩ := abs_side hσ (y := 6 * σ) (by linarith) (by linarith)
    refine ⟨?_, by rw [c0]; norm_num, fun k => ?_⟩
    · have := coord_le_norm (pSide σ (13 / 2)) 1
      rw [c1] at this; linarith
    · fin_cases k
      · change |pSide σ (13 / 2) 0| < 9
        rw [c0]; norm_num [abs_of_pos]
      · change |pSide σ (13 / 2) 1| < 9
        rw [c1]; exact hu
      · change |pSide σ (13 / 2) 2| < 9
        rw [c2]; norm_num

/-! ## Section 3: the patch centres -/

theorem side_mem_bdry {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : pSide σ 9 ∈ bdryCube3 18 := by
  obtain ⟨c0, c1, c2⟩ := pSide_coords σ 9
  obtain ⟨-, hu⟩ := abs_side hσ (y := 6 * σ) (by linarith) (by linarith)
  refine ⟨fun k => ?_, 0, ?_⟩
  · fin_cases k
    · change |pSide σ 9 0| ≤ 18 / 2
      rw [c0]; norm_num [abs_of_pos]
    · change |pSide σ 9 1| ≤ 18 / 2
      rw [c1]; linarith
    · change |pSide σ 9 2| ≤ 18 / 2
      rw [c2]; norm_num
  · rw [c0]; norm_num [abs_of_pos]

theorem side_not_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : pSide σ 9 ∉ closure DW ∪ closure DW := by
  obtain ⟨c0, c1, -⟩ := pSide_coords σ 9
  obtain ⟨hl, -⟩ := abs_side hσ (y := 6 * σ) (by linarith) (by linarith)
  rw [union_self]
  exact not_mem_closure_DW_of_side (by rw [c0]; norm_num) (by rw [c1]; exact hl)

theorem side_mem_closure {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    pSide σ 9 ∈ closure (cubeRegion 18 DW DW 2 pW) := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  set t := min (ε / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hte : t ≤ ε / 2 := min_le_left _ _
  refine ⟨pSide σ (9 - t), sideTube_subset_cubeRegion hσ
    (pSide_mem_sideTube σ (by linarith) (by linarith)), ?_⟩
  rw [pSide, pSide, dist_add_right, dist_smul_e0, sub_sub_cancel, abs_of_pos ht0]
  linarith

/-- For `ρ ≤ 6` the two discs are disjoint. -/
theorem disjoint_side_discs {ρ : ℝ} (hρ : ρ ≤ 6) :
    Disjoint (ball (pSide 1 9) ρ) (ball (pSide (-1) 9) ρ) := by
  refine Set.disjoint_left.mpr fun x h1 h2 => ?_
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h1' := (coord_le_norm (x - pSide 1 9) 1).trans_lt h1
  have h2' := (coord_le_norm (x - pSide (-1) 9) 1).trans_lt h2
  rw [PiLp.sub_apply, (pSide_coords _ _).2.1] at h1' h2'
  linarith [(abs_lt.mp h1').1, (abs_lt.mp h2').2]

/-! ## Section 4: the connecting sets meet the region -/

/-- `bI` is `1` off `B(0, 17/2)`. -/
theorem bI_habConductivityW13_eighteen : HabConductivityW13 bI dbI 1 (5 / 4) (17 / 2) where
  meas := bI_habConductivityW13.meas
  meas_grad := bI_habConductivityW13.meas_grad
  pos := one_pos
  lower := bI_habConductivityW13.lower
  upper := bI_habConductivityW13.upper
  out := fun x hx => bI_eq_one (by
    have := norm_sub_norm_le x cI
    rw [norm_cI] at this; rw [dist_eq_norm]; linarith)
  out_grad := fun x hx => by
    have h : 1 ≤ ‖(4 : ℝ) • (x - cI)‖ := by
      have := norm_sub_norm_le x cI
      rw [norm_cI] at this
      rw [norm_four_smul, dist_eq_norm]; linarith
    simp [dbI, dphiW_eq_zero h]
  grad3 := bI_habConductivityW13.grad3
  weak := bI_habConductivityW13.weak

theorem elliptic_gammaI_eighteen : IsMeasurableAnisoElliptic 18 1 3 (isoMat3 gammaI) :=
  isMeasurableAnisoElliptic_isoMat3 measurable_gammaI.aestronglyMeasurable
    (Eventually.of_forall gammaI_bounds)

/-- Points of `B(0, 9)` with `6 < x₀ < 7` lie in the region. -/
theorem mem_cubeRegion_of_ball {x : R3} (hx : ‖x‖ < 9) (h6 : 6 < x 0) (h7 : x 0 < 7) :
    x ∈ cubeRegion 18 DW DW 2 pW :=
  WC_subset_cubeRegion ⟨by linarith [coord_le_norm x 0, le_abs_self (x 0)], h7,
    fun k => (coord_le_norm x k).trans_lt hx⟩

theorem WI_meets_region : (WI ∩ cubeRegion 18 DW DW 2 pW).Nonempty := by
  have h := smul_e0_mem_tubeI (t := 13 / 2) (by norm_num) (by norm_num)
  refine ⟨_, subset_union_right h, mem_cubeRegion_of_ball (norm_lt_nine_of_tube h) ?_ ?_⟩ <;>
  · simp only [PiLp.smul_apply, smul_eq_mul, e0_apply_zero]; norm_num

theorem WI_ae_region : ∀ᵐ x ∂volume, x ∈ WI → x ∉ cubeRegion 18 DW DW 2 pW →
    x ∈ DW ∧ 1 / 4 ≤ dist x cI := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr volume_face) fun x hx7 hxW hxc => ?_
  have hx7' : x 0 ≠ 7 := hx7
  rcases hxW with hs | ht
  · exact ⟨ball_subset_DW hs.1, le_of_lt (not_le.mp fun h => hs.2 (mem_closedBall.mpr h))⟩
  · have ht' := ht
    simp only [tubeI, mem_inter_iff, Set.mem_ofPred_eq] at ht'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
    rcases lt_or_gt_of_ne hx7' with hlt | hgt
    · exact (hxc (mem_cubeRegion_of_ball (norm_lt_nine_of_tube ht) h1 hlt)).elim
    · refine ⟨⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_tube ht), hgt⟩, ?_⟩
      have h := coord_le_norm (x - cI) 0
      have hc0 : (x - cI) 0 = x 0 - 8 := by simp [cI, e0_apply_zero]
      rw [hc0, abs_of_neg (by linarith), ← dist_eq_norm] at h
      linarith

theorem VK_meets_region : (VK ∩ cubeRegion 18 DW DW 2 pW).Nonempty := by
  have h := zK_sub_mem_tubeK (t := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨_, subset_union_right h, mem_cubeRegion_of_ball (norm_lt_nine_of_tubeK h) ?_ ?_⟩ <;>
  · rw [(zK_sub_coords _).1]; norm_num

theorem VK_ae_region : ∀ᵐ x ∂volume, x ∈ VK → x ∉ cubeRegion 18 DW DW 2 pW →
    x ∈ DW ∧ 1 / 4 ≤ dist x cI := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr volume_face) fun x hx7 hxV hxc => ?_
  have hx7' : x 0 ≠ 7 := hx7
  rcases hxV with ha | ht
  · exact ⟨ballK_subset_DW ha.1, ballK_far_cI x ha.1⟩
  · have ht' := ht
    simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq] at ht'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
    rcases lt_or_gt_of_ne hx7' with hlt | hgt
    · exact (hxc (mem_cubeRegion_of_ball (norm_lt_nine_of_tubeK ht) h1 hlt)).elim
    · exact ⟨⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_tubeK ht), hgt⟩,
        quarter_le_dist_cI (by linarith)⟩

/-! ## Section 5: the headline is non-vacuous -/

/-- **The headline is non-vacuous with an inclusion touching `∂Q_L`**, for every disc radius
`ρ > 0`: `L = 18`, discs at `(9, ±6, 0)`, the cap touching the front face at `(9, 0, 0)`. -/
theorem rough_jump_constant_calderon_3D_two_patch_touching_nonvacuous {ρ : ℝ} (hρ : 0 < ρ) :
    (2 : ℝ) = 2 ∧ DW = DW ∧ gammaI =ᵐ[volume] gammaI :=
  rough_jump_constant_calderon_3D_two_patch_touching (L := 18) (c_min := 1) (C_max := 3)
    (R₁ := 2) (R₂ := 3)
    (k₁ := 2) (k₂ := 2) (c := cI) (r₁ := 1 / 4) (r₂ := 1 / 2) (R' := 17 / 2)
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
    (by norm_num) (by norm_num) (by rw [norm_cI]; norm_num) ball_subset_DW
    (fun _ hx => gammaI_of_mem hx) (fun _ hx => gammaI_of_mem hx)
    (fun _ hx => bI_eq_one hx) (fun _ hx => bI_eq_one hx)
    isOpen_WI isPreconnected_WI shellI_subset_WI WI_meets_region WI_ae_region
    isOpen_VK isPreconnected_VK VK_meets_region VK_ae_region (z := zK) (s := 1 / 10)
    (by norm_num) ballK_subset_DW ballK_far_cI annK_subset_VK holeK
    (UD := ball (pSide 1 9) ρ) (UN := ball (pSide (-1) 9) ρ) isOpen_ball isOpen_ball
    (mem_ball_self hρ) (side_mem_bdry (.inl rfl)) (side_mem_closure (.inl rfl))
    (side_not_mem (.inl rfl)) (mem_ball_self hρ) (side_mem_bdry (.inr rfl))
    (side_mem_closure (.inr rfl)) (side_not_mem (.inr rfl))
    (fun g h hg hh _ _ => hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num)
      elliptic_gammaI_eighteen g h hg hh)

/-- Two disjoint discs whose data classes are both nontrivial. -/
theorem two_side_discs_data_nontrivial {ρ : ℝ} (hρ : 0 < ρ) (hρ6 : ρ ≤ 6) :
    Disjoint (ball (pSide 1 9) ρ) (ball (pSide (-1) 9) ρ) ∧
    (∃ g : R3 → ℝ, ContDiff ℝ 2 g ∧
      VanishesOnBdryOutside3D 18 (ball (pSide 1 9) ρ) g ∧ g (pSide 1 9) = 1) ∧
    ∃ h : R3 → ℝ, ContDiff ℝ 2 h ∧
      VanishesOnBdryOutside3D 18 (ball (pSide (-1) 9) ρ) h ∧ h (pSide (-1) 9) = 1 :=
  ⟨disjoint_side_discs hρ6, exists_vanishesOnBdryOutside3D_eq_one isOpen_ball (mem_ball_self hρ),
    exists_vanishesOnBdryOutside3D_eq_one isOpen_ball (mem_ball_self hρ)⟩

end MathlibExt.Analysis.Scattering.TwoPatchTouchingJumpWitness3D
