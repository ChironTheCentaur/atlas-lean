/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
public import MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D

/-!
# AH102a-K witness: the jump-constant theorem is non-vacuous

Every hypothesis of `JumpConstantRecovery3D.rough_jump_constant_calderon_3D` holds for the AH102a
witness (`RoughJumpInteriorWitness3D`: rough background `betaW`, cap `D = B(0,9) ∩ {x₀ > 7}`,
`γ = 2 b` inside with `b` rough near `c = 8 e₀`), with `k₁ = k₂ = 2`, and:

* the collar ball centre `z = (8, 2, 0)`, `s = 1/10` (`B(z, 2/5)` lies in the cap, at distance
  `> 1/4` from `c`);
* the connecting set `V' = (B(z, 2/5) \ B̄(z, 1/10)) ∪ T'`, `T'` a thin open box along the line
  `x₁ = 2, x₂ = 0` from `x₀ = 6` (outside the cap) to `x₀ = 77/10` (inside, short of `B(z, 1/10)`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.JumpConstantRecoveryWitness3D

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

/-! ## Section 1: the collar ball -/

/-- The second unit vector. -/
def e1K : R3 := EuclideanSpace.single 1 1

/-- The collar ball centre `(8, 2, 0)`. -/
def zK : R3 := (8 : ℝ) • e0 + (2 : ℝ) • e1K

theorem zK_zero : zK 0 = 8 := by simp [zK, e0, e1K]

theorem zK_one : zK 1 = 2 := by simp [zK, e0, e1K]

theorem zK_two : zK 2 = 0 := by simp [zK, e0, e1K]

theorem cI_one : cI 1 = 0 := by simp [cI, e0]

/-- Coordinates of a point near `z`. -/
theorem coords_of_dist {x : R3} {ρ : ℝ} (hx : dist x zK < ρ) :
    |x 0 - 8| < ρ ∧ |x 1 - 2| < ρ ∧ |x 2| < ρ := by
  rw [dist_eq_norm] at hx
  have h0 := coord_le_norm (x - zK) 0
  have h1 := coord_le_norm (x - zK) 1
  have h2 := coord_le_norm (x - zK) 2
  simp only [PiLp.sub_apply, zK_zero, zK_one, zK_two, sub_zero] at h0 h1 h2
  exact ⟨h0.trans_lt hx, h1.trans_lt hx, h2.trans_lt hx⟩

theorem norm_lt_nine_of_coords {x : R3} (h0 : x 0 < 17 / 2) (h0' : 0 < x 0) (h1 : |x 1| < 5 / 2)
    (h2 : |x 2| < 1 / 2) : ‖x‖ < 9 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  nlinarith

/-- `B(z, 2/5)` lies in the cap. -/
theorem ballK_subset_DW : ball zK (4 * (1 / 10)) ⊆ DW := by
  intro x hx
  obtain ⟨h0, h1, h2⟩ := coords_of_dist (mem_ball.mp hx)
  have h0' := abs_lt.mp h0
  have h1' := abs_lt.mp h1
  refine ⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_coords (by linarith) (by linarith)
    (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)), ?_⟩
  change 7 < x 0
  linarith

/-- Points with `x₁ > 1/4` are at distance `> 1/4` from `c = 8 e₀`. -/
theorem quarter_le_dist_cI {x : R3} (h : 1 / 4 ≤ x 1) : 1 / 4 ≤ dist x cI := by
  have := coord_le_norm (x - cI) 1
  rw [← dist_eq_norm] at this
  simp only [PiLp.sub_apply, cI_one, sub_zero] at this
  linarith [le_abs_self (x 1)]

theorem ballK_far_cI : ∀ x ∈ ball zK (4 * (1 / 10)), 1 / 4 ≤ dist x cI := fun x hx => by
  obtain ⟨-, h1, -⟩ := coords_of_dist (mem_ball.mp hx)
  exact quarter_le_dist_cI (by linarith [(abs_lt.mp h1).1])

/-! ## Section 2: the connecting set `V'` -/

/-- The annulus around `z`. -/
def annK : Set R3 := ball zK (4 * (1 / 10)) \ closedBall zK (1 / 10)

/-- A thin open box from outside the cap to the annulus. -/
def tubeK : Set R3 :=
  {x | 6 < x 0} ∩ {x | x 0 < 77 / 10} ∩ {x | 39 / 20 < x 1} ∩ {x | x 1 < 41 / 20} ∩
    {x | -(1 / 20) < x 2} ∩ {x | x 2 < 1 / 20}

def VK : Set R3 := annK ∪ tubeK

theorem isOpen_tubeK : IsOpen tubeK := by
  unfold tubeK
  refine (((((isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt (continuous_coord 0) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_coord 1))).inter
    (isOpen_lt (continuous_coord 1) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_coord 2))).inter
    (isOpen_lt (continuous_coord 2) continuous_const)

theorem convex_tubeK : Convex ℝ tubeK := by
  unfold tubeK
  exact (((((convex_halfSpace_gt (isLinearMap_coord 0) _).inter
    (convex_halfSpace_lt (isLinearMap_coord 0) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 2) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 2) _)

theorem isOpen_VK : IsOpen VK := (isOpen_ball.sdiff isClosed_closedBall).union isOpen_tubeK

theorem annK_eq :
    annK = (fun y => y + zK) '' (ball (0 : R3) (4 * (1 / 10)) \ closedBall 0 (1 / 10)) := by
  ext x
  simp only [annK, Set.image_add_right, mem_preimage, Set.mem_sdiff, mem_ball, mem_closedBall,
    dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]

theorem isPreconnected_annK : IsPreconnected annK := by
  rw [annK_eq]
  exact (isPreconnected_shell (by norm_num)).image _
    (continuous_id.add continuous_const).continuousOn

/-- The point `z - t e₀`. -/
theorem zK_sub_coords (t : ℝ) :
    (zK - t • e0) 0 = 8 - t ∧ (zK - t • e0) 1 = 2 ∧ (zK - t • e0) 2 = 0 := by
  simp [zK_zero, zK_one, zK_two, e0]

theorem zK_sub_mem_tubeK {t : ℝ} (h1 : 3 / 10 < t) (h2 : t < 2) : zK - t • e0 ∈ tubeK := by
  obtain ⟨c0, c1, c2⟩ := zK_sub_coords t
  simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq, c0, c1, c2]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> norm_num <;> linarith

theorem dist_zK_sub (t : ℝ) (ht : 0 ≤ t) : dist (zK - t • e0) zK = t := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_e0, Real.norm_eq_abs,
    abs_of_nonneg ht, mul_one]

theorem q_mem_annK : zK - (7 / 20 : ℝ) • e0 ∈ annK := by
  refine ⟨mem_ball.mpr ?_, fun h => ?_⟩
  · rw [dist_zK_sub _ (by norm_num)]; norm_num
  · rw [mem_closedBall, dist_zK_sub _ (by norm_num)] at h; norm_num at h

theorem isPreconnected_VK : IsPreconnected VK :=
  IsPreconnected.union (zK - (7 / 20 : ℝ) • e0) q_mem_annK
    (zK_sub_mem_tubeK (by norm_num) (by norm_num)) isPreconnected_annK
    convex_tubeK.isPreconnected

theorem annK_subset_VK : ball zK (4 * (1 / 10)) \ closedBall zK (1 / 10) ⊆ VK :=
  subset_union_left

theorem VK_meets_core : (VK ∩ coreRegion DW DW 2 pW).Nonempty := by
  refine ⟨zK - (3 / 2 : ℝ) • e0,
    subset_union_right (zK_sub_mem_tubeK (by norm_num) (by norm_num)),
    WW_subset_coreRegion ⟨?_, ?_⟩⟩
  · have := coord_le_norm (zK - (3 / 2 : ℝ) • e0) 0
    rw [(zK_sub_coords _).1] at this
    norm_num at this; linarith
  · rw [(zK_sub_coords _).1]; norm_num

/-- `B(z, 1/10)` misses `V'`. -/
theorem holeK : Disjoint (ball zK (1 / 10)) VK := by
  refine Set.disjoint_left.mpr fun x hx hV => ?_
  rcases hV with ha | ht
  · exact ha.2 (ball_subset_closedBall hx)
  · obtain ⟨h0, -, -⟩ := coords_of_dist (mem_ball.mp hx)
    simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq] at ht
    have := (abs_lt.mp h0).1
    linarith [ht.1.1.1.1.2]

theorem norm_lt_nine_of_tubeK {x : R3} (hx : x ∈ tubeK) : ‖x‖ < 9 := by
  simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq] at hx
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
  exact norm_lt_nine_of_coords (by linarith) (by linarith)
    (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Off the outer region, `V'` lies (a.e.) in `D \ B(c, 1/4)`. -/
theorem VK_ae : ∀ᵐ x ∂volume, x ∈ VK → x ∉ coreRegion DW DW 2 pW →
    x ∈ DW ∧ 1 / 4 ≤ dist x cI := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr volume_face) fun x hx7 hxV hxc => ?_
  have hx7' : x 0 ≠ 7 := hx7
  rcases hxV with ha | ht
  · exact ⟨ballK_subset_DW ha.1, ballK_far_cI x ha.1⟩
  · have ht' := ht
    simp only [tubeK, mem_inter_iff, Set.mem_ofPred_eq] at ht'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
    rcases lt_or_gt_of_ne hx7' with hlt | hgt
    · refine (hxc (WW_subset_coreRegion ⟨?_, hlt⟩)).elim
      have := coord_le_norm x 0
      rw [abs_of_pos (by linarith)] at this; linarith
    · exact ⟨⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_tubeK ht), hgt⟩,
        quarter_le_dist_cI (by linarith)⟩

/-! ## Section 3: the headline is non-vacuous -/

/-- **The AH102a-K headline is non-vacuous.** Every hypothesis of
`rough_jump_constant_calderon_3D` holds for `γ₁ = γ₂ = gammaI` (rough background, cap inclusion,
`= 2 b` inside with `b` rough), `k₁ = k₂ = 2`, the AH102a connecting set `WI`, the collar ball
`B(z, 2/5)`, `z = (8, 2, 0)`, `s = 1/10`, and `V' = VK`. -/
theorem rough_jump_constant_calderon_3D_nonvacuous :
    (2 : ℝ) = 2 ∧ DW = DW ∧ gammaI =ᵐ[volume] gammaI :=
  rough_jump_constant_calderon_3D (L := 20) (c_min := 1) (C_max := 3) (R₁ := 2) (R₂ := 3)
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
    (hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num) elliptic_gammaI)

end MathlibExt.Analysis.Scattering.JumpConstantRecoveryWitness3D
