/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D
public import MathlibExt.Analysis.Scattering.RoughJumpWitness3D

/-!
# AH102a witness: the interior theorem is non-vacuous, with a conductivity rough inside `D`

Every hypothesis of `RoughJumpInteriorCalderon3D.rough_jump_interior_calderon_3D` holds for:

* the rough background `β = betaW = 1 + ψ |x|^{1/2} / 4` of `RoughJumpWitness3D` (not Lipschitz);
* the cap inclusion `D = B(0,9) ∩ {x₀ > 7}` of `RoughJumpWitness3D`;
* inside `D`: `γ = 2 b`, `b(x) = β(4 (x - c))`, `c = 8 e₀`. So `b` is a Haberman `W^{1,3}`
  conductivity equal to `1` off `B(c, 1/4)`, and `γ` is rough (not Lipschitz) inside `D`:
  `γ(c + t e₀) - γ(c) = √(4t) / 2` for small `t`;
* the connecting set `W = (B(c,1/2) \ B̄(c,1/4)) ∪ T` with `T` a thin open box crossing the flat
  face `x₀ = 7` of the cap (the face is a null set, which is all the Runge step needs).

The scaled roughness needs `hasWeakGrad_affine` (weak gradients under `x ↦ a (x - c)`) and
`memLp_comp_affine` (`L^p` under the same map).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D

open MeasureTheory Filter Topology Metric Set Module
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovTopology3D (isPreconnected_shell)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D

/-! ## Section 1: weak gradients and `L^p` under an affine change of variables -/

/-- The affine map `x ↦ a (x - c)` pushes Lebesgue measure to a constant multiple of itself. -/
theorem map_affine_volume {a : ℝ} (ha : a ≠ 0) (c : R3) :
    Measure.map (fun x : R3 => a • (x - c)) volume =
      ENNReal.ofReal |(a ^ finrank ℝ R3)⁻¹| • volume := by
  have h : (fun x : R3 => a • (x - c)) = (fun y => a • y) ∘ (fun x => x - c) := rfl
  have h2 : Measure.map (fun x : R3 => x - c) volume = volume := by
    have : (fun x : R3 => x - c) = (· + -c) := funext fun x => sub_eq_add_neg x c
    rw [this, map_add_right_eq_self]
  rw [h, ← Measure.map_map (measurable_const_smul a) (measurable_sub_const c), h2,
    Measure.map_addHaar_smul volume ha]

theorem memLp_comp_affine {F : Type*} [NormedAddCommGroup F] {f : R3 → F}
    {p : ENNReal} (hf : MemLp f p volume) {a : ℝ} (ha : a ≠ 0) (c : R3) :
    MemLp (fun x => f (a • (x - c))) p volume := by
  have hmap := map_affine_volume ha c
  have h1 : MemLp f p (Measure.map (fun x : R3 => a • (x - c)) volume) := by
    rw [hmap]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h1.comp_of_map ((measurable_const_smul a).comp (measurable_sub_const c)).aemeasurable

/-- **Weak gradients under an affine change of variables.** If `∇f = df` weakly, then
`∇ (f (a (· - c))) = a • df (a (· - c))` weakly. -/
theorem hasWeakGrad_affine {f : R3 → ℝ} {df : R3 → R3} (hf : HasWeakGrad f df) {a : ℝ}
    (ha : a ≠ 0) (c : R3) :
    HasWeakGrad (fun x => f (a • (x - c))) (fun x => a • df (a • (x - c))) := by
  intro g hg hgc v
  set A : R3 → R3 := fun x => a • (x - c) with hA
  set φ : R3 ≃ₜ R3 := (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha)).trans (Homeomorph.addRight c)
  set h : R3 → ℝ := g ∘ φ with hh
  have hφ : ∀ y, φ y = a⁻¹ • y + c := fun y => rfl
  have hφc : ContDiff ℝ ∞ (⇑φ) := by
    have : (⇑φ) = fun y => a⁻¹ • y + c := funext hφ
    rw [this]; exact (contDiff_id.const_smul a⁻¹).add contDiff_const
  have hhs : ContDiff ℝ ∞ h := hg.comp hφc
  have hhc : HasCompactSupport h := hgc.comp_homeomorph φ
  have hgh : ∀ x, g x = h (A x) := by
    intro x
    simp only [hh, hA, Function.comp_apply, hφ, smul_smul, inv_mul_cancel₀ ha, one_smul,
      sub_add_cancel]
  have hfd : ∀ x, fderiv ℝ g x v = a * fderiv ℝ h (A x) v := by
    intro x
    have hgA : g = h ∘ A := funext hgh
    have hAd : HasFDerivAt A (a • ContinuousLinearMap.id ℝ R3) x :=
      ((hasFDerivAt_id x).sub_const c).const_smul a
    have hhd : HasFDerivAt h (fderiv ℝ h (A x)) (A x) :=
      ((hhs.differentiable (by simp)) (A x)).hasFDerivAt
    rw [hgA, (hhd.comp x hAd).fderiv]
    simp [smul_eq_mul]
  set s : ℝ := |(a ^ finrank ℝ R3)⁻¹|
  have hchg : ∀ F : R3 → ℝ, ∫ x, F (A x) = s * ∫ y, F y := by
    intro F
    have e1 : ∫ x, F (A x) = ∫ x, (fun y => F (a • y)) (x - c) := rfl
    rw [e1, integral_sub_right_eq_self (fun y => F (a • y)) c, Measure.integral_comp_smul,
      smul_eq_mul]
  have hw := hf h hhs hhc v
  have eL : ∫ x, f (A x) * fderiv ℝ g x v =
      a * ∫ x, (fun y => f y * fderiv ℝ h y v) (A x) := by
    rw [← integral_const_mul]; congr 1; funext x; rw [hfd x]; ring
  have eR : ∫ x, ⟪a • df (A x), v⟫ * g x = a * ∫ x, (fun y => ⟪df y, v⟫ * h y) (A x) := by
    rw [← integral_const_mul]; congr 1; funext x; rw [hgh x, inner_smul_left]
    simp only [RCLike.conj_to_real]; ring
  change ∫ x, f (A x) * fderiv ℝ g x v = -∫ x, ⟪a • df (A x), v⟫ * g x
  rw [eL, eR, hchg (fun y => f y * fderiv ℝ h y v), hchg (fun y => ⟪df y, v⟫ * h y), hw]
  ring

/-! ## Section 2: the rough conductivity inside the inclusion -/

/-- The centre of the rough part, `c = 8 e₀`, inside the cap. -/
def cI : R3 := (8 : ℝ) • e0

theorem norm_cI : ‖cI‖ = 8 := by
  rw [cI, norm_smul, norm_e0]; norm_num

/-- The interior Haberman conductivity `b(x) = β(4 (x - c))`, `= 1` off `B(c, 1/4)`. -/
def bI (x : R3) : ℝ := betaW ((4 : ℝ) • (x - cI))

/-- Its weak gradient `4 ∇β(4 (x - c))`. -/
def dbI (x : R3) : R3 := (4 : ℝ) • dphiW ((4 : ℝ) • (x - cI))

theorem norm_four_smul (x : R3) : ‖(4 : ℝ) • (x - cI)‖ = 4 * dist x cI := by
  rw [norm_smul, dist_eq_norm]; norm_num

theorem measurable_affI : Measurable fun x : R3 => (4 : ℝ) • (x - cI) :=
  (measurable_const_smul (4 : ℝ)).comp (measurable_sub_const cI)

theorem bI_eq_one {x : R3} (hx : 1 / 4 ≤ dist x cI) : bI x = 1 := by
  have h : 1 ≤ ‖(4 : ℝ) • (x - cI)‖ := by rw [norm_four_smul]; linarith
  simp [bI, betaW, phiW, psiW_eq_zero h]

theorem dist_cI_of_norm {x : R3} (hx : 9 < ‖x‖) : 1 < dist x cI := by
  have := norm_sub_norm_le x cI
  rw [norm_cI] at this; rw [dist_eq_norm]; linarith

/-- **The interior conductivity is a Haberman `W^{1,3}` conductivity** (`= 1` off `B(0, 9)`). -/
theorem bI_habConductivityW13 : HabConductivityW13 bI dbI 1 (5 / 4) 9 where
  meas := betaW_habConductivityW13.meas.comp measurable_affI
  meas_grad := by unfold dbI; exact (measurable_dphiW.comp measurable_affI).const_smul (4 : ℝ)
  pos := one_pos
  lower := fun x => betaW_habConductivityW13.lower _
  upper := fun x => betaW_habConductivityW13.upper _
  out := fun x hx => bI_eq_one (by linarith [dist_cI_of_norm hx])
  out_grad := fun x hx => by
    have h : 1 ≤ ‖(4 : ℝ) • (x - cI)‖ := by
      rw [norm_four_smul]; linarith [dist_cI_of_norm hx]
    simp [dbI, dphiW_eq_zero h]
  grad3 := (memLp_comp_affine memLp_dphiW (by norm_num) cI).const_smul (4 : ℝ)
  weak := hasWeakGrad_affine hasWeakGrad_betaW (by norm_num) cI

/-- Explicit non-Lipschitz pair for `β` near `0` (the points of `not_lipschitz_betaW`). -/
theorem exists_steep_betaW (K : ℝ) : ∃ x : R3, ‖x‖ < 1 ∧ K * ‖x‖ < |betaW x - betaW 0| := by
  set s : ℝ := 1 / (4 * (|K| + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 4 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg K]
  set e : R3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖(s ^ 2) • e‖ = s ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨(s ^ 2) • e, by rw [hn]; nlinarith, ?_⟩
  have hψ : psiW ((s ^ 2) • e) = 1 := psiW_eq_one (by rw [hn]; nlinarith)
  have hsq : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
  rw [hn]
  have hb0 : betaW 0 = 1 := by simp [betaW, phiW]
  have hbx : betaW ((s ^ 2) • e) = 1 + s / 4 := by
    simp only [betaW, phiW, hψ, hn, hsq, one_mul]
  rw [hbx, hb0, show 1 + s / 4 - 1 = s / 4 by ring, abs_of_pos (by positivity)]
  have hKs : K * s < 1 / 4 := by
    have h1 : K * s ≤ |K| * s := mul_le_mul_of_nonneg_right (le_abs_self K) hs0.le
    have h2 : |K| * s < 1 / 4 := by
      rw [hs, mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg K]
    linarith
  nlinarith

/-! ## Section 3: the conductivity of the witness -/

open Classical in
/-- `γ = 2 b` inside the cap, `γ = β` outside. -/
def gammaI (x : R3) : ℝ := DW.piecewise (fun y => 2 * bI y) betaW x

open Classical in
theorem gammaI_of_mem {x : R3} (hx : x ∈ DW) : gammaI x = 2 * bI x := by
  simp [gammaI, hx]

open Classical in
theorem gammaI_of_not_mem {x : R3} (hx : x ∉ DW) : gammaI x = betaW x := by
  simp [gammaI, hx]

open Classical in
theorem measurable_gammaI : Measurable gammaI :=
  Measurable.piecewise isOpen_DW.measurableSet
    (bI_habConductivityW13.meas.const_mul 2) betaW_habConductivityW13.meas

theorem gammaI_bounds (x : R3) : 1 ≤ gammaI x ∧ gammaI x ≤ 3 := by
  by_cases hx : x ∈ DW
  · rw [gammaI_of_mem hx]
    have h1 := bI_habConductivityW13.lower x
    have h2 := bI_habConductivityW13.upper x
    constructor <;> linarith
  · rw [gammaI_of_not_mem hx]
    have h1 := betaW_habConductivityW13.lower x
    have h2 := betaW_habConductivityW13.upper x
    constructor <;> linarith

theorem gammaI_jump {x : R3} (hx : x ∈ DW) : 1 ≤ 1 * (gammaI x - 1) := by
  rw [gammaI_of_mem hx]
  have := bI_habConductivityW13.lower x
  linarith

theorem elliptic_gammaI : IsMeasurableAnisoElliptic 20 1 3 (isoMat3 gammaI) :=
  isMeasurableAnisoElliptic_isoMat3 measurable_gammaI.aestronglyMeasurable
    (Eventually.of_forall gammaI_bounds)

theorem dist_smul_e0 (a b : ℝ) : dist (a • e0) (b • e0) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]

/-- **The conductivity is rough inside the inclusion**: on `B(c, 1/4) ⊆ D` it is not Lipschitz
with any constant. -/
theorem gammaI_not_lipschitz_inside (K : ℝ) :
    ∃ x y : R3, x ∈ ball cI (1 / 4) ∧ y ∈ ball cI (1 / 4) ∧
      K * dist x y < |gammaI x - gammaI y| := by
  obtain ⟨z, hz1, hz⟩ := exists_steep_betaW (K / 8)
  set x : R3 := cI + (1 / 4 : ℝ) • z
  have hxc : dist x cI = ‖z‖ / 4 := by
    simp only [x, dist_eq_norm, add_sub_cancel_left, norm_smul]; norm_num; ring
  have hball : ∀ {y : R3}, dist y cI < 1 / 4 → y ∈ DW := fun hy =>
    ball_subset_DW (show _ ∈ ball cI (1 / 2) from mem_ball.mpr (by linarith))
  have hx4 : (4 : ℝ) • (x - cI) = z := by
    simp only [x, add_sub_cancel_left, smul_smul]; norm_num
  have hxD : x ∈ DW := hball (by rw [hxc]; linarith)
  have hcD : cI ∈ DW := hball (by rw [dist_self]; norm_num)
  refine ⟨x, cI, mem_ball.mpr (by rw [hxc]; linarith), mem_ball_self (by norm_num), ?_⟩
  rw [gammaI_of_mem hxD, gammaI_of_mem hcD, bI, bI, hx4, sub_self, smul_zero, hxc,
    ← mul_sub, abs_mul, abs_two]
  nlinarith [norm_nonneg z]

/-! ## Section 4: the connecting set -/

/-- The shell around `c` inside the cap. -/
def shellI : Set R3 := ball cI (1 / 2) \ closedBall cI (1 / 4)

/-- A thin open box crossing the flat face `x₀ = 7` of the cap. -/
def tubeI : Set R3 :=
  {x | 6 < x 0} ∩ {x | x 0 < 77 / 10} ∩ {x | -(1 / 10) < x 1} ∩ {x | x 1 < 1 / 10} ∩
    {x | -(1 / 10) < x 2} ∩ {x | x 2 < 1 / 10}

def WI : Set R3 := shellI ∪ tubeI

theorem continuous_coord (i : Fin 3) : Continuous fun x : R3 => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem isLinearMap_coord (i : Fin 3) : IsLinearMap ℝ fun x : R3 => x i :=
  ⟨fun x y => by simp, fun a x => by simp⟩

theorem isOpen_tubeI : IsOpen tubeI := by
  unfold tubeI
  refine (((((isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt (continuous_coord 0) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_coord 1))).inter
    (isOpen_lt (continuous_coord 1) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_coord 2))).inter
    (isOpen_lt (continuous_coord 2) continuous_const)

theorem convex_tubeI : Convex ℝ tubeI := by
  unfold tubeI
  exact (((((convex_halfSpace_gt (isLinearMap_coord 0) _).inter
    (convex_halfSpace_lt (isLinearMap_coord 0) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 1) _)).inter
    (convex_halfSpace_gt (isLinearMap_coord 2) _)).inter
    (convex_halfSpace_lt (isLinearMap_coord 2) _)

theorem isOpen_WI : IsOpen WI :=
  (isOpen_ball.sdiff isClosed_closedBall).union isOpen_tubeI

theorem shellI_eq :
    shellI = (fun y => y + cI) '' (ball (0 : R3) (1 / 2) \ closedBall 0 (1 / 4)) := by
  ext x
  simp only [shellI, Set.image_add_right, mem_preimage, Set.mem_sdiff, mem_ball, mem_closedBall,
    dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]

theorem isPreconnected_shellI : IsPreconnected shellI := by
  rw [shellI_eq]
  exact (isPreconnected_shell (by norm_num)).image _
    (continuous_id.add continuous_const).continuousOn

theorem e0_one : e0 1 = 0 := by simp [e0]

theorem e0_two : e0 2 = 0 := by simp [e0]

theorem smul_e0_mem_tubeI {t : ℝ} (h6 : 6 < t) (h7 : t < 77 / 10) : t • e0 ∈ tubeI := by
  simp only [tubeI, mem_inter_iff, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, e0_apply_zero,
    e0_one, e0_two, mul_one, mul_zero]
  norm_num
  exact ⟨h6, h7⟩

theorem q_mem_shellI : (38 / 5 : ℝ) • e0 ∈ shellI := by
  simp only [shellI, Set.mem_sdiff, mem_ball, mem_closedBall, cI, dist_smul_e0]
  norm_num

theorem isPreconnected_WI : IsPreconnected WI :=
  IsPreconnected.union ((38 / 5 : ℝ) • e0) q_mem_shellI
    (smul_e0_mem_tubeI (by norm_num) (by norm_num)) isPreconnected_shellI
    convex_tubeI.isPreconnected

theorem shellI_subset_WI : ball cI (1 / 2) \ closedBall cI (1 / 4) ⊆ WI := subset_union_left

theorem WI_meets_core : (WI ∩ coreRegion DW DW 2 pW).Nonempty := by
  refine ⟨(13 / 2 : ℝ) • e0, subset_union_right (smul_e0_mem_tubeI (by norm_num) (by norm_num)),
    WW_subset_coreRegion ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_e0]; norm_num
  · simp only [PiLp.smul_apply, smul_eq_mul, e0_apply_zero]; norm_num

/-- The flat face `{x₀ = 7}` is a null set. -/
theorem volume_face : volume {x : R3 | x 0 = 7} = 0 := by
  have h : {x : R3 | x 0 = 7} =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' {f : Fin 3 → ℝ | f 0 = 7} := rfl
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).nullMeasurableSet,
    volume_pi]
  exact Measure.pi_hyperplane _ 0 7

theorem norm_lt_nine_of_tube {x : R3} (hx : x ∈ tubeI) : ‖x‖ < 9 := by
  simp only [tubeI, mem_inter_iff, Set.mem_ofPred_eq] at hx
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Off the outer region, the connecting set lies (a.e.) in `D \ B(c, 1/4)`. -/
theorem WI_ae : ∀ᵐ x ∂volume, x ∈ WI → x ∉ coreRegion DW DW 2 pW →
    x ∈ DW ∧ 1 / 4 ≤ dist x cI := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr volume_face) fun x hx7 hxW hxc => ?_
  have hx7' : x 0 ≠ 7 := hx7
  rcases hxW with hs | ht
  · exact ⟨ball_subset_DW hs.1, le_of_lt (not_le.mp fun h => hs.2 (mem_closedBall.mpr h))⟩
  · have ht' := ht
    simp only [tubeI, mem_inter_iff, Set.mem_ofPred_eq] at ht'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
    rcases lt_or_gt_of_ne hx7' with hlt | hgt
    · refine (hxc (WW_subset_coreRegion ⟨?_, hlt⟩)).elim
      have := coord_le_norm x 0
      rw [abs_of_pos (by linarith)] at this; linarith
    · refine ⟨⟨mem_ball_zero_iff.mpr (norm_lt_nine_of_tube ht), hgt⟩, ?_⟩
      have h := coord_le_norm (x - cI) 0
      have hc0 : (x - cI) 0 = x 0 - 8 := by
        simp [cI, e0_apply_zero]
      rw [hc0, abs_of_neg (by linarith), ← dist_eq_norm] at h
      linarith

/-! ## Section 5: the interior headline is non-vacuous -/

/-- **The AH102a headline is non-vacuous, with a conductivity that is rough inside the
inclusion.** Every hypothesis of `rough_jump_interior_calderon_3D` holds for `γ = gammaI`
(`= β` off the cap, `= 2 b` on it; `β`, `b` Haberman `W^{1,3}`, not Lipschitz:
`not_lipschitz_betaW`, `gammaI_not_lipschitz_inside`), `D` the cap, `Ω = B(0,9)`, the cube of
side `20`, `k = 2`, `c = 8 e₀`, `r₁ = 1/4`, `r₂ = 1/2`, `W = WI`. -/
theorem rough_jump_interior_calderon_3D_nonvacuous : DW = DW ∧ gammaI =ᵐ[volume] gammaI :=
  rough_jump_interior_calderon_3D (L := 20) (c_min := 1) (C_max := 3) (R₁ := 2) (R₂ := 3)
    (k := 2) (c := cI) (r₁ := 1 / 4) (r₂ := 1 / 2) (R' := 9)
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
    (hasEqualWeakH1MeasurableAnisoDtN_refl (by norm_num) (by norm_num) elliptic_gammaI)

end MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D
