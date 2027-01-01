/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-!
# The normalized launch weight is bounded (`V4`'s `hLb`)

`VecThinCapCoercivity3D.hybridCoercivity_of_kernelForm` (`V4`) takes a family of launch weights
`L χ` with `hLb : ∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w, ‖L χ h x w‖ ≤ B`. For the plan's weight
`L χ = normL G DΦ₂ c e g χ x₁ ρ₁` this file proves it, with one bound `B` for every slope cut,
every `h`, every chart point and every direction (`normL_bounded`, `normL_hLb`).
`normL_hLb_of_flow` states the flow side as `V1c` and `V2` do, and `normL_bound_statement` is the
form the final assembly uses (`SmoothMetric` for `g` and `G`; pointwise coercivity is made
uniform on the ball by `exists_uniform_coercive`).

The bound is `(√cg)⁻¹ · 3 · MG · (MDe · (√cg)⁻¹)² · Minv`, where on the closed ball
`closedBall x₁ ρ₁` (outside it `normL` is `0`):

* `|metricWeight| ≤ (√cg)⁻¹`, since `|capWeight| ≤ 1` for a slope cut and `g x w w ≥ cg`;
* `‖projPL G z v‖ ≤ 3 ‖G z‖ ‖v‖²`, with `‖G (e.symm x)‖ ≤ MG` by compactness;
* `‖chartLaunch e g x w‖ ≤ ‖D(e⁻¹)(x)‖ (√cg)⁻¹ ≤ MDe (√cg)⁻¹`;
* `‖DΦ₂(p, exitT p)⁻¹‖ ≤ Minv` on the compact set `e⁻¹(closedBall) × closedBall 0 V` of launch
  data, since `p ↦ DΦ₂(p, exitT p)` is continuous and unit-valued and inversion is continuous
  at units.

## Hypotheses, and where they come from

* `e.symm` and `fderiv ℝ e.symm` continuous on `closedBall x₁ ρ₁`: `A5`'s chart
  (`CapChart`), with the ball inside its target.
* `g` coercive on the ball (`cg ‖w‖² ≤ g x w w`): `GoodMetric`'s lower bound.
* `G` continuous: the global metric.
* `p ↦ DΦ₂ p (c.exitT p.1 p.2)` continuous and unit-valued on the launch data
  `e⁻¹(closedBall x₁ ρ₁) × E3` (only the compact part with `‖v‖ ≤ V` is used): for the flow
  package of #1623 (`DΦ₂` continuous on `univ ×ˢ Ici 0`, a unit for `τ ≥ 0` by #1631's
  `isUnit_chord_DΦ₂`) and #1642's exit time (`C²` on `E3 × E3`, with a positive floor), this
  is the composition. That composition is not formalized here: the hypotheses are stated for
  any `DΦ₂` and `exitT`.

`normL_bounded_refl` checks the hypotheses together for the identity chart, the Euclidean form
and the identity weight.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D

/-! ## The pieces -/

/-- `‖P_v‖ ≤ 3 ‖G z‖ ‖v‖²`. -/
theorem norm_projPL_le (G : Form3D) (z v : E3) :
    ‖projPL G z v‖ ≤ 3 * ‖G z‖ * ‖v‖ ^ 2 := by
  have h1 : ‖G z v v • ContinuousLinearMap.id ℝ E3‖ ≤ ‖G z‖ * ‖v‖ ^ 2 := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans ?_
    rw [mul_one, Real.norm_eq_abs]
    refine (Real.norm_eq_abs (G z v v) ▸ (G z v).le_opNorm v).trans ?_
    calc ‖G z v‖ * ‖v‖ ≤ ‖G z‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((G z).le_opNorm v) (norm_nonneg _)
      _ = ‖G z‖ * ‖v‖ ^ 2 := by ring
  have h2 : ‖(2 : ℝ) • ((G z).flip v).smulRight v‖ ≤ 2 * (‖G z‖ * ‖v‖ ^ 2) := by
    rw [norm_smul, Real.norm_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖(G z).flip v‖ * ‖v‖ ≤ ‖G z‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((G z).flip.le_opNorm v |>.trans
            (by rw [ContinuousLinearMap.opNorm_flip])) (norm_nonneg _)
      _ = ‖G z‖ * ‖v‖ ^ 2 := by ring
  calc ‖projPL G z v‖ ≤ ‖G z‖ * ‖v‖ ^ 2 + 2 * (‖G z‖ * ‖v‖ ^ 2) :=
        (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 3 * ‖G z‖ * ‖v‖ ^ 2 := by ring

theorem sqrt_ge_of_coercive {g : Form3D} {cg : ℝ} {x : E3}
    (hgl : ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (w : Dir) : √cg ≤ √(g x w w) := by
  refine Real.sqrt_le_sqrt ?_
  have := hgl w
  rwa [norm_eq_of_mem_sphere w, one_pow, mul_one] at this

/-- `|metricWeight| ≤ (√cg)⁻¹` for a slope cut and a coercive `g`. -/
theorem abs_metricWeight_le {g : Form3D} {χ : ℝ → ℝ} {S cg h : ℝ} {x₁ x : E3}
    (hχ : SlopeCut χ S) (hcg : 0 < cg) (hgl : ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (w : Dir) :
    |metricWeight g χ x₁ 1 h x w| ≤ (√cg)⁻¹ := by
  have hs := sqrt_ge_of_coercive hgl w
  have hs0 : 0 < √cg := Real.sqrt_pos.2 hcg
  have hc : |capWeight χ x₁ 1 h x w| ≤ 1 :=
    abs_gaussCut_le (fun l => (hχ.mem l).1) (fun l => (hχ.mem l).2) _
  rw [metricWeight, abs_div, abs_of_pos (hs0.trans_le hs), div_eq_mul_inv]
  calc |capWeight χ x₁ 1 h x w| * (√(g x w w))⁻¹ ≤ 1 * (√cg)⁻¹ :=
        mul_le_mul hc (inv_anti₀ hs0 hs) (by positivity) zero_le_one
    _ = (√cg)⁻¹ := one_mul _

/-- `‖launch g x w‖ ≤ (√cg)⁻¹` for a unit `w` and a coercive `g`. -/
theorem norm_launch_le {g : Form3D} {cg : ℝ} {x : E3} (hcg : 0 < cg)
    (hgl : ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (w : Dir) : ‖launch g x ↑w‖ ≤ (√cg)⁻¹ := by
  have hs := sqrt_ge_of_coercive hgl w
  have hs0 : 0 < √cg := Real.sqrt_pos.2 hcg
  rw [launch, norm_smul, norm_eq_of_mem_sphere w, mul_one, norm_inv, Real.norm_eq_abs,
    abs_of_pos (hs0.trans_le hs)]
  exact inv_anti₀ hs0 hs

theorem ringInverse_continuousAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {T : V →L[ℝ] V} (hT : IsUnit T) :
    ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) T := by
  rw [← hT.unit_spec]
  exact NormedRing.inverse_continuousAt hT.unit

/-! ## The bound -/

variable {G : Form3D} {DΦ₂ : Weight} {c : ChordMaps} {e : OpenPartialHomeomorph E3 E3}
  {g : Form3D} {x₁ : E3} {ρ₁ cg : ℝ}

/-- **`normL` is bounded**, uniformly in the slope cut, `h`, the chart point and the direction:
the hypothesis `hLb` of `V4` for the plan's normalized launch weight. -/
theorem normL_bounded (hes : ContinuousOn e.symm (closedBall x₁ ρ₁))
    (hdes : ContinuousOn (fderiv ℝ e.symm) (closedBall x₁ ρ₁)) (hcg : 0 < cg)
    (hgl : ∀ x ∈ closedBall x₁ ρ₁, ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (hG : Continuous G)
    (hD : ContinuousOn (fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2))
      ((e.symm '' closedBall x₁ ρ₁) ×ˢ univ))
    (hU : ∀ p ∈ (e.symm '' closedBall x₁ ρ₁) ×ˢ (univ : Set E3), IsUnit (DΦ₂ p (c.exitT p.1 p.2))) :
    ∃ B, ∀ χ S, SlopeCut χ S → ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B := by
  have hK : IsCompact (closedBall x₁ ρ₁) := isCompact_closedBall x₁ ρ₁
  have hGc : ContinuousOn (fun x => G (e.symm x)) (closedBall x₁ ρ₁) :=
    hG.comp_continuousOn hes
  obtain ⟨MG, hMG⟩ := hK.exists_bound_of_continuousOn (f := fun x => G (e.symm x)) hGc
  obtain ⟨MDe, hMDe⟩ := hK.exists_bound_of_continuousOn hdes
  set V := MDe * (√cg)⁻¹
  have hP : IsCompact ((e.symm '' closedBall x₁ ρ₁) ×ˢ closedBall (0 : E3) V) :=
    IsCompact.prod (hK.image_of_continuousOn hes) (isCompact_closedBall _ _)
  have hsub : (e.symm '' closedBall x₁ ρ₁) ×ˢ closedBall (0 : E3) V ⊆
      (e.symm '' closedBall x₁ ρ₁) ×ˢ univ := prod_mono le_rfl (subset_univ _)
  have hinv : ContinuousOn (fun p : E3 × E3 => Ring.inverse (DΦ₂ p (c.exitT p.1 p.2)))
      ((e.symm '' closedBall x₁ ρ₁) ×ˢ closedBall (0 : E3) V) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
      (f := fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2))
      (ringInverse_continuousAt (V := E3 × E3) (hU p (hsub hp))) ((hD p (hsub hp)).mono hsub)
  obtain ⟨Mi, hMi⟩ := hP.exists_bound_of_continuousOn hinv
  have hs0 : 0 < √cg := Real.sqrt_pos.2 hcg
  refine ⟨(√cg)⁻¹ * (3 * max MG 0 * V ^ 2 * max Mi 0), fun χ S hχ h x w => ?_⟩
  have hB0 : 0 ≤ (√cg)⁻¹ * (3 * max MG 0 * V ^ 2 * max Mi 0) := by positivity
  by_cases hx : x ∈ closedBall x₁ ρ₁
  swap
  · rw [normL, indicator_of_notMem hx, norm_zero]
    exact hB0
  rw [normL, indicator_of_mem hx]
  have hgx := hgl x hx
  have hDe : ‖fderiv ℝ e.symm x‖ ≤ MDe := hMDe x hx
  have hv : ‖chartLaunch e g x w‖ ≤ V := by
    refine ((fderiv ℝ e.symm x).le_opNorm _).trans ?_
    exact mul_le_mul hDe (norm_launch_le hcg hgx w) (norm_nonneg _)
      ((norm_nonneg _).trans hDe)
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hv
  have hmem : (e.symm x, chartLaunch e g x w) ∈
      (e.symm '' closedBall x₁ ρ₁) ×ˢ closedBall (0 : E3) V :=
    ⟨mem_image_of_mem _ hx, mem_closedBall_zero_iff.2 hv⟩
  have hi : ‖Ring.inverse (DΦ₂ (e.symm x, chartLaunch e g x w)
      (c.exitT (e.symm x, chartLaunch e g x w).1 (e.symm x, chartLaunch e g x w).2))‖ ≤
        max Mi 0 := (hMi _ hmem).trans (le_max_left _ _)
  have hp : ‖projPL G (e.symm x) (chartLaunch e g x w)‖ ≤ 3 * max MG 0 * V ^ 2 := by
    refine (norm_projPL_le _ _ _).trans ?_
    have hG' : ‖G (e.symm x)‖ ≤ max MG 0 := (hMG x hx).trans (le_max_left _ _)
    have hv2 : ‖chartLaunch e g x w‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    gcongr
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul (abs_metricWeight_le hχ hcg hgx w) ?_ (norm_nonneg _) (by positivity)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul hp ?_ (norm_nonneg _) (by positivity)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [← one_mul (max Mi 0)]
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ E3 E3) hi (norm_nonneg _) zero_le_one

/-- `normL_bounded` in the exact form of `V4`'s `hLb`, for `L χ = normL G DΦ₂ c e g χ x₁ ρ₁`. -/
theorem normL_hLb (hes : ContinuousOn e.symm (closedBall x₁ ρ₁))
    (hdes : ContinuousOn (fderiv ℝ e.symm) (closedBall x₁ ρ₁)) (hcg : 0 < cg)
    (hgl : ∀ x ∈ closedBall x₁ ρ₁, ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (hG : Continuous G)
    (hD : ContinuousOn (fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2))
      ((e.symm '' closedBall x₁ ρ₁) ×ˢ univ))
    (hU : ∀ p ∈ (e.symm '' closedBall x₁ ρ₁) ×ˢ (univ : Set E3), IsUnit (DΦ₂ p (c.exitT p.1 p.2))) :
    ∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B := by
  obtain ⟨B, hB⟩ := normL_bounded hes hdes hcg hgl hG hD hU
  exact fun χ S hχ => ⟨B, hB χ S hχ⟩

/-- `normL_hLb` with the flow-side hypotheses in the form of `V1c`'s output and `V2`'s
hypotheses: `DΦ₂` continuous on `univ ×ˢ Ici 0` and a unit there, and the exit time continuous
and nonnegative on all of `E3 × E3`. -/
theorem normL_hLb_of_flow (hes : ContinuousOn e.symm (closedBall x₁ ρ₁))
    (hdes : ContinuousOn (fderiv ℝ e.symm) (closedBall x₁ ρ₁)) (hcg : 0 < cg)
    (hgl : ∀ x ∈ closedBall x₁ ρ₁, ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) (hG : Continuous G)
    (hcD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hUD : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (hT : Continuous fun q : E3 × E3 => c.exitT q.1 q.2)
    (hT0 : ∀ z v, 0 ≤ c.exitT z v) :
    ∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B := by
  have hD : Continuous fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2) :=
    hcD.comp_continuous (continuous_id.prodMk hT) fun p => ⟨mem_univ _, hT0 p.1 p.2⟩
  exact normL_hLb hes hdes hcg hgl hG hD.continuousOn fun p _ => hUD p _ (hT0 p.1 p.2)

/-- A continuous form that is coercive at each point is uniformly coercive on a compact set. -/
theorem exists_uniform_coercive {g : Form3D} (hg : Continuous g) (hc : ∀ x, IsCoercive (g x))
    {K : Set E3} (hK : IsCompact K) : ∃ cg, 0 < cg ∧ ∀ x ∈ K, ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w := by
  set T : Set (E3 × E3) := K ×ˢ sphere (0 : E3) 1
  have hT : IsCompact T := hK.prod (isCompact_sphere _ _)
  have hf : Continuous fun p : E3 × E3 => g p.1 p.2 p.2 :=
    ((hg.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  by_cases hTn : T.Nonempty
  swap
  · refine ⟨1, one_pos, fun x hx w => ?_⟩
    obtain ⟨u, hu⟩ : (sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    exact absurd ⟨(x, u), hx, hu⟩ hTn
  obtain ⟨p₀, hp₀, hmin⟩ := hT.exists_isMinOn hTn hf.continuousOn
  obtain ⟨C, hC, hCu⟩ := hc p₀.1
  have hn₀ : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp₀.2
  have hm : 0 < g p₀.1 p₀.2 p₀.2 := by
    have := hCu p₀.2
    rw [hn₀, mul_one, mul_one] at this
    exact hC.trans_le this
  refine ⟨g p₀.1 p₀.2 p₀.2, hm, fun x hx w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u := ‖w‖⁻¹ • w
  have hu : (x, u) ∈ T := ⟨hx, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])⟩
  have hwu : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hgu : g x (‖w‖ • u) (‖w‖ • u) = ‖w‖ ^ 2 * g x u u := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [← hwu] at hgu
  rw [hgu, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin hu) (by positivity)

/-- **The statement the final assembly uses** (`VecThinCapAssembly3D.NormLBoundStatement`, on
#1632's branch at `ad5386711e`): `V4`'s `hLb` for `normL` from `CapChart`-type smoothness of the
chart, `SmoothMetric` for `g` and `G`, and the flow-side facts of `V1c` and `V2`. -/
theorem normL_bound_statement : ∀ (G : Form3D) (DΦ₂ : Weight) (c : ChordMaps)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x₁ : E3) (ρ₁ : ℝ),
    closedBall x₁ ρ₁ ⊆ e.target → ContDiffOn ℝ ∞ e.symm e.target → SmoothMetric g →
    SmoothMetric G → ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
    (∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) → Continuous (fun q : E3 × E3 => c.exitT q.1 q.2) →
    (∀ z v, 0 ≤ c.exitT z v) → ∀ (χ : ℝ → ℝ) (S : ℝ), SlopeCut χ S →
      ∃ B, ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B := by
  intro G DΦ₂ c e g x₁ ρ₁ hball he hg hG hcD hUD hT hT0
  obtain ⟨cg, hcg, hgl⟩ :=
    exists_uniform_coercive hg.smooth.continuous hg.coercive (isCompact_closedBall x₁ ρ₁)
  exact normL_hLb_of_flow (he.continuousOn.mono hball)
    ((he.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono hball) hcg hgl
    hG.smooth.continuous hcD hUD hT hT0

/-! ## The hypotheses hold together -/

/-- Some chord maps (only `exitT` enters `normL`). -/
def zeroChordMaps : ChordMaps := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- The hypotheses of `normL_bounded` hold together for the identity chart, the Euclidean form
for both `G` and `g`, and the identity weight. -/
theorem normL_bounded_refl :
    ∃ B, ∀ χ S, SlopeCut χ S → ∀ h x w,
      ‖normL (fun _ => innerSL ℝ) (fun _ _ => 1) zeroChordMaps (OpenPartialHomeomorph.refl E3)
        (fun _ => innerSL ℝ) χ 0 1 h x w‖ ≤ B := by
  refine normL_bounded (cg := 1) ?_ ?_ one_pos ?_ continuous_const continuousOn_const
    fun _ _ => isUnit_one
  · exact continuous_id.continuousOn
  · have : fderiv ℝ (OpenPartialHomeomorph.refl E3).symm =
        fun _ => ContinuousLinearMap.id ℝ E3 := by
      funext x
      exact fderiv_id
    rw [this]
    exact continuousOn_const
  · intro x _ w
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]

end MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D
