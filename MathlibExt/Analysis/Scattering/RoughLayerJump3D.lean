/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PatchJumpRecovery3D
public import MathlibExt.Analysis.Scattering.RoughLayerRunge3D

/-!
# The jump constant and the interior transfer with a rough layer

`PatchJumpRecovery3D` recovers the jump constant and transfers the interior when the conductivity
is constant near the inner side of the jump. Here it is `k_j b` there, with one `b ∈ W^{1,3}` for
both conductivities.

## Main results (0 hypotheses)

* `exists_rough_potential`: a weak solution of `div (b ∇w) = 0` with `∇w` not a.e. zero on a given
  ball. If it were zero there, unique continuation would make a function in `H¹₀` have
  derivative `-1`.
* `interiorTransfer3D_patch_of_runge`: the interior transfer from two Runge approximations.
* `jump_const_le_rough`: `k₁ ≤ k₂` from patch data, through the rough layer.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughLayerJump3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.BackgroundTransfer3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D
open MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D

open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.JumpConstantRecovery3D
open MathlibExt.Analysis.Scattering.IsakovTopology3D (outerComp outerComp_comm)
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
  (openBox3 isOpen_openBox3 openBox3_subset)
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)
open MathlibExt.Analysis.Scattering.PatchJumpRecovery3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D (zeroExtVal memLp_zeroExtVal
  vanishesBoxBdryR_of_tsupport ae_μBox3_mem_openBox3 gradVec_eq_zero_of_not_mem_tsupport)
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanRoughUCP3D
open MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D
open MathlibExt.Analysis.Scattering.RoughLayerRunge3D

/-! ## 1. A solution whose gradient does not vanish near a point -/

/-- **Rough localized potential.** For `b ∈ W^{1,3}` there is a weak solution of
`div (b ∇w) = 0` in the cube whose gradient is not a.e. zero on a given ball in the open cube. -/
theorem exists_rough_potential {L c C R : ℝ} (hL : 0 < L) {b : R3 → ℝ} {db : R3 → R3}
    (hb : HabConductivityW13 b db c C R) {z : R3} {s : ℝ} (hs : 0 < s)
    (hz : ball z s ⊆ openBox3 L) :
    ∃ w : H1Box3 L, IsWeakHarmonicMeas L hL (isoMat3 b) w ∧
      ¬ ∀ᵐ x ∂(μBox3 L), x ∈ ball z s → gradProjCLM (w.1 x) = 0 := by
  have hBm : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hE : IsMeasurableAnisoElliptic L c C (isoMat3 b) :=
    isMeasurableAnisoElliptic_isoMat3 hb.meas.aestronglyMeasurable
      (Eventually.of_forall fun x => ⟨hb.lower x, hb.upper x⟩)
  -- a compactly supported function equal to `x₀` near the cube
  set B : ContDiffBump (0 : R3) := ⟨2 * L, 3 * L, by positivity, by linarith⟩ with hB
  set g : R3 → ℝ := fun x => B x * x 0 with hgdef
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) fun x : R3 => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := B.contDiff.mul hcoord
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hgc : HasCompactSupport g := B.hasCompactSupport.mul_right
  have hopen : ∀ x ∈ openBox3 L, x ∈ ball (0 : R3) (2 * L) := fun x hx => by
    have h := mem_openBox3_iff.mp hx
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_lt' (by positivity)]
    simp only [Real.norm_eq_abs]
    nlinarith [h 0, h 1, h 2, abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have hgv : ∀ x ∈ openBox3 L, ∀ j : Fin 3, gradVec g x j = if j = 0 then 1 else 0 :=
    fun x hx j => by
      have he : g =ᶠ[𝓝 x] EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := by
        filter_upwards [isOpen_ball.mem_nhds (hopen x hx)] with y hy
        change B y * y 0 = y 0
        rw [B.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
      unfold gradVec
      rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
      simp [eq_comm]
  set w := weakAnisoDirichletLiftMeas hL hb.pos hE (embH1 L hL g hg1) with hwdef
  have hwh : IsWeakHarmonicMeas L hL (isoMat3 b) w :=
    weakAnisoDirichletLiftMeas_harmonic hL hb.pos hE _
  refine ⟨w, hwh, fun hzero => ?_⟩
  set e : H1Box3 L := w - embH1 L hL g hg1 with hedef
  have he : e ∈ H10Box3 L hL := weakAnisoDirichletLiftMeas_sub_mem hL hb.pos hE _
  have hea : ∀ᵐ x ∂(μBox3 L), (e.1 x : E4) = w.1 x - jet4 g x := by
    filter_upwards [Lp.coeFn_sub w.1 (embH1 L hL g hg1).1, embH1_ae hL hg1] with x h1 h2
    rw [← h2]; exact h1
  -- the global function and its gradient
  set du : R3 → R3 := fun x => zeroExtGrad e x + gradient g x with hdu
  have hggc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hg1.continuous_fderiv (by norm_num))
  have hgg2 : MemLp (gradient g) 2 volume :=
    hggc.memLp_of_hasCompactSupport (hgc.fderiv (𝕜 := ℝ) |>.comp_left (map_zero _))
  have hg2 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hduw : ∀ᵐ x ∂volume, x ∈ openBox3 L → du x = gradProjCLM (w.1 x) := by
    filter_upwards [(ae_restrict_iff' hBm).mp hea] with x hx hxo
    have hxB := openBox3_subset L hxo
    have h1 : gradProjCLM (jet4 g x) = gradient g x := by
      ext j; rw [gradProjCLM_jet4, gradient_apply_eq]
    simp only [hdu, zeroExtGrad, indicator_of_mem hxB]
    rw [hx hxB, map_sub, h1, sub_add_cancel]
  have hsol : CondLocSol (openBox3 L) b (fun x => zeroExtVal e x + g x) du :=
    { u2 := MemLp.memL2Loc ((memLp_zeroExtVal e).add hg2)
      du2 := memL2LocV_of_memLp ((memLp_zeroExtGrad e).add hgg2)
      weak := HasWeakGrad.add (memLp_zeroExtVal e) hg2 (memLp_zeroExtGrad e) hgg2
        (hasWeakGrad_zeroExt hL he) (hasWeakGrad_of_C1 hg1 hgc)
      eq := fun φ hφ _ hφV => by
        have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
        have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
        have h0 := hwh _ (embH1_mem_H10Box3 hL hφ2 (vanishesBoxBdryR_of_tsupport hφV))
        rw [h1AnisoBilin_isoMat3] at h0
        rw [← h0, ← integral_indicator hBm]
        refine integral_congr_ae ?_
        filter_upwards [hduw, (ae_restrict_iff' hBm).mp (embH1_ae hL hφ1)] with x h1 h2
        by_cases hxo : x ∈ openBox3 L
        · have hxB := openBox3_subset L hxo
          have h3 : gradProjCLM (jet4 φ x) = gradient φ x := by
            ext j; rw [gradProjCLM_jet4, gradient_apply_eq]
          rw [indicator_of_mem hxB, gradDot_eq_inner, h1 hxo, h2 hxB, h3]
        · have hg0 := gradVec_eq_zero_of_not_mem_tsupport (fun h => hxo (hφV h))
          have h3 : gradient φ x = 0 := by
            ext j; rw [gradient_apply_eq, hg0]; rfl
          have h4 : gradProjCLM (jet4 φ x) = 0 := by
            ext j; rw [gradProjCLM_jet4, hg0]; rfl
          rw [h3, inner_zero_right, mul_zero]
          by_cases hxB : x ∈ boxSetND b3 L
          · rw [indicator_of_mem hxB, gradDot_eq_inner, h2 hxB, h4, inner_zero_right, mul_zero]
          · rw [indicator_of_notMem hxB] }
  obtain ⟨-, -, hdu0⟩ := gradient_continuation_conductivity hb (isOpen_openBox3 L)
    (convex_openBox3 L).isPreconnected hsol (hz (mem_ball_self hs)) hs (by
      filter_upwards [hduw, (ae_restrict_iff' hBm).mp hzero] with x h1 h2 hxb
      rw [h1 (hz hxb), h2 (openBox3_subset L (hz hxb)) hxb])
  -- then `∂₀ e = -1` in the cube, against `∫ ∂₀ e = 0`
  have h1 := integral_ibp_H10 hL he (φ := fun _ => (1 : ℝ)) contDiff_const 0
  have h2 : ∀ᵐ x ∂(μBox3 L), (e.1 x : E4) 0 * gradVec (fun _ => (1 : ℝ)) x 0 +
      (e.1 x : E4) (Fin.succ 0) * 1 = -1 := by
    filter_upwards [hea, ae_μBox3_mem_openBox3 hL, ae_restrict_of_ae hduw,
      ae_restrict_of_ae hdu0] with x h1 hxo h3 h4
    have h5 : gradProjCLM (w.1 x) = 0 := by rw [← h3 hxo, h4 hxo]
    have h6 : (w.1 x : E4) (Fin.succ 0) = 0 := congrArg (fun v : R3 => v 0) h5
    have h7 : (jet4 g x) (Fin.succ 0) = 1 := by
      have := hgv x hxo 0
      rw [ite_eq_left rfl] at this
      rw [← this, ← gradProjCLM_jet4]; rfl
    have h8 : gradVec (fun _ : R3 => (1 : ℝ)) x 0 = 0 := by simp [gradVec]
    have h9 : (w.1 x - jet4 g x : E4) (Fin.succ 0) = -1 := by
      rw [PiLp.sub_apply, h6, h7]; norm_num
    rw [h8, h1, h9]; norm_num
  rw [integral_congr_ae h2, integral_const, measureReal_restrict_apply_univ, measureReal_def,
    volume_boxSetND_b3 hL, ENNReal.toReal_ofReal (by positivity)] at h1
  have : 0 < L ^ 3 := by positivity
  rw [smul_eq_mul, mul_neg_one, neg_eq_zero] at h1
  exact this.ne' h1

/-! ## 2. The interior transfer -/

section Interior

variable {c : R3} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂)

include h0 h in
/-- **The interior transfer from patch data, with a rough common layer.** As
`interiorTransfer3D_patch`, with the constant value on `V` replaced by `γ₁ = γ₂` a.e. on `V` and
the two Runge approximations taken as inputs. -/
theorem interiorTransfer3D_patch_of_runge {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ β₁ β₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {U V : Set R3}
    (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hk : 0 < k) (hcL : ‖c‖ + r₂ ≤ L / 2)
    (hγβ₁ : ∀ x, dist x c < r₂ → γ₁ x = k * β₁ x) (hγβ₂ : ∀ x, dist x c < r₂ → γ₂ x = k * β₂ x)
    (hββ : ∀ x, r₁ ≤ dist x c → β₁ x = β₂ x) (hV : IsOpen V)
    (hγV : ∀ᵐ x ∂volume, x ∈ V → γ₁ x = γ₂ x)
    (hRu₁ : PatchRungeApprox hL hc_min hE₁ U V) (hRu₂ : PatchRungeApprox hL hc_min hE₂ U V)
    (hshell : ball c r₂ \ closedBall c r₁ ⊆ V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) :
    HabermanBoxAlessandriniZero L hL β₁ β₂ := by
  intro v₁ v₂ hv₁ hv₂
  obtain ⟨M, hc⟩ := exists_isCut_ctrBump (c := c) h0 h
  set χ := ctrBump c h0 h with hχ
  have hχb : VanishesBoxBdryR L χ := vanishes_ctrBump h0 h hcL
  have hgrad : ∀ x, x ∉ V → gradVec χ x = 0 := fun x hx =>
    gradVec_ctrBump h0 h fun hs => hx (hshell hs)
  have hχγ : ∀ {γ β : R3 → ℝ}, (∀ x, dist x c < r₂ → γ x = k * β x) →
      ∀ x, χ x * γ x = χ x * (k * β x) := by
    intro γ β hγβ x
    by_cases hx : dist x c < r₂
    · rw [hγβ x hx]
    · rw [hχ, ctrBump_eq_zero h0 h (not_lt.mp hx), zero_mul, zero_mul]
  have hw₁ : IsHarmonicOffSet hL (isoMat3 γ₁) V (cutH1 hc v₁) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₁ x)
      (isWeakHarmonicMeas_const_mul hL k hv₁)
  have hw₂ : IsHarmonicOffSet hL (isoMat3 γ₂) V (cutH1 hc v₂) :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => hχγ hγβ₂ x)
      (isWeakHarmonicMeas_const_mul hL k hv₂)
  have htr : ∀ v : H1Box3 L, cutH1 hc v ∈ H10Box3 L hL := fun v =>
    cutH1_mem_H10Box3_of_vanishes hc hL hχb v
  have hbox : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  set T := boxSetND b3 L \ V with hTdef
  have hTsub : T ⊆ boxSetND b3 L := sdiff_subset
  have hTm : MeasurableSet T := hbox.diff hV.measurableSet
  have hK : ∀ x, |γ₁ x - γ₂ x| ≤ C_max - c_min := fun x =>
    abs_sub_le_iff.mpr ⟨by linarith [(hb₁ x).2, (hb₂ x).1], by linarith [(hb₁ x).1, (hb₂ x).2]⟩
  have hβV : ∀ᵐ x ∂volume, x ∈ V → β₁ x = β₂ x := by
    filter_upwards [hγV] with x hx hxV
    by_cases hxc : dist x c < r₂
    · have := hx hxV
      rw [hγβ₁ x hxc, hγβ₂ x hxc] at this
      exact mul_left_cancel₀ hk.ne' this
    · exact hββ x (by linarith [not_lt.mp hxc])
  -- the limit: `∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hlim : ∫ x in T, (γ₁ x - γ₂ x) *
      ⟪gradProjCLM ((cutH1 hc v₂ : H1Ambient L) x), gradProjCLM ((cutH1 hc v₁ : H1Ambient L) x)⟫ =
      0 := by
    refine integral_eq_zero_of_approx hTsub (hm₁.sub hm₂).aestronglyMeasurable hK _ _ ?_
    intro ε hε
    obtain ⟨g₂, hg₂, hgU₂, h₂⟩ := hRu₂ _ (htr v₂) hw₂ ε hε
    obtain ⟨g₁, hg₁, hgU₁, h₁⟩ := hRu₁ _ (htr v₁) hw₁ ε hε
    refine ⟨_, _, h₂, h₁, ?_⟩
    have hz := alessandrini_patch hL hc_min hE₁ hE₂ hdtn hg₁ hg₂ hgU₁ hgU₂
    rw [isoMat3_sub, h1AnisoBilin_isoMat3] at hz
    rw [← hz, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hbox.nullMeasurableSet hTsub ?_]
    · refine setIntegral_congr_fun hTm fun x _ => ?_
      simp only [gradDot_eq_inner, Pi.sub_apply]
    · filter_upwards [hγV] with x hx hxd
      have hxV : x ∈ V := by
        by_contra h; exact hxd.2 ⟨hxd.1, h⟩
      simp [hx hxV]
  -- assembly: `k ∫_T (β₁ - β₂) ∇v₂·∇v₁ = ∫_T (γ₁ - γ₂) ∇w₂·∇w₁ = 0`
  have hT0 : ∫ x in T, (β₁ x - β₂ x) * gradDot v₂ v₁ x = 0 := by
    have hkT : k * ∫ x in T, (β₁ x - β₂ x) * gradDot v₂ v₁ x = 0 := by
      rw [← integral_const_mul, ← hlim]
      refine setIntegral_congr_ae hTm ?_
      filter_upwards [(ae_restrict_iff' hbox).mp (cutH1_ae hc v₁),
        (ae_restrict_iff' hbox).mp (cutH1_ae hc v₂)] with x h1 h2 hxT
      have hxV : x ∉ V := hxT.2
      rw [h1 hxT.1, h2 hxT.1, gradProj_cutVec (hgrad x hxV), gradProj_cutVec (hgrad x hxV),
        inner_smul_left, inner_smul_right, gradDot_eq_inner]
      by_cases hxR : dist x c < r₂
      · have hxR₁ : dist x c ≤ r₁ := by
          by_contra hn
          exact hxV (hshell ⟨mem_ball.mpr hxR, fun hc' => hn (mem_closedBall.mp hc')⟩)
        rw [hχ, ctrBump_eq_one h0 h hxR₁, hγβ₁ x hxR, hγβ₂ x hxR]
        simp only [RCLike.conj_to_real, one_mul]
        ring
      · rw [hχ, ctrBump_eq_zero h0 h (not_lt.mp hxR), hββ x (by linarith [not_lt.mp hxR])]
        simp
    exact (mul_eq_zero.mp hkT).resolve_left hk.ne'
  rw [isoMat3_sub, h1AnisoBilin_isoMat3,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hbox.nullMeasurableSet hTsub ?_]
  · exact hT0
  · filter_upwards [hβV] with x hx hxd
    have hxV : x ∈ V := by
      by_contra hn; exact hxd.2 ⟨hxd.1, hn⟩
    simp [hx hxV]

end Interior

/-! ## 3. The jump constant -/

/-- **The jump constant through a rough common layer, from patch data.** As `jump_const_le_patch`,
with `γ_j = k_j b` on `C` and `b ∈ W^{1,3}` in place of `γ_j = k_j`. The localized potential is a
cut-off weak solution of `div (b ∇w) = 0`. -/
theorem jump_const_le_rough {L c_min C_max k₁ k₂ c C₀ R : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {b : R3 → ℝ} {db : R3 → R3} (hb : HabConductivityW13 b db c C₀ R)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {U V Vo C : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U) (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVo : IsOpen Vo) (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V)
    (hVout : (Vo \ closedBox3 L).Nonempty)
    (hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1)
    (hC : ∀ x ∈ C, γ₁ x = k₁ * b x ∧ γ₂ x = k₂ * b x)
    (hVC : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → x ∈ C)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzC : ball z (4 * s) ⊆ C)
    (hzopen : ball z (4 * s) ⊆ openBox3 L) (hann : ball z (4 * s) \ closedBall z s ⊆ V)
    (hhole : Disjoint (ball z s) V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂) :
    k₁ ≤ k₂ := by
  have hzbox : ball z (4 * s) ⊆ boxSetND b3 L := hzopen.trans (openBox3_subset L)
  by_contra hlt
  push Not at hlt
  have hb0 : ∀ x, 0 < b x := fun x => hb.pos.trans_le (hb.lower x)
  have hzz : z ∈ C := hzC (mem_ball_self (by positivity))
  have hk₁ : 0 < k₁ :=
    pos_of_mul_pos_left ((hC z hzz).1 ▸ hc_min.trans_le (hb₁ z).1) (hb0 z).le
  have hk₂ : 0 < k₂ :=
    pos_of_mul_pos_left ((hC z hzz).2 ▸ hc_min.trans_le (hb₂ z).1) (hb0 z).le
  have hBm : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  -- the localized potential
  obtain ⟨w, hw, hwne⟩ := exists_rough_potential hL hb hs
    ((ball_subset_ball (by linarith)).trans hzopen)
  have h2 : (0 : ℝ) < 2 * s := by positivity
  have h23 : 2 * s < 3 * s := by linarith
  obtain ⟨M, hc⟩ := exists_isCut_ctrBump (c := z) h2 h23
  set χ := ctrBump z h2 h23 with hχ
  have hin : ∀ x, x ∉ V → dist x z < 4 * s → dist x z ≤ s := fun x hxV hx => by
    by_contra h; push Not at h
    exact hxV (hann ⟨mem_ball.mpr hx, fun h' => by rw [mem_closedBall] at h'; linarith⟩)
  have hgrad : ∀ x, x ∉ V → gradVec χ x = 0 := fun x hx =>
    gradVec_ctrBump h2 h23 fun hsh => hx (hann ⟨ball_subset_ball (by linarith) hsh.1, fun h' =>
      hsh.2 (closedBall_subset_closedBall (by linarith) h')⟩)
  have hχb : VanishesBoxBdryR L χ := by
    have hz : ∀ x ∈ bdryCube3 L, χ x = 0 := fun x hx => by
      have h1 : 4 * s ≤ dist x z := by
        by_contra hn
        exact not_mem_openBox3_of_bdry hx (hzopen (mem_ball.mpr (not_le.mp hn)))
      exact ctrBump_eq_zero h2 h23 (by linarith)
    exact fun j y hy =>
      ⟨hz _ (boxPoint_mem_bdryCube3 j (abs_of_pos (by linarith)) hy),
        hz _ (boxPoint_mem_bdryCube3 j (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) hy)⟩
  set v := cutH1 hc w with hvdef
  have htr : v ∈ H10Box3 L hL := cutH1_mem_H10Box3_of_vanishes hc hL hχb w
  have hharm : IsHarmonicOffSet hL (isoMat3 γ₂) V v :=
    isHarmonicOffSet_cutH1 hL hc hgrad (fun x _ => by
      by_cases hx : dist x z < 3 * s
      · rw [(hC x (hzC (mem_ball.mpr (by linarith)))).2]
      · rw [hχ, ctrBump_eq_zero h2 h23 (not_lt.mp hx), zero_mul, zero_mul])
      (isWeakHarmonicMeas_const_mul hL k₂ hw)
  have hjet' : ∀ᵐ x ∂volume, x ∈ boxSetND b3 L → x ∉ V →
      gradProjCLM (v.1 x) = χ x • gradProjCLM (w.1 x) := by
    filter_upwards [(ae_restrict_iff' hBm).mp (cutH1_ae hc w)] with x hx hxB hxV
    rw [hvdef, hx hxB, gradProj_cutVec (hgrad x hxV)]
  -- Runge across the jump on `V`
  have hAo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ₂ x = 1 :=
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hVo1 x hx).2, one_smul]
  have hAk : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      isoMat3 γ₂ x = (k₂ * b x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    (ae_restrict_of_ae hVC).mono fun x hx hxV hxo => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, (hC x (hx hxV hxo)).2]
  have happ := patchRungeApprox_across_rough hL hc_min hk₂.ne' hb hE₂ hVU hV hVc hVo hVoc hVoV
    hVout hAo hAk v htr hharm
  -- weights
  have hCpos : 0 < C_max := hc_min.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  have hdiffb : ∀ x, |γ₁ x - γ₂ x| ≤ C_max := fun x => by
    rw [abs_le]; constructor <;> linarith [hb₁ x, hb₂ x]
  have hratiob : ∀ x, |-(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))| ≤ C_max / c_min * C_max := fun x => by
    have hg1 : 0 < γ₁ x := hc_min.trans_le (hb₁ x).1
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (hc_min.trans_le (hb₂ x).1) hg1)]
    refine mul_le_mul ?_ (hdiffb x) (abs_nonneg _) (by positivity)
    rw [div_le_div_iff₀ hg1 hc_min]
    nlinarith [hb₁ x, hb₂ x]
  have hratiob' : ∀ x, ‖γ₂ x / γ₁ x * (γ₁ x - γ₂ x)‖ ≤ C_max / c_min * C_max := fun x => by
    rw [Real.norm_eq_abs, ← abs_neg]; exact hratiob x
  have hWm : AEStronglyMeasurable (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) volume :=
    ((hm₂.div hm₁).mul (hm₁.sub hm₂)).aestronglyMeasurable
  set T := boxSetND b3 L \ V with hTdef
  have hTbox : T ⊆ boxSetND b3 L := sdiff_subset
  have hμT : volume.restrict T ≤ μBox3 L := Measure.restrict_mono hTbox le_rfl
  have hWC : ∀ x ∈ C, 0 < γ₂ x / γ₁ x * (γ₁ x - γ₂ x) := fun x hx => by
    have hbx := hb0 x
    rw [(hC x hx).1, (hC x hx).2]
    exact mul_pos (div_pos (mul_pos hk₂ hbx) (mul_pos hk₁ hbx)) (by nlinarith)
  -- `w ≥ 0` on `V`
  have hWV : ∀ᵐ x ∂volume, x ∈ V → 0 ≤ γ₂ x / γ₁ x * (γ₁ x - γ₂ x) := by
    filter_upwards [hVC] with x hx hxV
    by_cases hxo : x ∈ Vo
    · rw [(hVo1 x hxo).1, (hVo1 x hxo).2]; simp
    · exact (hWC x (hx hxV hxo)).le
  -- the monotonicity inequality off `V`, passed to `v`
  have hnn : 0 ≤ ∫ x in T, -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    refine nonneg_of_approx (w := fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))) hTbox subset_rfl
      hWm.neg.restrict hratiob v.1 fun ε hε => ?_
    obtain ⟨g, hg, hgU, hgε⟩ := happ ε hε
    refine ⟨_, hgε, ?_⟩
    beta_reduce
    set u := weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL g (hg.of_le (by norm_num)))
    have hneg := lift_mono_neg hL hc_min hE₁ hE₂ hm₁.aestronglyMeasurable
      hm₂.aestronglyMeasurable hb₁ hb₂ _ (hdtn g g hg hg hgU hgU)
    have hF : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2)
        (boxSetND b3 L) :=
      (integrable_norm_gradProj_sq u.1).bdd_mul hWm.restrict (Eventually.of_forall hratiob')
    have hsplit := integral_inter_add_sdiff hV.measurableSet hF
    have hVpos : 0 ≤ ∫ x in boxSetND b3 L ∩ V,
        γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (u.1 x)‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (hBm.inter hV.measurableSet), ae_restrict_of_ae hWV]
        with x hx hxw
      exact mul_nonneg (hxw hx.2) (by positivity)
    simp only [neg_mul, integral_neg]
    linarith
  -- the energy of `v` off `V` is positive
  have hballT : ball z s ⊆ T := fun x hx =>
    ⟨hzbox (ball_subset_ball (by linarith) hx), Set.disjoint_left.mp hhole hx⟩
  have hGint : IntegrableOn (fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2)
      T :=
    ((integrable_norm_gradProj_sq v.1).mono_measure hμT).bdd_mul hWm.restrict
      (Eventually.of_forall hratiob')
  have hG0 : 0 ≤ᵐ[volume.restrict T]
      fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (hBm.diff hV.measurableSet), ae_restrict_of_ae hjet']
      with x hx hxj
    by_cases hd : dist x z < 4 * s
    · exact mul_nonneg (hWC x (hzC (mem_ball.mpr hd))).le (by positivity)
    · have h3 : 3 * s ≤ dist x z := by linarith [not_lt.mp hd]
      simp [hxj hx.1 hx.2, hχ, ctrBump_eq_zero h2 h23 h3]
  -- the integral over `T` vanishes, so `∇w = 0` on `B(z, s)`
  have hzero : ∫ x in T, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (v.1 x)‖ ^ 2 = 0 := by
    simp only [neg_mul, integral_neg] at hnn
    exact le_antisymm (by linarith) (integral_nonneg_of_ae hG0)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hG0 hGint).mp hzero
  refine hwne (ae_restrict_of_ae ?_)
  filter_upwards [(ae_restrict_iff' (hBm.diff hV.measurableSet)).mp hae, hjet'] with x hx hxj hxb
  have hxT := hballT hxb
  have hd : dist x z ≤ 2 * s := by rw [mem_ball] at hxb; linarith
  have h1 := hx hxT
  have h3 := (mul_eq_zero.mp h1).resolve_left
    (hWC x (hzC (ball_subset_ball (by linarith) hxb))).ne'
  rw [hxj hxT.1 hxT.2, hχ, ctrBump_eq_one h2 h23 hd, one_smul] at h3
  simpa using h3

end MathlibExt.Analysis.Scattering.RoughLayerJump3D
