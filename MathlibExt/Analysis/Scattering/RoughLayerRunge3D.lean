/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PatchRungeApprox3D
public import MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D
public import MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D

/-!
# Runge approximation through a rough `W^{1,3}` layer

`PatchRungeApprox3D` crosses a jump when the conductivity is a constant `k` behind it. Here it is
`k b(x)` with `b ∈ W^{1,3}` between positive constants. The dual solution vanishes on the outer
region, so it solves `div (b ∇w) = 0` on the whole connecting set, and unique continuation for
`W^{1,3}` conductivities applies.

## Main results (0 hypotheses)

* `hasWeakGrad_zeroExt`: the zero extension of `w ∈ H¹₀(Q_L)` has a weak gradient on `ℝ³`.
* `val_ae_zero_of_rough_orth`: unique continuation in the cube for `b ∈ W^{1,3}`.
* `patchRungeApprox_across_rough`: Runge approximation from one patch, across the jump and through
  the rough layer.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughLayerRunge3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanRoughUCP3D
open MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## 1. The zero extension of `H¹₀(Q_L)` -/

/-- The gradient of `u ∈ H¹(Q_L)`, extended by zero. -/
def zeroExtGrad {L : ℝ} (u : H1Box3 L) : R3 → R3 :=
  (boxSetND b3 L).indicator fun x => gradProjCLM (u.1 x)

theorem memLp_zeroExtGrad {L : ℝ} (u : H1Box3 L) : MemLp (zeroExtGrad u) 2 volume := by
  unfold zeroExtGrad
  rw [memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  exact gradProjCLM.comp_memLp' (Lp.memLp u.1)

theorem inner_ibpTestVec (a : E4) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    inner ℝ a (ibpTestVec φ j x) = a 0 * gradVec φ x j + a j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp]
  fin_cases j <;> simp [Fin.succ] <;> ring

/-- Integration by parts for `w ∈ H¹₀(Q_L)` against any `C¹` function. -/
theorem integral_ibp_H10 {L : ℝ} (hL : 0 < L) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    ∫ x, ((w.1 x : E4) 0 * gradVec φ x j + (w.1 x : E4) j.succ * φ x) ∂(μBox3 L) = 0 := by
  rw [← inner_ibpTestLp_eq_zero_of_mem_H10 hL hφ j hw, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).coeFn_toLp]
    with x hx
  rw [ibpTestLp, hx, inner_ibpTestVec]

/-- **The zero extension of `w ∈ H¹₀(Q_L)` has weak gradient `1_Q ∇w` on `ℝ³`.** -/
theorem hasWeakGrad_zeroExt {L : ℝ} (hL : 0 < L) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) :
    HasWeakGrad (zeroExtVal w) (zeroExtGrad w) := by
  intro φ hφ hφc e
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hQ := measurableSet_boxSetND b3 L
  have i1 : ∀ j : Fin 3, Integrable (fun x => (w.1 x : E4) 0 * gradVec φ x j) (μBox3 L) :=
    fun j => integrable_coord_mul w.1 0
      (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hφ1 j))
  have i2 : ∀ j : Fin 3, Integrable (fun x => (w.1 x : E4) j.succ * φ x) (μBox3 L) :=
    fun j => integrable_coord_mul w.1 j.succ (memLp_two_μBox3_of_continuous L hφ.continuous)
  have hsum : ∫ x, ((∑ j : Fin 3, e j * ((w.1 x : E4) 0 * gradVec φ x j)) +
      ∑ j : Fin 3, e j * ((w.1 x : E4) j.succ * φ x)) ∂(μBox3 L) = 0 := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    have i3 : ∀ j : Fin 3, Integrable (fun x => e j * ((w.1 x : E4) 0 * gradVec φ x j +
        (w.1 x : E4) j.succ * φ x)) (μBox3 L) := fun j => ((i1 j).add (i2 j)).const_mul (e j)
    rw [integral_finsetSum _ fun j _ => i3 j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_ibp_H10 hL hw hφ1 j, mul_zero]
  rw [integral_add (integrable_finsetSum _ fun j _ => (i1 j).const_mul (e j))
    (integrable_finsetSum _ fun j _ => (i2 j).const_mul (e j))] at hsum
  have e1 : ∫ x, zeroExtVal w x * fderiv ℝ φ x e =
      ∫ x, ∑ j : Fin 3, e j * ((w.1 x : E4) 0 * gradVec φ x j) ∂(μBox3 L) := by
    rw [← integral_indicator hQ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [zeroExtVal, indicator_of_mem hx]
      rw [clm_apply_eq_sum (fderiv ℝ φ x) e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold gradVec; ring
    · simp only [zeroExtVal, indicator_of_notMem hx, zero_mul]
  have e2 : ∫ x, inner ℝ (zeroExtGrad w x) e * φ x =
      ∫ x, ∑ j : Fin 3, e j * ((w.1 x : E4) j.succ * φ x) ∂(μBox3 L) := by
    rw [← integral_indicator hQ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [zeroExtGrad, indicator_of_mem hx]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change e j * (w.1 x : E4) j.succ * φ x = _
      ring
    · simp only [zeroExtGrad, indicator_of_notMem hx, inner_zero_left, zero_mul]
  rw [e1, e2]; linarith

theorem gradient_apply_eq (φ : R3 → ℝ) (x : R3) (j : Fin 3) : gradient φ x j = gradVec φ x j := by
  have h : inner ℝ (gradient φ x) (EuclideanSpace.single j (1 : ℝ)) = gradient φ x j := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← h, inner_gradient_eq_fderiv]; rfl

/-- `∫_{ℝ³} b ⟪1_Q ∇w, ∇φ⟫ = ∫_Q b Σ_j ∂_j w ∂_j φ`. -/
theorem integral_zeroExtGrad {L : ℝ} (w : H1Box3 L) (b φ : R3 → ℝ) :
    ∫ x, b x * inner ℝ (zeroExtGrad w x) (gradient φ x) =
      ∫ x, b x * ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) := by
  rw [← integral_indicator (measurableSet_boxSetND b3 L)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L
  · simp only [zeroExtGrad, indicator_of_mem hx]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change gradient φ x j * (w.1 x : E4) j.succ = _
    rw [gradient_apply_eq, mul_comm]
  · simp only [zeroExtGrad, indicator_of_notMem hx, inner_zero_left, mul_zero]

/-! ## 2. Unique continuation in the cube -/

/-- **Unique continuation in the cube, `b ∈ W^{1,3}`.** Let `w ∈ H¹₀(Q_L)` have zero jet on a
nonempty open `Vo ⊆ V`, `V` open and preconnected, and `∫ b ∇w · ∇φ = 0` for `φ` supported in
`V`. Then `w = 0` a.e. on `V`. -/
theorem val_ae_zero_of_rough_orth {L c C R : ℝ} (hL : 0 < L) {b : R3 → ℝ} {db : R3 → R3}
    (hb : HabConductivityW13 b db c C R) {V Vo : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVo : IsOpen Vo) (hVoV : Vo ⊆ V) (hne : Vo.Nonempty) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → w.1 x = 0)
    (horth : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → tsupport φ ⊆ V →
      ∫ x, b x * ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) = 0) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hQ := measurableSet_boxSetND b3 L
  have hs : CondLocSol V b (zeroExtVal w) (zeroExtGrad w) :=
    { u2 := MemLp.memL2Loc (memLp_zeroExtVal w)
      du2 := memL2LocV_of_memLp (memLp_zeroExtGrad w)
      weak := hasWeakGrad_zeroExt hL hw
      eq := fun φ hφ _ hφV => by
        rw [integral_zeroExtGrad]; exact horth φ (hφ.of_le (by simp)) hφV }
  obtain ⟨q, hq⟩ := hne
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo q hq
  have h := unique_continuation_conductivity hb hV hVc hs (hVoV hq) hρ (by
    filter_upwards [(ae_restrict_iff' hQ).1 hwo] with x hx hxb
    by_cases hxQ : x ∈ boxSetND b3 L
    · simp only [zeroExtVal, indicator_of_mem hxQ]
      rw [hx hxQ (hρV hxb)]; rfl
    · simp only [zeroExtVal, indicator_of_notMem hxQ])
  rw [ae_restrict_iff' hQ]
  filter_upwards [h] with x hx hxQ hxV
  have := hx hxV
  simpa only [zeroExtVal, indicator_of_mem hxQ] using this

/-! ## 3. Across the jump -/

/-- If the jet of `w` vanishes a.e. on `Vo` and `A = k b • 1` a.e. on `V \ Vo`, then for `φ`
supported in `V`, `∫ A ∇w · ∇φ = k ∫ b ∇w · ∇φ`. -/
theorem h1AnisoBilin_embH1_eq_across_rough {L k : ℝ} (hL : 0 < L) {b : R3 → ℝ} {A : AnisoMatR 3}
    {V Vo : Set R3} {w : H1Box3 L} (hwo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → w.1 x = 0)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      A x = (k * b x) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ V) :
    h1AnisoBilin L A w (embH1 L hL φ hφ) =
      k * ∫ x, b x * ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) := by
  rw [← integral_const_mul]
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  dsimp only [embH1]
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp, hwo, hAV]
    with x hx hw hA
  rw [hx]
  by_cases hxV : x ∈ V
  · by_cases hxo : x ∈ Vo
    · have h0 : (w.1 x : E4) = 0 := hw hxo
      simp [h0, dotProduct]
    · rw [hA hxV hxo, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, jet4, mul_assoc]
  · have hg := gradVec_eq_zero_of_not_mem_tsupport (fun h => hxV (hsupp h))
    simp [jet4, hg, dotProduct, show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl]

/-- **Unique continuation for the dual solution, across the jump and through the rough layer.** -/
theorem val_ae_zero_across_rough_patch {L c_min C_max k c C R : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hk : k ≠ 0) {b : R3 → ℝ} {db : R3 → R3}
    (hb : HabConductivityW13 b db c C R) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {U V Vo : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      A x = (k * b x) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {F : H1Ambient L} (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g →
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hz : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), tsupport φ ⊆ V →
      h1AnisoBilin L A w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun φ hφ hsupp => by
    rw [neumann_identity_single hL hc_min hE hw hwF φ hφ
      (hF φ hφ (vanishesOnBdryOutside3D_of_tsupport hL hVU hsupp))]
    exact inner_embH1_eq_zero_of_vanish hL hFV _ hsupp
  have hvo := val_ae_zero_of_grad_orth hL hVo hVoc hVout hw fun φ hφ hsupp => by
    rw [← h1AnisoBilin_embH1_eq_of_one hL hAVo (hφ.of_le (by norm_num)) hsupp w]
    exact hz φ hφ (hsupp.trans hVoV)
  have hjo := jet_ae_zero_of_val_ae_zero hL w hVo hvo
  refine val_ae_zero_of_rough_orth hL hb hV hVc hVo hVoV (hVout.mono sdiff_subset) hw hjo
    fun φ hφ hsupp => ?_
  have h := hz φ hφ hsupp
  rw [h1AnisoBilin_embH1_eq_across_rough hL hjo hAV (hφ.of_le (by norm_num)) hsupp] at h
  exact (mul_eq_zero.mp h).resolve_left hk

/-- **Patch Runge approximation, across a jump and through a rough `W^{1,3}` layer.** -/
theorem patchRungeApprox_across_rough {L c_min C_max k c C R : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hk : k ≠ 0) {b : R3 → ℝ} {db : R3 → R3}
    (hb : HabConductivityW13 b db c C R) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {U V Vo : Set R3} (hVU : V ∩ bdryCube3 L ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo →
      A x = (k * b x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    PatchRungeApprox hL hc_min hE U V := by
  intro v hv0 hv ε hε
  set S := patchLiftRange hL hc_min hE U V
  have hperp : restrictOff L V v.1 ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro G hG
    have hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), VanishesOnBdryOutside3D L U g →
        ⟪zeroExtendOff hV.measurableSet G,
          (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ =
          0 := by
      intro g hg hgU
      rw [inner_zeroExtendOff, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨g, hg, hgU, rfl⟩)
    have hFV := zeroExtendOff_ae_zero hV.measurableSet G
    obtain ⟨w, hw, hwF⟩ :=
      exists_h10_weak_solution hL hc_min hE (zeroExtendOff hV.measurableSet G)
    have hjet := jet_ae_zero_of_val_ae_zero hL w hV
      (val_ae_zero_across_rough_patch hL hc_min hk hb hE hVU hV hVc hVo hVoc hVoV hVout hAVo hAV
        hFV hF hw hwF)
    rw [← inner_zeroExtendOff hV.measurableSet, ← hwF v hv0,
      h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
    exact hv w hw hjet
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hperp
  have hcl : restrictOff L V v.1 ∈ closure (S : Set (OffOuterL2 L V)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨g, hg, hgU, rfl⟩ := exists_of_mem_patchLiftRange hL hc_min hE hbS
  refine ⟨g, hg, hgU, ?_⟩
  set u := weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))
  have hnorm := norm_restrictOff_sq hV.measurableSet (u.1 - v.1)
  have hae : (fun x => ‖((u.1 - v.1 : H1Ambient L) x : E4)‖ ^ 2)
      =ᵐ[volume.restrict (boxSetND b3 L \ V)]
        fun x => ‖((u.1 x - v.1 x : E4))‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (Lp.coeFn_sub (u.1 : H1Ambient L) v.1)] with x hx
    rw [hx]; rfl
  rw [← integral_congr_ae hae, ← hnorm, map_sub]
  have hb' : ‖restrictOff L V u.1 - restrictOff L V v.1‖ < Real.sqrt ε := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hb
  calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ hb' (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

end MathlibExt.Analysis.Scattering.RoughLayerRunge3D
