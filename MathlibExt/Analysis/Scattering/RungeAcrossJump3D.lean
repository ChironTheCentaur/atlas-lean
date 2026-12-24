/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovJumpUniquenessOuter3D

/-!
# Runge approximation across a constant-jump interface (AH102a rung 1)

`RungeOuterSupport3D.runge_density` needs the conductivity to be the identity on the whole
excluded region `V`. Here `V` may cross the boundary of an inclusion: the conductivity is `1` on
an open preconnected `Vo ⊆ V` that reaches outside the closed cube, and a constant `k • 1`
(`k ≠ 0`) a.e. on `V \ Vo`. No regularity of the interface is used.

## Unique continuation across the jump (`val_ae_zero_across_jump`)

Let `w ∈ H¹₀(Q_L)` be the dual solution (`∫ A ∇w · ∇e = ⟪F, e⟫`, `F = 0` on `V`, `F` orthogonal to
all lifts). On `Vo` the old argument applies (`val_ae_zero_of_outer`): the jet of `w` vanishes
a.e. on `Vo`. Hence `A ∇w = k ∇w` a.e. on all of `V` (on `Vo` both sides vanish, off `Vo` the
conductivity is `k • 1`), so for every test `φ` supported in `V`,
`k ∫ ∇w · ∇φ = ∫ A ∇w · ∇φ = ⟪F, (φ, ∇φ)⟫ = 0`: the zero extension of `w` is weakly harmonic on
all of `V`, and harmonic unique continuation on `V` (it vanishes outside the cube) gives `w = 0`
a.e. on `V`.

This is the step that lets the interior transfer of `RoughJumpInteriorCalderon3D` pass from the
outer region, through the collar inside the inclusion where the conductivity is the constant `k`,
to the rough interior.

## Attribution

Runge approximation by duality and unique continuation is classical (Lax 1956; Malgrange 1955).
The two-step continuation across a piecewise-constant interface, and the Lean proof, are ours.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RungeAcrossJump3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

open MeasureTheory Filter Topology Real Matrix Set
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

/-! ## 1. The bilinear form on `V` -/

/-- If the jet of `w` vanishes a.e. on `Vo` and `A = k • 1` a.e. on `V \ Vo`, then for `φ`
supported in `V`, `∫ A ∇w · ∇φ = k ∫ ∇w · ∇φ`. -/
lemma h1AnisoBilin_embH1_eq_across {L k : ℝ} (hL : 0 < L) {A : AnisoMatR 3} {V Vo : Set R3}
    {w : H1Box3 L} (hwo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → w.1 x = 0)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ V) :
    h1AnisoBilin L A w (embH1 L hL φ hφ) =
      k * ∫ x, ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j ∂(μBox3 L) := by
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
      simp [dotProduct, jet4]
  · have hg := gradVec_eq_zero_of_not_mem_tsupport (fun h => hxV (hsupp h))
    simp [jet4, hg, dotProduct, show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl]

/-! ## 2. Unique continuation across the jump -/

/-- **Unique continuation for the dual solution across a constant jump.** -/
theorem val_ae_zero_across_jump {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {V Vo : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {F : H1Ambient L} (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hwF : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A w e = ⟪F, e.1⟫) :
    ∀ᵐ x ∂(μBox3 L), x ∈ V → (w.1 x : E4) 0 = 0 := by
  have hFVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → F x = 0 := hFV.mono fun x hx hxo => hx (hVoV hxo)
  have hvo := val_ae_zero_of_outer hL hc_min hE hVo hVoc hVout hAVo hFVo hF hw hwF
  have hjo := jet_ae_zero_of_val_ae_zero hL w hVo hvo
  -- the zero extension is weakly harmonic on all of `V`
  have hharm : IsWeaklyHarmonicOnReal V (zeroExtVal w) := by
    intro φ hφ _ hsupp
    have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top hφ
    have e1 : ∫ y, Δ φ y * zeroExtVal w y =
        ∫ y, (w.1 y : E4) 0 * Δ φ y ∂(μBox3 L) := by
      unfold zeroExtVal
      rw [← integral_indicator (measurableSet_boxSetND b3 L)]
      congr 1; funext y
      by_cases hy : y ∈ boxSetND b3 L <;> simp [hy, mul_comm]
    have e2 := integral_val_laplacian_add_grad_eq_zero hL hφ2 hw
    have hia : Integrable (fun x => (w.1 x : E4) 0 * Δ φ x) (μBox3 L) :=
      integrable_coord_mul w.1 0 (continuous_laplacian hφ2)
    have hib : Integrable (fun x => ∑ j : Fin 3,
        (w.1 x : E4) j.succ * gradVec φ x j) (μBox3 L) :=
      integrable_finsetSum _ fun j _ =>
        integrable_coord_mul w.1 j.succ (continuous_gradVec_coord_h1 (hφ2.of_le (by norm_num)) j)
    rw [integral_add hia hib] at e2
    have e3 : k * ∫ x, ∑ j : Fin 3, (w.1 x : E4) j.succ * gradVec φ x j
        ∂(μBox3 L) = 0 := by
      rw [← h1AnisoBilin_embH1_eq_across hL hjo hAV (hφ2.of_le (by norm_num)) hsupp,
        neumann_identity hL hc_min hE hF hw hwF φ hφ2]
      exact inner_embH1_eq_zero_of_vanish hL hFV _ hsupp
    have e3' := (mul_eq_zero.mp e3).resolve_left hk
    rw [e1]; linarith
  have hWo : IsOpen (V \ closedBox3 L) := hV.sdiff (isCompact_closedBox3 L).isClosed
  have hzero : ∀ᵐ x ∂(volume.restrict (V \ closedBox3 L)), zeroExtVal w x = 0 := by
    rw [ae_restrict_iff' hWo.measurableSet]
    refine Eventually.of_forall fun x hx => ?_
    have : x ∉ boxSetND b3 L := fun h => hx.2 (boxSetND_subset_closedBox3 L h)
    simp [zeroExtVal, this]
  have hne : (V \ closedBox3 L).Nonempty := by
    obtain ⟨x, hx⟩ := hVout; exact ⟨x, hVoV hx.1, hx.2⟩
  have h := ae_eq_zero_of_weaklyHarmonic hV hVc (memLp_zeroExtVal w) hharm hWo sdiff_subset hne
    hzero
  rw [ae_restrict_iff' hV.measurableSet] at h
  have h' : ∀ᵐ x ∂(μBox3 L), x ∈ V → zeroExtVal w x = 0 := ae_restrict_of_ae h
  filter_upwards [h', ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxQ hxV
  have := hx hxV
  simpa [zeroExtVal, hxQ] using this

/-! ## 3. Runge orthogonality and density across the jump -/

/-- **Runge orthogonality across a constant jump.** -/
theorem runge_orthogonal_across {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {V Vo : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {F : H1Ambient L} (hFV : ∀ᵐ x ∂(μBox3 L), x ∈ V → F x = 0)
    (hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪F, (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ = 0)
    {v : H1Box3 L} (hvt : HasC2Trace hL v) (hv : IsHarmonicOffOuter hL A V v) :
    ⟪F, v.1⟫ = 0 := by
  obtain ⟨w, hw, hwF⟩ := exists_h10_weak_solution hL hc_min hE F
  obtain ⟨φ, hφ, hvφ⟩ := hvt
  have hval := val_ae_zero_across_jump hL hc_min hk hE hV hVc hVo hVoc hVoV hVout hAVo hAV
    hFV hF hw hwF
  have hjet := jet_ae_zero_of_val_ae_zero hL w hV hval
  rw [← neumann_identity_of_trace hL hc_min hE hF hw hwF φ hφ hvφ,
    h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]
  exact hv w hw hjet

/-- **Runge density across a constant jump.** Every `v` with a `C²` trace that is `A`-harmonic
away from `V` is, on `Q_L \ V`, an `H¹` limit of lifts of `C²` boundary data. -/
theorem runge_density_across {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {V Vo : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    {v : H1Box3 L} (hvt : HasC2Trace hL v) (hv : IsHarmonicOffOuter hL A V v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), ∫ x in boxSetND b3 L \ V,
      ‖((weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 x -
        v.1 x : E4)‖ ^ 2 < ε := by
  set S := liftRange hL hc_min hE V
  have hperp : restrictOff L V v.1 ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro G hG
    have hF : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g), ⟪zeroExtendOff hV.measurableSet G,
        (weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1⟫ =
          0 := by
      intro g hg
      rw [inner_zeroExtendOff, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    have := runge_orthogonal_across hL hc_min hk hE hV hVc hVo hVoc hVoV hVout hAVo hAV
      (zeroExtendOff_ae_zero hV.measurableSet G) hF hvt hv
    rwa [inner_zeroExtendOff] at this
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hperp
  have hcl : restrictOff L V v.1 ∈ closure (S : Set (OffOuterL2 L V)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨g, hg, rfl⟩ := exists_of_mem_liftRange hL hc_min hE hbS
  refine ⟨g, hg, ?_⟩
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

/-- **`RungeOuterApprox` across a constant jump** (the form used by the transfer arguments). -/
theorem rungeOuterApprox_across {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hk : k ≠ 0) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {V Vo : Set R3} (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo)
    (hVoc : IsPreconnected Vo) (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hAVo : ∀ᵐ x ∂(μBox3 L), x ∈ Vo → A x = 1)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → A x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    RungeOuterApprox hL hc_min hE V :=
  fun _ hvt hv _ hε => runge_density_across hL hc_min hk hE hV hVc hVo hVoc hVoV hVout hAVo hAV
    hvt hv hε

end MathlibExt.Analysis.Scattering.RungeAcrossJump3D
