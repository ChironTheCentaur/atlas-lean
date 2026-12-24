/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D
public import MathlibExt.Analysis.Scattering.RoughLayerJump3D

/-!
# Rough jump conductivity from two tiny patches, without a constant layer

`TwoPatchTouchingJump3D` assumes that the interior factors `b₁, b₂` are both `1` off a ball
`B(c, r₁)`, so each conductivity is constant in a layer along the inner side of the jump. Here the
layer is an unknown `W^{1,3}` function; only `b₁ = b₂` there is assumed.

## Main result (0 named hypotheses)

* `rough_jump_constant_calderon_3D_two_patch_rough_layer`.

## Scope

That the two factors agree in the layer is still a hypothesis. Recovering them there from the data
(boundary determination at a rough `∂D`) is not proved.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.TwoPatchRoughLayer3D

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
open MathlibExt.Analysis.Scattering.IsakovTopology3D (outerComp isPreconnected_shell)
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
  (openBox3 isOpen_openBox3 openBox3_subset ae_μBox3_mem_openBox3)
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

open MathlibExt.Analysis.Scattering.PatchJumpRecovery3D
open MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D
open MathlibExt.Analysis.Scattering.RoughLayerRunge3D (patchRungeApprox_across_rough)
open MathlibExt.Analysis.Scattering.RoughLayerJump3D

section Fused

variable {c : R3} {r₁ r₂ : ℝ}
variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
variable {b₁ b₂ : R3 → ℝ} {db₁ db₂ : R3 → R3} {c₃ C₃ c₄ C₄ R' : ℝ}

/-- **Rough background, unknown inclusion, rough interior, unknown jump constants and an unknown
rough layer, from two tiny patches (3D), no named hypotheses.** The hypotheses of
`rough_jump_constant_calderon_3D_two_patch_touching` with `b₁ = b₂ = 1` off `B(c, r₁)` replaced by
`b₁ = b₂` off `B(c, r₁)`. Then `k₁ = k₂`, `D₁ = D₂` and `γ₁ = γ₂` a.e. -/
theorem rough_jump_constant_calderon_3D_two_patch_rough_layer
    {L c_min C_max R₁ R₂ k₁ k₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hβ₁ : HabConductivityW13 β₁ dβ₁ c₁ C₁ R) (hβ₂ : HabConductivityW13 β₂ dβ₂ c₂ C₂ R)
    (hR₁ : 0 < R₁) (hRR₁ : R < R₁) (hR₁₂ : R₁ < R₂) (hR₂L : R₂ < L / 2)
    {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hBΩ : ball 0 R₂ ⊆ Ω)
    (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hsep₁ : Disjoint (closure D₁) (ball 0 R₂)) (hsep₂ : Disjoint (closure D₂) (ball 0 R₂))
    (hconn₁ : IsPreconnected (Ω \ (closure D₁ ∪ closedBall 0 R₁)))
    (hconn₂ : IsPreconnected (Ω \ (closure D₂ ∪ closedBall 0 R₁)))
    (hpR₁ : R₁ < ‖p‖) (hpR₂ : ‖p‖ < R₂)
    (hγβ₁ : ∀ x, x ∉ D₁ → γ₁ x = β₁ x) (hγβ₂ : ∀ x, x ∉ D₂ → γ₂ x = β₂ x)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    -- the interior model: two unknown constants and an unknown common rough layer
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk₁ : 0 < k₁) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k₁ * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k₂ * b₂ x)
    (hbc : ∀ x, r₁ ≤ dist x c → b₁ x = b₂ x)
    -- the connecting set of AH102a
    {W : Set R3} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWshell : ball c r₂ \ closedBall c r₁ ⊆ W)
    (hWcore : (W ∩ cubeRegion L D₁ D₂ R₁ p).Nonempty)
    (hWD : ∀ᵐ x ∂volume, x ∈ W → x ∉ cubeRegion L D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    -- the collar ball and its connecting set (for the constant)
    {V' : Set R3} (hV' : IsOpen V') (hV'c : IsPreconnected V')
    (hV'core : (V' ∩ cubeRegion L D₁ D₂ R₁ p).Nonempty)
    (hV'D : ∀ᵐ x ∂volume, x ∈ V' → x ∉ cubeRegion L D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    {z : R3} {s : ℝ} (hs : 0 < s) (hzD : ball z (4 * s) ⊆ D₁)
    (hzc : ∀ x ∈ ball z (4 * s), r₁ ≤ dist x c)
    (hann : ball z (4 * s) \ closedBall z s ⊆ V') (hhole : Disjoint (ball z s) V')
    -- the two patches
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    {pD pN : R3} (hpD : pD ∈ UD) (hpDb : pD ∈ bdryCube3 L)
    (hpDcl : pD ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (hpDD : pD ∉ closure D₁ ∪ closure D₂)
    (hpN : pN ∈ UN) (hpNb : pN ∈ bdryCube3 L)
    (hpNcl : pN ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (hpND : pN ∉ closure D₁ ∪ closure D₂)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    k₁ = k₂ ∧ D₁ = D₂ ∧ γ₁ =ᵐ[volume] γ₂ := by
  obtain ⟨hD, hβ⟩ := rough_jump_calderon_3D_two_patch_touching hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂
    hβ₁ hβ₂ hR₁ hRR₁ hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁
    hconn₂ hpR₁ hpR₂ hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hUD hUN hpD hpDb hpDcl hpDD hpN hpNb
    hpNcl hpND hpatch
  have hone : ∀ x, x ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁ → γ₁ x = 1 ∧ γ₂ x = 1 :=
    fun x hx => by
      simp only [mem_union, not_or, mem_closedBall_zero_iff, not_le] at hx
      rw [hγβ₁ x (fun h => hx.1.1 (subset_closure h)), hγβ₂ x (fun h => hx.1.2 (subset_closure h))]
      exact ⟨hβ₁.out x (by linarith), hβ₂.out x (by linarith)⟩
  obtain ⟨U, Vo, hGVo, hVo, hVoc, hVout, hVoU, hVoO, hdtn⟩ := exists_working_patch hL hc_min hE₁ hE₂
    (hR₁₂.trans hR₂L) hone hUD hUN hpD hpDb hpDcl hpDD hpN hpNb hpNcl hpND hpatch
  have hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx =>
    hone x (Set.disjoint_left.mp hVoO hx)
  have hΩo : Ω ⊆ openBox3 L := subset_openBox3_of_subset_box hL hΩ hΩbox
  have hVoD : ∀ x ∈ Vo, x ∉ D₁ := fun x hx hxD =>
    Set.disjoint_left.mp hVoO hx (Or.inl (Or.inl (subset_closure hxD)))
  set G := cubeRegion L D₁ D₂ R₁ p with hG
  -- a connecting set, joined to `Vo`
  have hjoin : ∀ S : Set R3, IsOpen S → IsPreconnected S → (S ∩ G).Nonempty →
      (∀ᵐ x ∂volume, x ∈ S → x ∉ G → x ∈ D₁ ∧ r₁ ≤ dist x c) →
      IsPreconnected (S ∪ Vo) ∧ (S ∪ Vo) ∩ bdryCube3 L ⊆ U ∧
        ∀ᵐ x ∂volume, x ∈ S ∪ Vo → x ∉ Vo → x ∈ {x : R3 | x ∈ D₁ ∧ r₁ ≤ dist x c} := by
    intro S hS hSc hSG hSD
    obtain ⟨q, hqS, hqG⟩ := hSG
    have hSo : S ⊆ openBox3 L := subset_openBox3_of_ae hL hS <| by
      filter_upwards [hSD] with x hx hxS
      by_cases hxG : x ∈ G
      · exact (cubeRegion_subset hxG).1
      · exact hΩo (hD₁Ω (hx hxS hxG).1)
    refine ⟨IsPreconnected.union q hqS (hGVo hqG) hSc hVoc, ?_, ?_⟩
    · rintro x ⟨hx | hx, hxb⟩
      · exact (not_mem_openBox3_of_bdry hxb (hSo hx)).elim
      · exact hVoU ⟨hx, hxb⟩
    · filter_upwards [hSD] with x hx hxV hxo
      exact hx (hxV.resolve_right hxo) fun h => hxo (hGVo h)
  set C := {x : R3 | x ∈ D₁ ∧ r₁ ≤ dist x c} with hCdef
  have hC : ∀ x ∈ C, γ₁ x = k₁ * b₁ x ∧ γ₂ x = k₂ * b₁ x := fun x hx => by
    rw [hin₁ x hx.1, hin₂ x (hD ▸ hx.1), hbc x hx.2]
    exact ⟨rfl, rfl⟩
  -- the jump constant
  obtain ⟨hVc, hVU, hVC⟩ := hjoin V' hV' hV'c hV'core hV'D
  have hzC : ball z (4 * s) ⊆ C := fun x hx => ⟨hzD hx, hzc x hx⟩
  have hzo : ball z (4 * s) ⊆ openBox3 L := hzD.trans (hD₁Ω.trans hΩo)
  have hhole' : Disjoint (ball z s) (V' ∪ Vo) :=
    disjoint_union_right.mpr ⟨hhole, Set.disjoint_left.mpr fun x hx hxo =>
      hVoD x hxo (hzD (ball_subset_ball (by linarith) hx))⟩
  have hle := jump_const_le_rough hL hc_min hb₁W hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hVU (hV'.union hVo) hVc hVo
    hVoc subset_union_right hVout hVo1 hC hVC hs hzC hzo (hann.trans subset_union_left) hhole' hdtn
  have hge := jump_const_le_rough hL hc_min hb₁W hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hVU (hV'.union hVo) hVc hVo
    hVoc subset_union_right hVout (fun x hx => (hVo1 x hx).symm) (fun x hx => (hC x hx).symm) hVC
    hs hzC hzo (hann.trans subset_union_left) hhole'
    (fun g h hg hh hgU hhU => (hdtn g h hg hh hgU hhU).symm)
  have hk : k₁ = k₂ := le_antisymm hle hge
  subst hk
  -- the interior
  obtain ⟨hWVc, hWU, hWC⟩ := hjoin W hW hWc hWcore hWD
  have hone' : ∀ {γ : R3 → ℝ}, (∀ x ∈ Vo, γ x = 1) →
      ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ x = 1 := fun hγ =>
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x hx, one_smul]
  have hlay : ∀ {γ : R3 → ℝ}, (∀ x ∈ C, γ x = k₁ * b₁ x) →
      ∀ᵐ x ∂(μBox3 L), x ∈ W ∪ Vo → x ∉ Vo →
        isoMat3 γ x = (k₁ * b₁ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun hγ =>
    (ae_restrict_of_ae hWC).mono fun x hx h1 h2 => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x (hx h1 h2)]
  have hγW : ∀ᵐ x ∂volume, x ∈ W ∪ Vo → γ₁ x = γ₂ x := by
    filter_upwards [hWC] with x hx hxV
    by_cases hxo : x ∈ Vo
    · rw [(hVo1 x hxo).1, (hVo1 x hxo).2]
    · rw [(hC x (hx hxV hxo)).1, (hC x (hx hxV hxo)).2]
  have hZ : HabermanBoxAlessandriniZero L hL b₁ b₂ :=
    interiorTransfer3D_patch_of_runge hr₁ hr₁₂ hL hc_min hE₁ hE₂ hm₁ hm₂ hb₁ hb₂ hk₁ hcL
      (fun x hx => hin₁ x (hcD (mem_ball.mpr hx)))
      (fun x hx => hin₂ x (hD ▸ hcD (mem_ball.mpr hx))) hbc (hW.union hVo) hγW
      (patchRungeApprox_across_rough hL hc_min hk₁.ne' hb₁W hE₁ hWU (hW.union hVo) hWVc hVo hVoc
        subset_union_right hVout (hone' fun x hx => (hVo1 x hx).1) (hlay fun x hx => (hC x hx).1))
      (patchRungeApprox_across_rough hL hc_min hk₁.ne' hb₁W hE₂ hWU (hW.union hVo) hWVc hVo hVoc
        subset_union_right hVout (hone' fun x hx => (hVo1 x hx).2) (hlay fun x hx => (hC x hx).2))
      (hWshell.trans subset_union_left) hdtn
  have hbb := haberman_w13_calderon_3D_of_boxZero hL hR'L hb₁W hb₂W hZ
  refine ⟨rfl, hD, ?_⟩
  filter_upwards [hβ, hbb] with x hx hx'
  by_cases hxD : x ∈ D₁
  · rw [hin₁ x hxD, hin₂ x (hD ▸ hxD), hx']
  · rw [hγβ₁ x hxD, hγβ₂ x (hD ▸ hxD), hx]

end Fused

end MathlibExt.Analysis.Scattering.TwoPatchRoughLayer3D
