/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PatchJumpRecovery3D

/-!
# Rough background plus a jump inclusion from two tiny patches, inclusions touching the boundary

`TwoPatchRoughJump3D` (AH105b) recovers a rough `W^{1,3}` background, an unknown jump inclusion,
the conductivity inside it and the jump constant from sources on one open patch and receivers on
another. It assumed `closure D_j ⊆` open cube, so that the conductivities are `1` in a layer along
all of `∂Q_L`. That assumption is dropped here: the inclusions may touch `∂Q_L`, and the
conductivities may be unknown up to `∂Q_L` there.

## What replaces it

Let `G = cubeRegion L D₁ D₂ R₁ p` be the component through `p` of the OPEN CUBE minus
`D̄₁ ∪ D̄₂ ∪ B̄(0, R₁)`. Each patch must contain one point of `∂Q_L` that lies in the closure of `G`
and outside `D̄₁ ∪ D̄₂`: some part of the patch can be reached from `p` inside the cube without
crossing an inclusion. The connecting sets `W` and `V'` of the interior model must meet `G`.

With hidden parts of `∂Q_L` unknown, patch data are not turned into full data. The four recovery
steps are run on patch data (`PatchJumpRecovery3D`).

## Results

1. `rough_jump_calderon_3D_two_patch_touching`: `D₁ = D₂` and `β₁ = β₂` a.e. No assumption on the
   conductivities inside the inclusions beyond the jump and the bounds.
2. `rough_jump_constant_calderon_3D_two_patch_touching`: with the interior model of #1199 and
   #1201 (including the constant layer inside `D`), also `k₁ = k₂` and `γ₁ = γ₂` a.e.

Still assumed: the constant layer inside `D` in result 2, and that both patches are reachable.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D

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

/-! ## Section 1: the region inside the cube -/

/-- The component through `p` of the open cube minus `D̄₁ ∪ D̄₂ ∪ B̄(0, R₁)`. -/
noncomputable def cubeRegion (L : ℝ) (D₁ D₂ : Set R3) (R₁ : ℝ) (p : R3) : Set R3 :=
  connectedComponentIn (openBox3 L \ (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁)) p

section Region

variable {L R₁ : ℝ} {D₁ D₂ : Set R3} {p : R3}

theorem isClosed_obstacle (D₁ D₂ : Set R3) (R₁ : ℝ) :
    IsClosed (closure D₁ ∪ closure D₂ ∪ closedBall (0 : R3) R₁) :=
  (isClosed_closure.union isClosed_closure).union isClosed_closedBall

theorem isOpen_cubeRegion : IsOpen (cubeRegion L D₁ D₂ R₁ p) :=
  ((isOpen_openBox3 L).sdiff (isClosed_obstacle D₁ D₂ R₁)).connectedComponentIn

theorem isPreconnected_cubeRegion : IsPreconnected (cubeRegion L D₁ D₂ R₁ p) :=
  isPreconnected_connectedComponentIn

theorem cubeRegion_subset :
    cubeRegion L D₁ D₂ R₁ p ⊆ openBox3 L \ (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁) :=
  connectedComponentIn_subset _ _

/-- A preconnected subset of the open cube that misses the obstacles and meets the region lies in
the region. -/
theorem subset_cubeRegion_of_meets {S : Set R3} (hS : IsPreconnected S)
    (hsub : S ⊆ openBox3 L \ (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁))
    (hne : (S ∩ cubeRegion L D₁ D₂ R₁ p).Nonempty) : S ⊆ cubeRegion L D₁ D₂ R₁ p := by
  obtain ⟨q, hqS, hqG⟩ := hne
  rw [cubeRegion, connectedComponentIn_eq hqG]
  exact hS.subset_connectedComponentIn hqS hsub

theorem outerComp_subset_cubeRegion {Ω : Set R3} (hR₁ : 0 < R₁) (hΩ : Ω ⊆ openBox3 L) :
    outerComp Ω (withCore D₁ R₁) (withCore D₂ R₁) p ⊆ cubeRegion L D₁ D₂ R₁ p := by
  refine connectedComponentIn_mono p fun x hx => ⟨hΩ hx.1, fun h => ?_⟩
  rw [closure_withCore D₁ hR₁, closure_withCore D₂ hR₁] at hx
  refine hx.2 ?_
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)

/-- An open set that lies a.e. in the open cube lies in the open cube. -/
theorem subset_openBox3_of_ae (hL : 0 < L) {W : Set R3} (hW : IsOpen W)
    (h : ∀ᵐ x ∂volume, x ∈ W → x ∈ openBox3 L) : W ⊆ openBox3 L := by
  intro x hx
  by_contra hn
  rw [mem_openBox3_iff] at hn
  push Not at hn
  obtain ⟨k, hk⟩ := hn
  have hO : IsOpen (W ∩ {y : R3 | L / 2 < |y k|}) :=
    hW.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs)
  have hx0 : 0 < |x k| := lt_of_lt_of_le (by positivity) hk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x hx
  have hn0 : 0 < ‖x‖ := hx0.trans_le (PiLp.norm_apply_le x k)
  set t := ε / (2 * ‖x‖) with ht
  have ht0 : 0 < t := by positivity
  have hne : (W ∩ {y : R3 | L / 2 < |y k|}).Nonempty := by
    refine ⟨(1 + t) • x, hball ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht0, ht]
      have : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp
      linarith
    · change L / 2 < |((1 + t) • x) k|
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith)]
      nlinarith
  refine (hO.measure_pos volume hne).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.mp h))
  exact fun hc => absurd (mem_openBox3_iff.mp (hc hy.1) k) (not_lt.mpr (le_of_lt hy.2))

/-- An open subset of the half-open cube lies in the open cube. -/
theorem subset_openBox3_of_subset_box (hL : 0 < L) {Ω : Set R3} (hΩ : IsOpen Ω)
    (h : Ω ⊆ boxSetND b3 L) : Ω ⊆ openBox3 L :=
  subset_openBox3_of_ae hL hΩ <| by
    filter_upwards [(ae_restrict_iff' (measurableSet_boxSetND b3 L)).mp (ae_μBox3_mem_openBox3 hL)]
      with x hx hxΩ using hx (h hxΩ)

/-- **A reachable boundary point gives a small good ball.** If `a ∈ ∂Q_L ∩ U` lies in the closure
of the region and off the inclusions, some ball `B(a, s) ⊆ U` misses the obstacles and meets the
open cube only inside the region. -/
theorem exists_good_ball (hR₁L : R₁ < L / 2) {U : Set R3} (hU : IsOpen U) {a : R3} (haU : a ∈ U)
    (hab : a ∈ bdryCube3 L) (hacl : a ∈ closure (cubeRegion L D₁ D₂ R₁ p))
    (haD : a ∉ closure D₁ ∪ closure D₂) :
    ∃ s > 0, ball a s ⊆ U ∧ Disjoint (ball a s) (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁) ∧
      ball a s ∩ openBox3 L ⊆ cubeRegion L D₁ D₂ R₁ p := by
  have haO : a ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁ := by
    rintro (h | h)
    · exact haD h
    · obtain ⟨-, j, hj⟩ := hab
      have h1 : |a j| ≤ ‖a‖ := PiLp.norm_apply_le a j
      have h2 := mem_closedBall_zero_iff.mp h
      linarith
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp
    (hU.inter (isClosed_obstacle D₁ D₂ R₁).isOpen_compl) a ⟨haU, haO⟩
  refine ⟨s, hs, hball.trans inter_subset_left,
    Set.disjoint_left.mpr fun x hx => (hball hx).2, ?_⟩
  refine subset_cubeRegion_of_meets ((convex_ball a s).inter (convex_openBox3 L)).isPreconnected
    (fun x hx => ⟨hx.2, (hball hx.1).2⟩) ?_
  obtain ⟨q, hqb, hqG⟩ := mem_closure_iff.mp hacl _ isOpen_ball (mem_ball_self hs)
  exact ⟨q, ⟨hqb, (cubeRegion_subset hqG).1⟩, hqG⟩

/-- The region with a good ball attached: open, preconnected, reaching outside the closed cube,
meeting `∂Q_L` only in the ball. -/
theorem region_union_ball (hL : 0 < L) {a : R3} (hab : a ∈ bdryCube3 L)
    (hacl : a ∈ closure (cubeRegion L D₁ D₂ R₁ p)) {s : ℝ} (hs : 0 < s) :
    IsOpen (cubeRegion L D₁ D₂ R₁ p ∪ ball a s) ∧
      IsPreconnected (cubeRegion L D₁ D₂ R₁ p ∪ ball a s) ∧
      ((cubeRegion L D₁ D₂ R₁ p ∪ ball a s) \ closedBox3 L).Nonempty ∧
      (cubeRegion L D₁ D₂ R₁ p ∪ ball a s) ∩ bdryCube3 L ⊆ ball a s := by
  obtain ⟨q, hqb, hqG⟩ := mem_closure_iff.mp hacl _ isOpen_ball (mem_ball_self hs)
  refine ⟨isOpen_cubeRegion.union isOpen_ball,
    IsPreconnected.union q hqG hqb isPreconnected_cubeRegion (convex_ball a s).isPreconnected,
    (ball_bdry_diff_closedBox3_nonempty hL hab hs).mono
      (sdiff_subset_sdiff_left subset_union_right), ?_⟩
  rintro x ⟨hx | hx, hxb⟩
  · exact (not_mem_openBox3_of_bdry hxb (cubeRegion_subset hx).1).elim
  · exact hx

end Region

/-! ## Section 2: one working patch from two reachable patches -/

/-- **One working patch.** From data with sources on `UD` and receivers on `UN`, both reachable,
and conductivities equal to `1` off the obstacles: a region `Vo ⊇ cubeRegion` that misses the
obstacles, is open and preconnected, reaches outside the closed cube and meets `∂Q_L` only in a set
`U`, with equal pairings for sources and receivers on `U`. -/
theorem exists_working_patch {L c_min C_max R₁ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) (hR₁L : R₁ < L / 2)
    {D₁ D₂ : Set R3} {p : R3}
    (hone : ∀ x, x ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁ → γ₁ x = 1 ∧ γ₂ x = 1)
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    {a b : R3} (haU : a ∈ UD) (hab : a ∈ bdryCube3 L)
    (hacl : a ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (haD : a ∉ closure D₁ ∪ closure D₂)
    (hbU : b ∈ UN) (hbb : b ∈ bdryCube3 L)
    (hbcl : b ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (hbD : b ∉ closure D₁ ∪ closure D₂)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    ∃ U Vo : Set R3, cubeRegion L D₁ D₂ R₁ p ⊆ Vo ∧ IsOpen Vo ∧ IsPreconnected Vo ∧
      (Vo \ closedBox3 L).Nonempty ∧ Vo ∩ bdryCube3 L ⊆ U ∧
      Disjoint Vo (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁) ∧
      HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂ := by
  obtain ⟨s, hs, hsU, hsO, hsG⟩ := exists_good_ball hR₁L hUD haU hab hacl haD
  obtain ⟨t, ht, htU, htO, -⟩ := exists_good_ball hR₁L hUN hbU hbb hbcl hbD
  have hGO : Disjoint (cubeRegion L D₁ D₂ R₁ p) (closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁) :=
    Set.disjoint_left.mpr fun x hx => (cubeRegion_subset hx).2
  obtain ⟨n1, n2, n3, n4⟩ := region_union_ball hL hbb hbcl ht
  have hA : ∀ x ∈ cubeRegion L D₁ D₂ R₁ p ∪ ball b t, isoMat3 γ₁ x = 1 ∧ isoMat3 γ₂ x = 1 :=
    fun x hx => by
      have h := hone x (Set.disjoint_left.mp (hGO.union_left htO) hx)
      constructor
      · rw [show isoMat3 γ₁ x = γ₁ x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, h.1, one_smul]
      · rw [show isoMat3 γ₂ x = γ₂ x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, h.2, one_smul]
  have h2 : 2 * (s / 2) = s := by ring
  have hdata := patchData_upgrade hL hc_min hE₁ hE₂ (n4.trans htU) n1 n2 n3
    (.of_forall fun x hx => (hA x hx).1) (.of_forall fun x hx => (hA x hx).2)
    (a := a) (r := s / 2) (by positivity) (by rwa [h2])
    (by rw [h2]; exact hsG.trans subset_union_left) hpatch
  obtain ⟨m1, m2, m3, m4⟩ := region_union_ball hL hab hacl (half_pos hs)
  exact ⟨ball a (s / 2), _, subset_union_left, m1, m2, m3, m4,
    hGO.union_left (hsO.mono_left (ball_subset_ball (by linarith))), hdata⟩

/-! ## Section 3: the theorems, no named hypotheses -/

section Fused

variable {c : R3} {r₁ r₂ : ℝ}
variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
variable {b₁ b₂ : R3 → ℝ} {db₁ db₂ : R3 → R3} {c₃ C₃ c₄ C₄ R' : ℝ}

/-- **Rough background and unknown inclusion from two tiny patches, inclusions touching `∂Q_L`
(3D), no named hypotheses.** The hypotheses of `rough_jump_calderon_3D` (#1154) with full data
replaced by sources on `UD` and receivers on `UN`. The inclusions `D_j ⊆ Ω ⊆ Q_L` may touch `∂Q_L`
and nothing is assumed there about `γ_j`. Each patch contains a point of `∂Q_L` off `D̄₁ ∪ D̄₂` in
the closure of the region reached from `p` inside the cube. Then `D₁ = D₂` and `β₁ = β₂` a.e. -/
theorem rough_jump_calderon_3D_two_patch_touching
    {L c_min C_max R₁ R₂ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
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
    -- the two patches
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    {pD pN : R3} (hpD : pD ∈ UD) (hpDb : pD ∈ bdryCube3 L)
    (hpDcl : pD ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (hpDD : pD ∉ closure D₁ ∪ closure D₂)
    (hpN : pN ∈ UN) (hpNb : pN ∈ bdryCube3 L)
    (hpNcl : pN ∈ closure (cubeRegion L D₁ D₂ R₁ p)) (hpND : pN ∉ closure D₁ ∪ closure D₂)
    (hpatch : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    D₁ = D₂ ∧ β₁ =ᵐ[volume] β₂ := by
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
  have hcB₁ : Disjoint (closure D₁) (closedBall 0 R₁) :=
    hsep₁.mono_right (closedBall_subset_ball hR₁₂)
  have hcB₂ : Disjoint (closure D₂) (closedBall 0 R₁) :=
    hsep₂.mono_right (closedBall_subset_ball hR₁₂)
  have hnD₁ : ∀ x : R3, ‖x‖ < R₂ → x ∉ D₁ := fun x hx hD =>
    disjoint_left.mp hsep₁ (subset_closure hD) (mem_ball_zero_iff.mpr hx)
  have hnD₂ : ∀ x : R3, ‖x‖ < R₂ → x ∉ D₂ := fun x hx hD =>
    disjoint_left.mp hsep₂ (subset_closure hD) (mem_ball_zero_iff.mpr hx)
  have hone₁ : ∀ x, x ∉ D₁ → R₁ ≤ ‖x‖ → γ₁ x = 1 := fun x hx hn => by
    rw [hγβ₁ x hx]; exact hβ₁.out x (by linarith)
  have hone₂ : ∀ x, x ∉ D₂ → R₁ ≤ ‖x‖ → γ₂ x = 1 := fun x hx hn => by
    rw [hγβ₂ x hx]; exact hβ₂.out x (by linarith)
  have hpB : p ∈ ball (0 : R3) R₂ := mem_ball_zero_iff.mpr hpR₂
  have hpc : p ∉ closure D₁ ∪ closure D₂ ∪ closedBall 0 R₁ := by
    rintro ((h | h) | h)
    · exact disjoint_left.mp hsep₁ h hpB
    · exact disjoint_left.mp hsep₂ h hpB
    · have := mem_closedBall_zero_iff.mp h; linarith
  have hVoD : Disjoint Vo (withCore D₁ R₁ ∪ withCore D₂ R₁) := by
    refine hVoO.mono_right ?_
    rintro x ((h | h) | (h | h))
    · exact Or.inl (Or.inl (subset_closure h))
    · exact Or.inr (ball_subset_closedBall h)
    · exact Or.inl (Or.inr (subset_closure h))
    · exact Or.inr (ball_subset_closedBall h)
  have hD : D₁ = D₂ := jump_inclusion_eq_patch hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hR₁ hΩ hΩo hD₁Ω
    hD₂Ω ((ball_subset_ball hR₁₂.le).trans hBΩ) hD₁m hD₂m hreg₁ hreg₂ hcB₁ hcB₂ hconn₁ hconn₂
    (hBΩ hpB) hpc hone₁ hone₂ hjump₁ hjump₂ hcork₁ hcork₂ hVo hVoc hVout hVoU
    ((outerComp_subset_cubeRegion hR₁ hΩo).trans hGVo) hVoD hdtn
  have hshell : ball (0 : R3) R₂ \ closedBall 0 R₁ ⊆ cubeRegion L D₁ D₂ R₁ p := by
    refine (isPreconnected_shell hR₁.le).subset_connectedComponentIn
      ⟨hpB, fun h => by have := mem_closedBall_zero_iff.mp h; linarith⟩ ?_
    rintro x ⟨hx, hxc⟩
    refine ⟨hΩo (hBΩ hx), ?_⟩
    rintro ((h | h) | h)
    · exact disjoint_left.mp hsep₁ h hx
    · exact disjoint_left.mp hsep₂ h hx
    · exact hxc h
  have hZ : HabermanBoxAlessandriniZero L hL β₁ β₂ :=
    backgroundTransfer3D_patch hL hc_min hE₁ hE₂ hm₁ hm₂ hb₁ hb₂ hR₁ hRR₁ hR₁₂ hR₂L
      (fun x hx => hγβ₁ x (hnD₁ x hx)) (fun x hx => hγβ₂ x (hnD₂ x hx))
      (fun x hx => by rw [hβ₁.out x hx, hβ₂.out x hx]) hVoU hVo hVoc hVout
      (fun x hx => (hVo1 x hx).1) (fun x hx => (hVo1 x hx).2) (hshell.trans hGVo) hdtn
  exact ⟨hD, haberman_w13_calderon_3D_of_boxZero hL (by linarith) hβ₁ hβ₂ hZ⟩

/-- **Rough background, unknown inclusion, rough interior and unknown jump constants from two tiny
patches, inclusions touching `∂Q_L` (3D), no named hypotheses.** The hypotheses of
`rough_jump_constant_calderon_3D` (#1201) with full data replaced by sources on `UD` and receivers
on `UN`, and `cubeRegion` (the region reached from `p` inside the cube) in place of `coreRegion`.
Unlike `rough_jump_constant_calderon_3D_of_two_open_patch` (AH105b), no clearance between the
inclusions and `∂Q_L` is assumed. Then `k₁ = k₂`, `D₁ = D₂` and `γ₁ = γ₂` a.e. -/
theorem rough_jump_constant_calderon_3D_two_patch_touching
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
    -- the interior model, with two unknown constants
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk₁ : 0 < k₁) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k₁ * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k₂ * b₂ x)
    (hb₁c : ∀ x, r₁ ≤ dist x c → b₁ x = 1) (hb₂c : ∀ x, r₁ ≤ dist x c → b₂ x = 1)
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
  have hC : ∀ x ∈ C, γ₁ x = k₁ ∧ γ₂ x = k₂ := fun x hx => by
    rw [hin₁ x hx.1, hb₁c x hx.2, hin₂ x (hD ▸ hx.1), hb₂c x hx.2, mul_one, mul_one]
    exact ⟨rfl, rfl⟩
  -- the jump constant
  obtain ⟨hVc, hVU, hVC⟩ := hjoin V' hV' hV'c hV'core hV'D
  have hzC : ball z (4 * s) ⊆ C := fun x hx => ⟨hzD hx, hzc x hx⟩
  have hzo : ball z (4 * s) ⊆ openBox3 L := hzD.trans (hD₁Ω.trans hΩo)
  have hhole' : Disjoint (ball z s) (V' ∪ Vo) :=
    disjoint_union_right.mpr ⟨hhole, Set.disjoint_left.mpr fun x hx hxo =>
      hVoD x hxo (hzD (ball_subset_ball (by linarith) hx))⟩
  have hle := jump_const_le_patch hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hVU (hV'.union hVo) hVc hVo
    hVoc subset_union_right hVout hVo1 hC hVC hs hzC hzo (hann.trans subset_union_left) hhole' hdtn
  have hge := jump_const_le_patch hL hc_min hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hVU (hV'.union hVo) hVc hVo
    hVoc subset_union_right hVout (fun x hx => (hVo1 x hx).symm) (fun x hx => (hC x hx).symm) hVC
    hs hzC hzo (hann.trans subset_union_left) hhole'
    (fun g h hg hh hgU hhU => (hdtn g h hg hh hgU hhU).symm)
  have hk : k₁ = k₂ := le_antisymm hle hge
  subst hk
  -- the interior
  obtain ⟨hWVc, hWU, hWC⟩ := hjoin W hW hWc hWcore hWD
  have hZ : HabermanBoxAlessandriniZero L hL b₁ b₂ :=
    interiorTransfer3D_patch hr₁ hr₁₂ hL hc_min hE₁ hE₂ hm₁ hm₂ hb₁ hb₂ hk₁ hcL
      (fun x hx => hin₁ x (hcD (mem_ball.mpr hx)))
      (fun x hx => hin₂ x (hD ▸ hcD (mem_ball.mpr hx)))
      (fun x hx => by rw [hb₁c x hx, hb₂c x hx]) hWU (hW.union hVo) hWVc hVo hVoc
      subset_union_right hVout (fun x hx => (hVo1 x hx).1) (fun x hx => (hVo1 x hx).2)
      (hWC.mono fun x hx h1 h2 => (hC x (hx h1 h2)).1)
      (hWC.mono fun x hx h1 h2 => (hC x (hx h1 h2)).2) (hWshell.trans subset_union_left) hdtn
  have hbb := haberman_w13_calderon_3D_of_boxZero hL hR'L hb₁W hb₂W hZ
  refine ⟨rfl, hD, ?_⟩
  filter_upwards [hβ, hbb] with x hx hx'
  by_cases hxD : x ∈ D₁
  · rw [hin₁ x hxD, hin₂ x (hD ▸ hxD), hx']
  · rw [hγβ₁ x hxD, hγβ₂ x (hD ▸ hxD), hx]

end Fused

end MathlibExt.Analysis.Scattering.TwoPatchTouchingJump3D
