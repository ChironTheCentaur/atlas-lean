/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BackgroundTransfer3D
public import MathlibExt.Analysis.Scattering.RungeAcrossJump3D

/-!
# AH102a: the conductivity inside the jump inclusion as well (3D)

`BackgroundTransfer3D.rough_jump_calderon_3D` (AH97b, #1154) recovers the inclusion `D₁ = D₂` and
the rough `W^{1,3}` background `β₁ = β₂` off it. Here the conductivity is recovered inside the
inclusion too, so `γ₁ = γ₂` a.e. on the whole space.

## The model inside the inclusion

`γ_j = k β̃_j` on `D_j`, where `k > 0` is a constant (the same for `j = 1, 2`) and `β̃_j` is a
Haberman conductivity (`HabConductivityW13`: `W^{1,3}`, bounded above and below) equal to `1` off a
ball `B(c, r₁)` with `B(c, r₂) ⊆ D₁` (`r₁ < r₂`). So next to `∂D` the conductivity jumps from `1`
(outside) to `k` (inside), and the rough part sits strictly inside `D`, behind a collar where
`γ = k`. Neither `β̃_j` nor the position of the rough part relative to the background is known
beyond these conditions; `k` is assumed known and equal for both conductivities.

## Why the extra hypotheses

* Haberman's theorem (#1120) needs a `W^{1,3}` conductivity on the cube. Any function equal to
  `γ_j` near `∂D` would be `W^{1,3}` across the jump, so it cannot be applied to `γ_j` or to any
  extension of `γ_j|_D` that agrees with `γ_j` near `∂D`: the rough part must be separated from
  `∂D`.
* The Runge step from outside into `D` needs unique continuation through the collar. Unique
  continuation for `div(β ∇u) = 0` with `β ∈ W^{1,3}` is the critical drift class and is not
  available; for a constant `k` it is harmonic unique continuation, which passes the jump
  (`RungeAcrossJump3D.val_ae_zero_across_jump`, no interface regularity).
* The collar values must agree (`γ₁ = γ₂ = k` there); recovering `k` itself (boundary
  determination of the jump) is not attempted.

## Results

1. `interiorTransfer3D` (the interior transfer): equal weak DtN maps give the box Alessandrini
   identity `HabermanBoxAlessandriniZero L β̃₁ β̃₂`. Cut-off `χ` at `c` (`= 1` on `B̄(c, r₁)`,
   support in `B(c, r₂)`), Runge across the jump on `V \ Q_L`, limit as in #1154.
2. `rough_jump_interior_calderon_3D` (no named hypotheses): under the hypotheses of
   `rough_jump_calderon_3D` and the interior model, `D₁ = D₂` and `γ₁ = γ₂` a.e.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D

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
open MathlibExt.Analysis.Scattering.BoxC2Dense3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.RoughJumpInclusionCalderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (boxPoint)
open MathlibExt.Analysis.Scattering.BackgroundTransfer3D
open MathlibExt.Analysis.Scattering.RungeAcrossJump3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: the cut-off at `c` -/

section Cut

/-- The smooth bump at `c`, `= 1` on `B̄(c, r₁)`, supported in `B(c, r₂)`. -/
def ctrBump (c : R3) {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) : ContDiffBump c :=
  ⟨r₁, r₂, h0, h⟩

variable {c : R3} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂)

theorem ctrBump_eq_one {x : R3} (hx : dist x c ≤ r₁) : ctrBump c h0 h x = 1 :=
  (ctrBump c h0 h).one_of_mem_closedBall (mem_closedBall.mpr hx)

theorem ctrBump_eq_zero {x : R3} (hx : r₂ ≤ dist x c) : ctrBump c h0 h x = 0 :=
  (ctrBump c h0 h).zero_of_le_dist hx

/-- `∇χ = 0` off the open shell `r₁ < dist x c < r₂`. -/
theorem gradVec_ctrBump {x : R3} (hx : x ∉ ball c r₂ \ closedBall c r₁) :
    gradVec (ctrBump c h0 h) x = 0 := by
  have hfd : fderiv ℝ (ctrBump c h0 h) x = 0 := by
    by_cases h1 : dist x c ≤ r₁
    · refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [ctrBump_eq_one h0 h h1]; exact (ctrBump c h0 h).le_one
    · have h2 : r₂ ≤ dist x c := by
        by_contra h2
        exact hx ⟨mem_ball.mpr (by linarith), fun hc => h1 (mem_closedBall.mp hc)⟩
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [ctrBump_eq_zero h0 h h2]; exact (ctrBump c h0 h).nonneg
  funext i
  simp [gradVec, hfd]

theorem exists_isCut_ctrBump : ∃ M, IsCut (ctrBump c h0 h) M := by
  set f := ctrBump c h0 h
  have hfc : Continuous (fun x => fderiv ℝ f x) :=
    (f.contDiff (n := 1)).continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ :=
    hfc.bounded_above_of_compact_support (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max 1 C, f.contDiff, le_max_of_le_left zero_le_one, fun x => ?_, fun x j => ?_⟩
  · rw [abs_of_nonneg f.nonneg]; exact f.le_one.trans (le_max_left _ _)
  · have h1 : |gradVec f x j| ≤ ‖fderiv ℝ f x‖ := by
      have := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)
      rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 j, mul_one,
        Real.norm_eq_abs] at this
    exact h1.trans ((hC x).trans (le_max_right _ _))

theorem vanishes_ctrBump {L : ℝ} (hcL : ‖c‖ + r₂ ≤ L / 2) :
    VanishesBoxBdryR L (ctrBump c h0 h) := fun j y _ => by
  have key : ∀ {t : ℝ}, |t| = L / 2 → ctrBump c h0 h (boxPoint b3 j t y) = 0 := by
    intro t ht
    refine ctrBump_eq_zero h0 h ?_
    have h1 := norm_boxPoint_ge (L := L) j y ht
    have h2 := norm_sub_norm_le (boxPoint b3 j t y) c
    rw [dist_eq_norm]; linarith
  have hL : 0 ≤ L := by linarith [norm_nonneg c, h0, h]
  refine ⟨key (abs_of_nonneg (by linarith)), key ?_⟩
  rw [abs_of_nonpos (by linarith)]; ring

/-! ## Section 2: scaling and the interior transfer -/

/-- A weakly `β`-harmonic function is weakly `(k β)`-harmonic. -/
theorem isWeakHarmonicMeas_const_mul {L : ℝ} (hL : 0 < L) (k : ℝ) {β : R3 → ℝ}
    {v : H1Box3 L} (hv : IsWeakHarmonicMeas L hL (isoMat3 β) v) :
    IsWeakHarmonicMeas L hL (isoMat3 fun x => k * β x) v := fun e he => by
  have h := hv e he
  rw [h1AnisoBilin_isoMat3] at h ⊢
  simp_rw [mul_assoc]
  rw [integral_const_mul, h, mul_zero]

include h0 h in
/-- **The interior transfer.** For bounded measurable `γ_j` with equal weak DtN maps: if
`γ_j = k β_j` on `B(c, r₂)` (`k > 0`), `β₁ = β₂` off `B(c, r₁)`, the cut-off at `c` vanishes on
`∂Q_L`, and `V ⊇ B(c,r₂) \ B̄(c,r₁)` is open preconnected, containing an open preconnected `Vo`
that reaches outside the closed cube with `γ_j = 1` on `Vo` and `γ_j = k` a.e. on `V \ Vo`, then
the box Alessandrini identity holds for `β₁, β₂`. -/
theorem interiorTransfer3D {L c_min C_max k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ β₁ β₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)) {V Vo : Set R3}
    (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hk : 0 < k) (hcL : ‖c‖ + r₂ ≤ L / 2)
    (hγβ₁ : ∀ x, dist x c < r₂ → γ₁ x = k * β₁ x) (hγβ₂ : ∀ x, dist x c < r₂ → γ₂ x = k * β₂ x)
    (hββ : ∀ x, r₁ ≤ dist x c → β₁ x = β₂ x)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVo : IsOpen Vo) (hVoc : IsPreconnected Vo)
    (hVoV : Vo ⊆ V) (hVout : (Vo \ closedBox3 L).Nonempty)
    (hVo₁ : ∀ x ∈ Vo, γ₁ x = 1) (hVo₂ : ∀ x ∈ Vo, γ₂ x = 1)
    (hV₁ : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ₁ x = k)
    (hV₂ : ∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ₂ x = k)
    (hshell : ball c r₂ \ closedBall c r₁ ⊆ V)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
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
  have htr : ∀ v : H1Box3 L, HasC2TraceH1 hL (cutH1 hc v) := fun v =>
    ⟨0, contDiff_const, by
      rw [embH1_zero, sub_zero]; exact cutH1_mem_H10Box3_of_vanishes hc hL hχb v⟩
  have hAo : ∀ {γ : R3 → ℝ}, (∀ x ∈ Vo, γ x = 1) →
      ∀ᵐ x ∂(μBox3 L), x ∈ Vo → isoMat3 γ x = 1 := fun hγ =>
    Eventually.of_forall fun x hx => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hγ x hx, one_smul]
  have hAk : ∀ {γ : R3 → ℝ}, (∀ᵐ x ∂volume, x ∈ V → x ∉ Vo → γ x = k) →
      ∀ᵐ x ∂(μBox3 L), x ∈ V → x ∉ Vo → isoMat3 γ x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun hγ => (ae_restrict_of_ae hγ).mono fun x hx hxV hxo => by
      rw [show isoMat3 _ x = _ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hx hxV hxo]
  have hRu₁ := rungeOuterApprox_across hL hc_min hk.ne' hE₁ hV hVc hVo hVoc hVoV hVout
    (hAo hVo₁) (hAk hV₁)
  have hRu₂ := rungeOuterApprox_across hL hc_min hk.ne' hE₂ hV hVc hVo hVoc hVoV hVout
    (hAo hVo₂) (hAk hV₂)
  have hZ := habermanBoxAlessandriniZero_of_equalDtN_uncond hL hc_min hdtn
  have hbox : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  set T := boxSetND b3 L \ V with hTdef
  have hTsub : T ⊆ boxSetND b3 L := sdiff_subset
  have hTm : MeasurableSet T := hbox.diff hV.measurableSet
  have hK : ∀ x, |γ₁ x - γ₂ x| ≤ C_max - c_min := fun x =>
    abs_sub_le_iff.mpr ⟨by linarith [(hb₁ x).2, (hb₂ x).1], by linarith [(hb₁ x).1, (hb₂ x).2]⟩
  -- on `V`, `γ₁ = γ₂` a.e., hence `β₁ = β₂` a.e.
  have hγV : ∀ᵐ x ∂volume, x ∈ V → γ₁ x = γ₂ x := by
    filter_upwards [hV₁, hV₂] with x h1 h2 hxV
    by_cases hxo : x ∈ Vo
    · rw [hVo₁ x hxo, hVo₂ x hxo]
    · rw [h1 hxV hxo, h2 hxV hxo]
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
    obtain ⟨g₂, hg₂, h₂⟩ := hRu₂ _ (htr v₂) hw₂ ε hε
    obtain ⟨g₁, hg₁, h₁⟩ := hRu₁ _ (htr v₁) hw₁ ε hε
    refine ⟨_, _, h₂, h₁, ?_⟩
    have hz := hZ _ _ (weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁
      (embH1 L hL g₁ (hg₁.of_le (by norm_num))))
      (weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂
        (embH1 L hL g₂ (hg₂.of_le (by norm_num))))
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

end Cut

/-! ## Section 3: the fused theorem, no named hypotheses -/

section Fused

variable {c : R3} {r₁ r₂ : ℝ}
variable {β₁ β₂ : R3 → ℝ} {dβ₁ dβ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}
variable {b₁ b₂ : R3 → ℝ} {db₁ db₂ : R3 → R3} {c₃ C₃ c₄ C₄ R' : ℝ}

/-- **AH102a: rough `W^{1,3}` background, unknown jump inclusion, and a rough `W^{1,3}`
conductivity inside the inclusion (3D), no named hypotheses.** Under the hypotheses of
`rough_jump_calderon_3D` (`γ_j = β_j` off `D_j`, Haberman backgrounds `β_j`, jump across
`∂D_j`), suppose inside the inclusion `γ_j = k b_j` with `k > 0` fixed and `b_j` Haberman
conductivities (`= 1` off `B(0, R')`, `R' < L/2`) equal to `1` off `B(c, r₁)`, where
`B(c, r₂) ⊆ D₁`, `r₁ < r₂`, `‖c‖ + r₂ ≤ L/2`; and suppose an open preconnected `W` contains the
shell `B(c,r₂) \ B̄(c,r₁)`, meets the outer region `coreRegion D₁ D₂ R₁ p`, and outside it lies
a.e. in `D₁ \ B(c, r₁)`. Then equal weak DtN maps give `D₁ = D₂` and `γ₁ = γ₂` a.e. -/
theorem rough_jump_interior_calderon_3D
    {L c_min C_max R₁ R₂ k : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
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
    (hVout : (coreRegion D₁ D₂ R₁ p \ closedBox3 L).Nonempty)
    -- the interior model
    (hb₁W : HabConductivityW13 b₁ db₁ c₃ C₃ R') (hb₂W : HabConductivityW13 b₂ db₂ c₄ C₄ R')
    (hR'L : R' < L / 2) (hk : 0 < k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcL : ‖c‖ + r₂ ≤ L / 2) (hcD : ball c r₂ ⊆ D₁)
    (hin₁ : ∀ x ∈ D₁, γ₁ x = k * b₁ x) (hin₂ : ∀ x ∈ D₂, γ₂ x = k * b₂ x)
    (hb₁c : ∀ x, r₁ ≤ dist x c → b₁ x = 1) (hb₂c : ∀ x, r₁ ≤ dist x c → b₂ x = 1)
    -- the connecting set
    {W : Set R3} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWshell : ball c r₂ \ closedBall c r₁ ⊆ W)
    (hWcore : (W ∩ coreRegion D₁ D₂ R₁ p).Nonempty)
    (hWD : ∀ᵐ x ∂volume, x ∈ W → x ∉ coreRegion D₁ D₂ R₁ p → x ∈ D₁ ∧ r₁ ≤ dist x c)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    D₁ = D₂ ∧ γ₁ =ᵐ[volume] γ₂ := by
  obtain ⟨hD, hβ⟩ := rough_jump_calderon_3D hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hβ₁ hβ₂ hR₁ hRR₁
    hR₁₂ hR₂L hΩ hΩbox hD₁Ω hD₂Ω hBΩ hD₁m hD₂m hreg₁ hreg₂ hsep₁ hsep₂ hconn₁ hconn₂ hpR₁ hpR₂
    hγβ₁ hγβ₂ hjump₁ hjump₂ hcork₁ hcork₂ hVout hdtn
  set Vo := coreRegion D₁ D₂ R₁ p with hVodef
  -- `γ_j = 1` on the outer region
  have hone : ∀ {γ β : R3 → ℝ} {dβ : R3 → R3} {c' C' : ℝ} {D : Set R3},
      HabConductivityW13 β dβ c' C' R → (∀ x, x ∉ D → γ x = β x) →
      ∀ x, x ∉ closure D → R₁ < ‖x‖ → γ x = 1 := by
    intro γ β dβ c' C' D hβ hγβ x hx hn
    rw [hγβ x (fun hD' => hx (subset_closure hD'))]; exact hβ.out x (by linarith)
  have hVo1 : ∀ x ∈ Vo, γ₁ x = 1 ∧ γ₂ x = 1 := fun x hx => by
    have h' := coreRegion_subset D₁ D₂ R₁ p hx
    simp only [mem_compl_iff, mem_union, not_or, mem_closedBall_zero_iff, not_le] at h'
    exact ⟨hone hβ₁ hγβ₁ x h'.1.1 h'.2, hone hβ₂ hγβ₂ x h'.1.2 h'.2⟩
  -- the excluded region of the Runge step
  obtain ⟨q, hqW, hqo⟩ := hWcore
  have hVc : IsPreconnected (W ∪ Vo) :=
    IsPreconnected.union q hqW hqo hWc isPreconnected_connectedComponentIn
  have hk₁ : ∀ᵐ x ∂volume, x ∈ W ∪ Vo → x ∉ Vo → γ₁ x = k := by
    filter_upwards [hWD] with x hx hxV hxo
    have hxW : x ∈ W := hxV.resolve_right hxo
    obtain ⟨hxD, hxc⟩ := hx hxW hxo
    rw [hin₁ x hxD, hb₁c x hxc, mul_one]
  have hk₂ : ∀ᵐ x ∂volume, x ∈ W ∪ Vo → x ∉ Vo → γ₂ x = k := by
    filter_upwards [hWD] with x hx hxV hxo
    have hxW : x ∈ W := hxV.resolve_right hxo
    obtain ⟨hxD, hxc⟩ := hx hxW hxo
    rw [hin₂ x (hD ▸ hxD), hb₂c x hxc, mul_one]
  have hZ : HabermanBoxAlessandriniZero L hL b₁ b₂ :=
    interiorTransfer3D hr₁ hr₁₂ hL hc_min hE₁ hE₂ hm₁ hm₂ hb₁ hb₂ hk hcL
      (fun x hx => hin₁ x (hcD (mem_ball.mpr hx)))
      (fun x hx => hin₂ x (hD ▸ hcD (mem_ball.mpr hx)))
      (fun x hx => by rw [hb₁c x hx, hb₂c x hx])
      (hW.union (isOpen_coreRegion D₁ D₂ R₁ p)) hVc (isOpen_coreRegion D₁ D₂ R₁ p)
      isPreconnected_connectedComponentIn subset_union_right hVout
      (fun x hx => (hVo1 x hx).1) (fun x hx => (hVo1 x hx).2) hk₁ hk₂
      (hWshell.trans subset_union_left) hdtn
  have hbb := RoughJumpInclusionCalderon3D.haberman_w13_calderon_3D_of_boxZero hL hR'L hb₁W hb₂W
    hZ
  refine ⟨hD, ?_⟩
  filter_upwards [hβ, hbb] with x hx hx'
  by_cases hxD : x ∈ D₁
  · rw [hin₁ x hxD, hin₂ x (hD ▸ hxD), hx']
  · rw [hγβ₁ x hxD, hγβ₂ x (hD ▸ hxD), hx]

end Fused

end MathlibExt.Analysis.Scattering.RoughJumpInteriorCalderon3D
