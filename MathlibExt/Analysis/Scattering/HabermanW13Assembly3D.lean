/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13Final3D
public import MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
public import MathlibExt.Analysis.Scattering.BoxC2Dense3D
public import MathlibExt.Analysis.Scattering.HabermanCGOGap3D

/-!
# AH93: Haberman's `W^{1,3}` Calderón theorem in 3D, final assembly

Joins the γ-only wiring (`HabermanW13Final3D`, log-ratio test from `HabermanLogRatioTest3D`), the
data link (`HabermanBrownDataLink3D`: equal DtN data ⇒ the collar Wronskian vanishes ⇒ Brown's
identity) and `boxC2Dense` (`BoxC2Dense3D`).

## Main result

`haberman_w13_calderon_3D_of_cgo`: for conductivities `γ₁, γ₂` with `HabConductivityW13`
(measurable, `c_i ≤ γ_i ≤ C_i`, `γ_i = 1` off the ball of radius `R`, `∇γ_i ∈ L³`), a box
`Q_L` with `R < L / 2`, and equal weak `H¹` Dirichlet-to-Neumann data on `Q_L`
(`HabEqualDtN`), `γ₁ = γ₂` a.e. The ONLY named hypothesis left is
`HabermanBrownWronskian3D.HabermanCGOSolutionsX` (the CGO solutions, Haberman §4–6).

**`haberman_w13_calderon_3D`** discharges it with the CGO solutions of
`HabermanCGOGap3D.habermanCGOSolutionsX_of_compact` (#1128 on #1131): no named hypotheses left.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanW13Assembly3D

open MeasureTheory Filter Topology Metric Set
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxC2Dense3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- The common bound `K` for `|½ log γ_i|`. -/
def habKK (c₁ C₁ c₂ C₂ : ℝ) : ℝ := habK c₁ C₁ + habK c₂ C₂

/-- `HabCond` for `g = √γ` with the common constants `e^{∓K}`. -/
theorem habCondK (hγ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) {K : ℝ} (hK : habK c₁ C₁ ≤ K) :
    HabCond 1 (Real.exp (-K)) (Real.exp K) (fun x => Real.exp (habF γ₁ x) - 1)
      (fun x => Real.exp (habF γ₁ x) • habA γ₁ dγ₁ x) (habA γ₁ dγ₁) :=
  habCond_of_exp (fun x => (hγ.abs_habF_le x).trans hK) (hγ.memLp_habF 2)
    (hγ.memLp_habA (by norm_num)) hγ.hasWeakGrad_habF

theorem sq_one_add_exp_habF (hγ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) :
    (fun x => (1 + (Real.exp (habF γ₁ x) - 1)) ^ 2) = γ₁ := by
  funext x
  rw [add_sub_cancel, ← Real.exp_nat_mul, hγ.exp_two_habF x]
  push_cast; ring_nf

/-- `isoMat3 γ` is bounded measurable elliptic on every box, with constants `e^{∓2K}`. -/
theorem ellipticK (hγ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) {K : ℝ} (hK : habK c₁ C₁ ≤ K)
    (L : ℝ) :
    IsMeasurableAnisoElliptic L (Real.exp (-K) ^ 2) (Real.exp K ^ 2) (isoMat3 γ₁) := by
  have h := (habCondK hγ hK).elliptic L
  rwa [sq_one_add_exp_habF hγ] at h

/-- **Equal weak `H¹` DtN data** for `isoMat3 γ₁`, `isoMat3 γ₂` on `Q_L`. -/
def HabEqualDtN {L : ℝ} (hL : 0 < L) (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R) : Prop :=
  HasEqualWeakH1MeasurableAnisoDtN hL (pow_pos (Real.exp_pos (-habKK c₁ C₁ c₂ C₂)) 2)
    (ellipticK hγ₁ (le_add_of_nonneg_right (habK_nonneg c₂ C₂)) L)
    (ellipticK hγ₂ (le_add_of_nonneg_left (habK_nonneg c₁ C₁)) L)

/-- The DtN predicate depends on the matrix fields, not on the elliptic proofs. -/
theorem hasEqualDtN_congr {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₁ A₁' A₂ A₂' : AnisoMatR 3} (h₁ : A₁ = A₁') (h₂ : A₂ = A₂')
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hE₁' : IsMeasurableAnisoElliptic L c_min C_max A₁')
    (hE₂' : IsMeasurableAnisoElliptic L c_min C_max A₂')
    (h : HasEqualWeakH1MeasurableAnisoDtN hL hc hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc hE₁' hE₂' := by
  subst h₁; subst h₂; exact h

theorem closedBall_subset_box {L : ℝ} (hRL : R < L / 2) :
    closedBall (0 : R3) R ⊆ boxSetND b3 L := by
  intro x hx
  have hx' : ‖x‖ ≤ R := by simpa using hx
  intro j
  have h := abs_real_inner_le_norm (b3 j) x
  rw [OrthonormalBasis.norm_eq_one, one_mul] at h
  constructor <;> linarith [abs_le.1 (h.trans hx')]

theorem tsupport_habA_subset (hγ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) :
    tsupport (habA γ₁ dγ₁) ⊆ closedBall (0 : R3) R :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (hγ.habA_out x (by simpa using h))) isClosed_closedBall

/-- **Equal DtN data ⇒ Haberman's CGO model** (via the data link and `boxC2Dense`). -/
theorem habermanCGOModel_of_W13 {L : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R)
    (hdtn : HabEqualDtN hL hγ₁ hγ₂)
    (hS : HabermanBrownWronskian3D.HabermanCGOSolutionsX (habA γ₁ dγ₁) (habA γ₂ dγ₂)) :
    HabermanCGOModel (habA γ₁ dγ₁) (habA γ₂ dγ₂) := by
  have hK₁ : habK c₁ C₁ ≤ habKK c₁ C₁ c₂ C₂ := le_add_of_nonneg_right (habK_nonneg c₂ C₂)
  have hK₂ : habK c₂ C₂ ≤ habKK c₁ C₁ c₂ C₂ := le_add_of_nonneg_left (habK_nonneg c₁ C₁)
  have hG₁ := habCondK hγ₁ hK₁
  have hG₂ := habCondK hγ₂ hK₂
  refine habermanCGOModel_of_equalDtN hL hG₁ hG₂ (isCompact_closedBall (0 : R3) R)
    (closedBall_subset_box hRL) (tsupport_habA_subset hγ₁) (tsupport_habA_subset hγ₂)
    (fun x hx => ?_) ?_ (boxC2Dense L hL) hS
  · have hx' : R < ‖x‖ := by simpa using hx
    simp [hγ₁.habF_out x hx', hγ₂.habF_out x hx']
  · exact hasEqualDtN_congr hL _ (by rw [sq_one_add_exp_habF hγ₁])
      (by rw [sq_one_add_exp_habF hγ₂]) _ _ _ _ hdtn

/-- **AH93: Haberman's `W^{1,3}` Calderón uniqueness in 3D (CONDITIONAL on the CGO solutions
`HabermanCGOSolutionsX` only).** Conductivities `γ₁, γ₂ ∈ W^{1,3}` with `c_i ≤ γ_i ≤ C_i`,
`γ_i = 1` off a ball inside the box `Q_L`, and equal weak `H¹` Dirichlet-to-Neumann data on
`Q_L` agree almost everywhere. -/
theorem haberman_w13_calderon_3D_of_cgo {L : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R)
    (hdtn : HabEqualDtN hL hγ₁ hγ₂)
    (hS : HabermanBrownWronskian3D.HabermanCGOSolutionsX (habA γ₁ dγ₁) (habA γ₂ dγ₂)) :
    γ₁ =ᵐ[volume] γ₂ := by
  have T := habermanLogRatioTest_of_W13 hγ₁ hγ₂
  obtain ⟨M, hM⟩ := T.hM
  exact haberman_w13_calderon_3D_of_memLp_three_conditional hdtn T.hγ₁ T.hγ₂ T.hf₁ T.hf₂
    T.hw₁ T.hw₂ T.ha₁ T.ha₁' T.ha₂ T.ha₂' T.hm₁ T.hm₂ T.ha₁3 T.ha₂3 T.hR₁ T.hR₂ T.hGpos T.hi₁
    T.hi₂ (fun d => habermanCGOModel_of_W13 hL hRL hγ₁ hγ₂ d hS)
    (habermanAlessandriniBridge_of_density T.ha₁ T.ha₁' T.ha₂ T.ha₂'
      (HabermanTestDensity3D.habermanTestDensity_of_weakGrad
        ((memLp_two_iff_integrable_sq_norm T.ha₁.aestronglyMeasurable).2 T.ha₁')
        ((memLp_two_iff_integrable_sq_norm T.ha₂.aestronglyMeasurable).2 T.ha₂') T.hwi hM T.hwc
        T.hdw T.hwg))

theorem hasCompactSupport_habA (hγ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) :
    HasCompactSupport (habA γ₁ dγ₁) :=
  hasCompactSupport_of_out hγ.habA_out

/-- **AH93: Haberman's `W^{1,3}` Calderón uniqueness in 3D (no named hypotheses).**
Conductivities `γ₁, γ₂ ∈ W^{1,3}` with `c_i ≤ γ_i ≤ C_i`, `γ_i = 1` off a ball inside the box
`Q_L`, and equal weak `H¹` Dirichlet-to-Neumann data on `Q_L` agree almost everywhere. The CGO
solutions come from `HabermanCGOGap3D.habermanCGOSolutionsX_of_compact` (#1128, #1131). -/
theorem haberman_w13_calderon_3D {L : ℝ} (hL : 0 < L) (hRL : R < L / 2)
    (hγ₁ : HabConductivityW13 γ₁ dγ₁ c₁ C₁ R) (hγ₂ : HabConductivityW13 γ₂ dγ₂ c₂ C₂ R)
    (hdtn : HabEqualDtN hL hγ₁ hγ₂) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_cgo hL hRL hγ₁ hγ₂ hdtn
    (HabermanCGOGap3D.habermanCGOSolutionsX_of_compact (hasCompactSupport_habA hγ₁)
      (hasCompactSupport_habA hγ₂) hγ₁.integrable_habA hγ₂.integrable_habA
      hγ₁.integrable_norm_habA_sq hγ₂.integrable_norm_habA_sq hγ₁.memLp_habA_three
      hγ₂.memLp_habA_three)

/-- Non-vacuity: the constant conductivity `1` satisfies `HabConductivityW13`. -/
theorem habConductivityW13_one (R : ℝ) :
    HabConductivityW13 (fun _ => 1) (fun _ => 0) 1 1 R where
  meas := measurable_const
  meas_grad := measurable_const
  pos := one_pos
  lower := fun _ => le_rfl
  upper := fun _ => le_rfl
  out := fun _ _ => rfl
  out_grad := fun _ _ => rfl
  grad3 := MemLp.zero
  weak := fun φ hφ hφc e => by
    simp only [one_mul, inner_zero_left, zero_mul, integral_zero, neg_zero]
    exact HabermanBrownProduct3D.integral_fderiv_apply_eq_zero hφ hφc e

end MathlibExt.Analysis.Scattering.HabermanW13Assembly3D
