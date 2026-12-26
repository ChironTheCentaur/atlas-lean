/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

/-!
# Unbounded magnetic stability, c4 bridge step 2: measurable representatives of the class

Haberman's class (`HabMagClass`) gives `A`, `g₀`, `gⱼ` only up to a.e. equality: `MemLp`, a.e.
vanishing off a ball. A1's rate corollary needs MEASURABLE coefficients vanishing POINTWISE off the
ball. `repPot P` replaces each coefficient by a measurable version cut to the ball (`A` to
`closedBall 0 (1/2)`, `g₀, gⱼ` to `closedBall 0 (3/4)`), and everything Theorem A sees is
invariant under a.e. equality of the coefficients (`AeEqPot`): the form `magForm`, the weak
solutions, the data error `MagDataErrLe`, the class itself, and the Fourier transform of the
difference `hDiff`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The coefficients of `P` and `P'` agree a.e. -/
def AeEqPot (P P' : MagPot) : Prop :=
  (∀ j, P.A j =ᵐ[volume] P'.A j) ∧ P.g0 =ᵐ[volume] P'.g0 ∧ ∀ j, P.g j =ᵐ[volume] P'.g j

theorem AeEqPot.symm {P P' : MagPot} (h : AeEqPot P P') : AeEqPot P' P :=
  ⟨fun j => (h.1 j).symm, h.2.1.symm, fun j => (h.2.2 j).symm⟩

theorem AeEqPot.all {P P' : MagPot} (h : AeEqPot P P') :
    ∀ᵐ x ∂volume, (∀ j, P.A j x = P'.A j x) ∧ P.g0 x = P'.g0 x ∧ ∀ j, P.g j x = P'.g j x := by
  have hA : ∀ᵐ x ∂volume, ∀ j, P.A j x = P'.A j x := ae_all_iff.2 h.1
  have hg : ∀ᵐ x ∂volume, ∀ j, P.g j x = P'.g j x := ae_all_iff.2 h.2.2
  filter_upwards [hA, h.2.1, hg] with x a b c using ⟨a, b, c⟩

theorem magForm_congr {P P' : MagPot} (h : AeEqPot P P') (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ)
    (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) : magForm P u G w Gw = magForm P' u G w Gw := by
  unfold magForm
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.all] with x ⟨hA, h0, hg⟩
  simp only [magIntegrand, hA, h0, hg]

theorem isMagSolB_iff {P P' : MagPot} (h : AeEqPot P P') (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) :
    IsMagSolB P u G ↔ IsMagSolB P' u G := by
  unfold IsMagSolB
  simp only [magForm_congr h]

theorem magDataErrLe_congr {P₁ P₁' P₂ P₂' : MagPot} (h₁ : AeEqPot P₁ P₁') (h₂ : AeEqPot P₂ P₂')
    {δ : ℝ} (hd : MagDataErrLe P₁ P₂ δ) : MagDataErrLe P₁' P₂' δ := by
  intro u₁ G₁ hu
  obtain ⟨v₂, G₂, hv, hst, hb⟩ := hd u₁ G₁ ((isMagSolB_iff h₁ u₁ G₁).2 hu)
  refine ⟨v₂, G₂, (isMagSolB_iff h₂ v₂ G₂).1 hv, hst, fun w Gw hw => ?_⟩
  rw [← magForm_congr h₁, ← magForm_congr h₂]
  exact hb w Gw hw

theorem ofReal_ae {f g : R3 → ℝ} (h : f =ᵐ[volume] g) :
    (fun x => (f x : ℂ)) =ᵐ[volume] fun x => (g x : ℂ) :=
  h.mono fun x hx => by simp only [hx]

theorem qDist_congr {P P' : MagPot} (h : AeEqPot P P') (φ : R3 → ℂ) :
    qDist P φ = qDist P' φ := by
  unfold qDist
  congr 1
  · exact integral_congr_ae (h.2.1.mono fun x hx => by simp only [hx])
  · exact Finset.sum_congr rfl fun j _ =>
      integral_congr_ae ((h.2.2 j).mono fun x hx => by simp only [hx])

/-- **The class is a.e.-invariant.** -/
theorem habMagClass_congr {ε₀ s t M : ℝ} {P P' : MagPot} (h : AeEqPot P P')
    (hP : HabMagClass ε₀ s t M P) : HabMagClass ε₀ s t M P' := by
  obtain ⟨hA3, hAv, hAs, hg03, hg3, hg0v, hgv, hgs, hq, hu⟩ := hP
  refine ⟨fun j => (hA3 j).ae_eq (h.1 j), fun j => ?_, ?_, (hg03.ae_eq h.2.1),
    fun j => (hg3 j).ae_eq (h.2.2 j), ?_, fun j => ?_, ?_, fun φ hφ hd => ?_, fun u Gu hu1 hu2 => ?_⟩
  · filter_upwards [hAv j, h.1 j] with x hx he hm using he ▸ hx hm
  · simpa only [slobNorm_congr_ae (ofReal_ae (h.1 _))] using hAs
  · filter_upwards [hg0v, h.2.1] with x hx he hm using he ▸ hx hm
  · filter_upwards [hgv j, h.2.2 j] with x hx he hm using he ▸ hx hm
  · simpa only [slobNorm_congr_ae h.2.1, slobNorm_congr_ae (h.2.2 _)] using hgs
  · rw [← qDist_congr h]; exact hq φ hφ hd
  · exact hu u Gu hu1 ((isMagSolB_iff h u Gu).2 hu2)

theorem fourier_hDiff_congr {P₁ P₁' P₂ P₂' : MagPot} (h₁ : AeEqPot P₁ P₁') (h₂ : AeEqPot P₂ P₂')
    (j : Fin 3) :
    𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) = 𝓕 (fun x => (hDiff P₁' P₂' j x : ℂ)) := by
  refine fourier_congr_ae ?_
  filter_upwards [h₁.1 j, h₂.1 j] with x a b
  simp only [hDiff, a, b]

/-! ### The representative -/

open Classical in
/-- A measurable version of `f`, cut to `closedBall 0 R`. -/
def repC (f : R3 → ℂ) (R : ℝ) : R3 → ℂ :=
  (closedBall (0 : R3) R).indicator
    (if h : AEStronglyMeasurable f volume then AEStronglyMeasurable.mk f h else 0)

open Classical in
/-- The real version. -/
def repR (f : R3 → ℝ) (R : ℝ) : R3 → ℝ :=
  (closedBall (0 : R3) R).indicator
    (if h : AEStronglyMeasurable f volume then AEStronglyMeasurable.mk f h else 0)

theorem measurable_repC (f : R3 → ℂ) (R : ℝ) : Measurable (repC f R) := by
  unfold repC
  split_ifs with h
  · exact h.stronglyMeasurable_mk.measurable.indicator isClosed_closedBall.measurableSet
  · exact measurable_const.indicator isClosed_closedBall.measurableSet

theorem measurable_repR (f : R3 → ℝ) (R : ℝ) : Measurable (repR f R) := by
  unfold repR
  split_ifs with h
  · exact h.stronglyMeasurable_mk.measurable.indicator isClosed_closedBall.measurableSet
  · exact measurable_const.indicator isClosed_closedBall.measurableSet

theorem repC_eq_zero (f : R3 → ℂ) {R : ℝ} {x : R3} (hx : R < ‖x‖) : repC f R x = 0 :=
  indicator_of_notMem (by simpa [mem_closedBall, dist_zero_right] using hx) _

theorem repR_eq_zero (f : R3 → ℝ) {R : ℝ} {x : R3} (hx : R < ‖x‖) : repR f R x = 0 :=
  indicator_of_notMem (by simpa [mem_closedBall, dist_zero_right] using hx) _

theorem repC_ae {f : R3 → ℂ} {R : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) : f =ᵐ[volume] repC f R := by
  unfold repC
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  filter_upwards [h, hf.ae_eq_mk] with x hx hm
  by_cases hb : x ∈ closedBall (0 : R3) R
  · rw [indicator_of_mem hb, hm]
  · rw [indicator_of_notMem hb, hx hb]

theorem repR_ae {f : R3 → ℝ} {R : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) : f =ᵐ[volume] repR f R := by
  unfold repR
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  filter_upwards [h, hf.ae_eq_mk] with x hx hm
  by_cases hb : x ∈ closedBall (0 : R3) R
  · rw [indicator_of_mem hb, hm]
  · rw [indicator_of_notMem hb, hx hb]

/-- **The representative of a potential**: `A` cut to `closedBall 0 (1/2)`, `g₀, gⱼ` to
`closedBall 0 (3/4)`, every coefficient measurable. -/
def repPot (P : MagPot) : MagPot :=
  ⟨fun j => repR (P.A j) (1 / 2), repC P.g0 (3 / 4), fun j => repC (P.g j) (3 / 4)⟩

theorem aeEqPot_repPot {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    AeEqPot P (repPot P) :=
  ⟨fun j => repR_ae (hP.1 j).aestronglyMeasurable (hP.2.1 j),
    repC_ae hP.2.2.2.1.aestronglyMeasurable hP.2.2.2.2.2.1,
    fun j => repC_ae (hP.2.2.2.2.1 j).aestronglyMeasurable (hP.2.2.2.2.2.2.1 j)⟩

theorem repPot_A_measurable (P : MagPot) (j : Fin 3) : Measurable ((repPot P).A j) :=
  measurable_repR (P.A j) _

theorem repPot_g0_measurable (P : MagPot) : Measurable (repPot P).g0 :=
  measurable_repC P.g0 _

theorem repPot_g_measurable (P : MagPot) (j : Fin 3) : Measurable ((repPot P).g j) :=
  measurable_repC (P.g j) _

theorem repPot_A_zero (P : MagPot) (j : Fin 3) {x : R3} (hx : 1 / 2 < ‖x‖) :
    (repPot P).A j x = 0 := repR_eq_zero (P.A j) hx

theorem repPot_g0_zero (P : MagPot) {x : R3} (hx : 3 / 4 < ‖x‖) : (repPot P).g0 x = 0 :=
  repC_eq_zero P.g0 hx

theorem repPot_g_zero (P : MagPot) (j : Fin 3) {x : R3} (hx : 3 / 4 < ‖x‖) :
    (repPot P).g j x = 0 := repC_eq_zero (P.g j) hx

theorem habMagClass_repPot {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    HabMagClass ε₀ s t M (repPot P) :=
  habMagClass_congr (aeEqPot_repPot hP) hP

end MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
