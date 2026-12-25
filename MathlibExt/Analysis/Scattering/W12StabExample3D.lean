/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabFinal3D
public import MathlibExt.Analysis.Scattering.RoughJumpWitness3D

/-!
# The final stability theorem on two explicit, different conductivities (SB6c rung 7)

`stability_w12` (`W12StabFinal3D`) instantiated on `γ₁ = 1` and the rough background
`γ₂ = β = 1 + ψ ‖x‖^{1/2}/4` of the AH97b witness (`RoughJumpWitness3D`): `∇β ~ ‖x‖^{-1/2}` at
the origin, so `β ∈ W^{1,2}` (`memLp_dphiW_two`) but `β` is not Lipschitz
(`not_lipschitz_betaW`), and `γ₁ ≠ γ₂` on a set of positive measure (`not_ae_eq_one_betaW`).

* `one_habConductivityW12`, `betaW_habConductivityW12`: both are Haberman `W^{1,2}` conductivities
  (`c = 1`, `C = 5/4`, `R = 1`).
* `lintegral_translate_sub_le`: every `a ∈ L²` has the (non-decaying) modulus `ω ≡ 2 ‖a‖₂`.
* `stability_w12_example`: every hypothesis of `stability_w12` except the data-error input
  `FrameDataBound … D` is discharged for this pair; `FrameDataBound` stays the one named input.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabExample3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabFrameErr3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12StabFinal3D
open MathlibExt.Analysis.Scattering.W12StabRate3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The two conductivities -/

theorem one_habConductivityW12 :
    HabConductivityW12 (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) 1 1 1 where
  meas := measurable_const
  meas_grad := measurable_const
  pos := one_pos
  lower := fun _ => le_rfl
  upper := fun _ => le_rfl
  out := fun _ _ => rfl
  out_grad := fun _ _ => rfl
  grad2 := MemLp.zero'
  weak := fun g hg hgc v => by
    simp [integral_fderiv_apply_eq_zero hg hgc v]

/-- `∇β ∈ L²`: `‖∇β‖ ≤ C ‖x‖^{-1/2}` on `B_1`, and `‖x‖^{-1}` is integrable near `0` in `ℝ³`. -/
theorem memLp_dphiW_two : MemLp dphiW 2 volume := by
  obtain ⟨G, hG⟩ := exists_bound_gradient_psiW
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set C := (1 / 4) * (G + 1 / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable dphiW volume := measurable_dphiW.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (by norm_num) (by simp)]
  have hball : IntegrableOn (fun x => ‖dphiW x‖ ^ ((2 : ENNReal).toReal)) (ball (0 : R3) 1)
      volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C ^ 2) (α := 1) (by simp)
      (by simp) (Eventually.of_forall fun x => ?_)
      ((measurable_dphiW.norm.pow_const _).aestronglyMeasurable)
    have h2 : ((2 : ENNReal).toReal) = (2 : ℕ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h2, Real.rpow_natCast]
    have hx := norm_dphiW_le hG x
    calc ‖dphiW x‖ ^ 2 ≤ (C * ‖x‖ ^ (-1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C ^ 2 * ‖x‖ ^ (-(1 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-1 / 2 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  refine hball.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [mem_ball_zero_iff, not_lt] at hx
  rw [dphiW_eq_zero hx, norm_zero, Real.zero_rpow (by simp)]

/-- **The rough background is a Haberman `W^{1,2}` conductivity.** -/
theorem betaW_habConductivityW12 : HabConductivityW12 betaW dphiW 1 (5 / 4) 1 where
  meas := betaW_habConductivityW13.meas
  meas_grad := betaW_habConductivityW13.meas_grad
  pos := betaW_habConductivityW13.pos
  lower := betaW_habConductivityW13.lower
  upper := betaW_habConductivityW13.upper
  out := betaW_habConductivityW13.out
  out_grad := betaW_habConductivityW13.out_grad
  grad2 := memLp_dphiW_two
  weak := betaW_habConductivityW13.weak

theorem one_lt_betaW {x : R3} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 2) : 1 < betaW x := by
  unfold betaW phiW
  rw [psiW_eq_one hx, one_mul]
  have : 0 < ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _
  linarith

/-- **The two conductivities differ** on a set of positive measure. -/
theorem not_ae_eq_one_betaW : ¬ (fun _ : R3 => (1 : ℝ)) =ᵐ[volume] betaW := by
  intro h
  have hnull : volume {x : R3 | ¬ ((1 : ℝ) = betaW x)} = 0 := ae_iff.1 h
  have hsub : closedBall (0 : R3) (1 / 2) \ {0} ⊆ {x : R3 | ¬ ((1 : ℝ) = betaW x)} := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hxb : ‖x‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hx.1
    exact (one_lt_betaW hx0 hxb).ne
  have h0 : volume (closedBall (0 : R3) (1 / 2) \ {0}) = 0 := measure_mono_null hsub hnull
  rw [measure_sdiff_null (measure_singleton 0)] at h0
  exact (measure_closedBall_pos volume (0 : R3) (by norm_num : (0 : ℝ) < 1 / 2)).ne' h0

/-! ## A modulus for every `L²` field -/

/-- `∫ ‖a(x − z) − a(x)‖² ≤ (2 ‖a‖₂)²`: the constant modulus `ω ≡ 2 ‖a‖₂` (valid, not decaying). -/
theorem lintegral_translate_sub_le {a : R3 → R3} (ham : Measurable a) (ha : MemLp a 2 volume)
    (z : R3) :
    ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal ((2 * √(∫ y, ‖a y‖ ^ 2)) ^ 2) := by
  have hA : 0 ≤ ∫ y, ‖a y‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hm₀ : Measurable fun x => ENNReal.ofReal (‖a x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (ham.norm.pow_const 2)
  have hm₁ : Measurable fun x => ENNReal.ofReal (‖a (x - z)‖ ^ 2) :=
    hm₀.comp (measurable_id.sub_const z)
  have hI : ∫⁻ x, ENNReal.ofReal (‖a x‖ ^ 2) = ENNReal.ofReal (∫ y, ‖a y‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (ha.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun x => by positivity)).symm
  calc ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2)
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (‖a (x - z)‖ ^ 2) + 2 * ENNReal.ofReal (‖a x‖ ^ 2)) := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.ofReal_le_ofReal (sq_norm_sub_le _ _)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ = 2 * (∫⁻ x, ENNReal.ofReal (‖a (x - z)‖ ^ 2)) + 2 * ∫⁻ x, ENNReal.ofReal (‖a x‖ ^ 2) := by
        rw [lintegral_add_left (hm₁.const_mul 2), lintegral_const_mul 2 hm₁,
          lintegral_const_mul 2 hm₀]
    _ = ENNReal.ofReal ((2 * √(∫ y, ‖a y‖ ^ 2)) ^ 2) := by
        rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (‖a x‖ ^ 2)) z, hI, mul_pow,
          Real.sq_sqrt hA, ← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-! ## The instance -/

/-- **`stability_w12` on `γ₁ = 1`, `γ₂ = β`** (two different conductivities, the second rough):
every hypothesis but the data-error input `FrameDataBound … (Dd τ U).toReal` is discharged. -/
theorem stability_w12_example {T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁ : ℝ} (hT : 1 ≤ T) (hT₀ : 1 ≤ T₀)
    (hT' : 1 ≤ T') (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hlamA : 0 < lamA) (hρ : 0 < ρ)
    (hρT : 2 * Real.pi * ρ ≤ T) (hlam : 0 < lam)
    (Dd : ℝ → Rot → ℝ≥0∞) (hDm : Measurable (Function.uncurry Dd))
    (hD : ∀ (τ : ℝ) (hτ : τ ∈ Icc T (2 * T)) (U : Rot)
      (P : PieceData τ (stdFrame3.map (rotU U).symm)), P.η = (fun x => cutBump 1 x) →
        HabRealise6 τ (stdFrame3.map (rotU U).symm) P.Φ P.DΦ → Dd τ U ≠ ⊤ →
        FrameDataBound (one_habConductivityW12.memLp_habF 2)
          (abs_habF_le_left one_habConductivityW12 1 (5 / 4))
          (betaW_habConductivityW12.memLp_habF 2) (abs_habF_le_right betaW_habConductivityW12 1 1)
          hT hτ P (norm_rot_e3 norm_single_two U) (Dd τ U).toReal) :
    ENNReal.ofReal (Real.exp (-energyK 1 1 1 (5 / 4)) *
        ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2) ≤
      finalBound 1 1 1 (5 / 4) 1 (∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2)
        (∫ y, ‖habA betaW dphiW y‖ ^ 2)
        (fun _ => 2 * √(∫ y, ‖habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) y‖ ^ 2))
        (fun _ => 2 * √(∫ y, ‖habA betaW dphiW y‖ ^ 2)) T T₀ T' ρ₁ ρ₂ lamA ρ lam T₁
        (avgT T (fun τ => ∫⁻ U, Dd τ U ∂rotRho)) :=
  stability_w12 one_habConductivityW12 betaW_habConductivityW12 monotone_const
    (fun _ => by positivity)
    (lintegral_translate_sub_le one_habConductivityW12.measurable_habA
      one_habConductivityW12.memLp_habA_two)
    monotone_const (fun _ => by positivity)
    (lintegral_translate_sub_le betaW_habConductivityW12.measurable_habA
      betaW_habConductivityW12.memLp_habA_two)
    hT hT₀ hT' hρ₁ hρ₂ hlamA hρ hρT hlam Dd hDm hD

end MathlibExt.Analysis.Scattering.W12StabExample3D
