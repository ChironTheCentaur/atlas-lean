/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D

/-!
# The second CGO amplitude as the first one at `−U` (rung A2-4c, part 2)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

`HabA2Frame` asks for a second amplitude on the frame `(rotHabFrame U).neg` with potential
`P₂.negA`. With `negRot = −1 ∈ O(3)`, `rotHabFrame (negRot * U) = (rotHabFrame U).neg`, so
`a₂ = habAmp χ ψ N (negRot * U) P₂.negA 0` is an amplitude of the same kind as `a₁` and every
per-frame bound for `a₁` applies to it at `negRot * U`. Here:

* `rotHabFrame_negRot_mul`, `rotFrameZ_negRot_mul`, `cauchyPhase_neg_frame`, `gsOne_negRot_negA`,
  `habPhase_negRot_negA`: the frame and phase identities;
* `habAmp_prod_eq`: `a₁ a₂ = e^{-iΦ(gs₁ − gs₂)} jKer r U` where `χ = 1` (the product field of
  `HabA2Frame`);
* `measurePreserving_negRot_mul`: `U ↦ negRot * U` preserves `rotRho`, so bad sets move with it.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `−1 ∈ O(3)`. -/
noncomputable def negRot : Rot := Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.neg ℝ)

theorem rotU_negRot_mul (U : Rot) (x : E3) : rotU (negRot * U) x = -rotU U x := by
  simp only [rotU, map_mul, negRot, MulEquiv.apply_symm_apply]; rfl

theorem rotHabFrame_negRot_mul (U : Rot) : rotHabFrame (negRot * U) = (rotHabFrame U).neg := by
  simp only [rotHabFrame, HabFrame.neg, rotU_negRot_mul, neg_neg]

theorem rotFrameZ_negRot_mul (U : Rot) (j : Fin 3) :
    rotFrameZ (negRot * U) j = -rotFrameZ U j := by
  simp only [rotFrameZ, rotU_negRot_mul, PiLp.neg_apply, Complex.ofReal_neg]; ring

theorem jKer_zero (U : Rot) (x : E3) : jKer 0 U x = 1 := by simp [jKer]

/-- `Φ_{−ζ₀}(g) = −Φ_{ζ₀}(g)`. -/
theorem cauchyPhase_neg_frame (ζ0 : Fin 3 → ℂ) (g : E3 → ℂ) (x : E3) :
    cauchyPhase (fun j => -ζ0 j) g x = -cauchyPhase ζ0 g x := by
  have hp : ∀ w, planeMap (fun j => -ζ0 j) w = planeMap ζ0 (-w) := fun w => by
    simp only [planeMap_apply, reVec, imVec, Complex.neg_re, Complex.neg_im, neg_smul]
    ext j; simp
  simp only [cauchyPhase, hp]
  have h := integral_neg_eq_self (fun w : ℂ => g (x - planeMap ζ0 (-w)) / (-w)) volume
  simp only [neg_neg] at h
  rw [h]
  simp only [div_neg, integral_neg, mul_neg, neg_neg]

theorem lpLow_neg {N : ℝ} (hN : 0 < N) {A : E3 → ℂ} (hA : Integrable A) (x : E3) :
    lpLow N (fun y => -A y) x = -lpLow N A x := by
  have h := HabermanDyadicSlob3D.lpLow_eq_conv hN hA.neg x
  simp only [Pi.neg_apply] at h
  rw [show (fun y => -A y) = -A from rfl, h, HabermanDyadicSlob3D.lpLow_eq_conv hN hA,
    ← integral_neg]
  simp only [mul_neg]

/-- `gs(−U, −A) = gs(U, A)`. -/
theorem gsOne_negRot_negA {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    gsOne ψ N (negRot * U) P.negA x = gsOne ψ N U P x := by
  rw [gsOne_apply, gsOne_apply]
  refine congrArg (fun z => ψ x * z) (Finset.sum_congr rfl fun j _ => ?_)
  have e : (fun y => ((P.negA.A j y : ℝ) : ℂ)) = fun y => -((P.A j y : ℝ) : ℂ) := by
    funext y; simp [MagPot.negA]
  rw [e, lpLow_neg hN (hA j), rotFrameZ_negRot_mul, Complex.neg_re, Complex.ofReal_neg, neg_mul_neg]

/-- `Φ(−U, −A) = Φ_U(−gs(U, A))`. -/
theorem habPhase_negRot_negA {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    UnboundedMagneticA2AmpNorms3D.habPhase ψ N (negRot * U) P.negA x =
      cauchyPhase (rotFrameZ U) (fun y => -gsOne ψ N U P y) x := by
  have hg : gsOne ψ N (negRot * U) P.negA = gsOne ψ N U P := funext (gsOne_negRot_negA hN ψ U hA)
  have hz : rotFrameZ (negRot * U) = fun j => -rotFrameZ U j := funext (rotFrameZ_negRot_mul U)
  rw [UnboundedMagneticA2AmpNorms3D.habPhase, hg, hz, cauchyPhase_neg_frame,
    UnboundedMagneticAmpProd3D.cauchyPhase_neg]

theorem habAmp_negRot_negA_apply {χ ψ : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (x : E3) :
    habAmp χ ψ N (negRot * U) P.negA 0 x =
      χ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
        (fun y => -gsOne ψ N U P y) x) := by
  have hA' : ∀ j, Integrable (fun y => (P.negA.A j y : ℂ)) := fun j => by
    simpa [MagPot.negA] using (hA j).neg
  rw [habAmp_apply hχc hψc hN _ hA' 0 x, jKer_zero, one_mul]
  have := habPhase_negRot_negA hN (⇑ψ) U hA x
  rw [UnboundedMagneticA2AmpNorms3D.habPhase] at this
  rw [this]

/-- **The amplitude product** for `a₁ = habAmp χ ψ N U P₁ r` and
`a₂ = habAmp χ ψ N (−U) (P₂.negA) 0`: where `χ = 1`, `a₁ a₂ = e^{-iΦ(gs₁ − gs₂)} jKer r U`. -/
theorem habAmp_prod_eq {χ ψ : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψ0 : ∀ x : E3, 1 < ‖x‖ → ψ x = 0) {N : ℝ}
    (hN : 0 < N) (U : Rot) {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) (r : ℝ) {x : E3} (hχ : χ x = 1) :
    habAmp χ ψ N U P₁ r x * habAmp χ ψ N (negRot * U) P₂.negA 0 x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun x => ψ x * ∑ j, rotFrameZ U j *
          ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
        ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x) *
        jKer r U x := by
  rw [habAmp_apply hχc hψc hN U hA₁ r x, habAmp_negRot_negA_apply hχc hψc hN U hA₂ x]
  have h0 : ∀ (P : MagPot), ∀ z : E3, 1 < ‖z‖ → gsOne ψ N U P z = 0 := fun P z hz => by
    rw [gsOne_apply, hψ0 z hz, zero_mul]
  have hc : ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      Continuous (gsOne ψ N U P) := fun P hA =>
    (contDiff_gsOne (ψ.smooth ⊤) hN U hA).continuous
  exact UnboundedMagneticAmpProd3D.amp_prod_eq r U (hc P₁ hA₁) (hc P₂ hA₂) (h0 P₁) (h0 P₂) hχ hχ

/-- Left multiplication by `−1` preserves the Haar measure of `O(3)`. -/
theorem measurePreserving_negRot_mul :
    MeasurePreserving (fun U : Rot => negRot * U) rotRho rotRho :=
  measurePreserving_mul_left rotRho negRot

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D
