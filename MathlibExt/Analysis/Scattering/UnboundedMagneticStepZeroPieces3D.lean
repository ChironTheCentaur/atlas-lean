/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/-!
# `HabStepZeroSmall` from the U1 and U2 pieces (Theorem A, MS6c-2a, step 1b)

The Step 0 integrand has no `τ·A` term. It splits into an `A`-part
`∑ⱼ iHⱼ (u ∂ⱼv − v ∂ⱼu)`, `H = A₁ − A₂`, and a `q`-part with datum
`(∑ⱼ (A₁ⱼ² − A₂ⱼ²) + g₀₁ − g₀₂, g₁ − g₂)` (`integral_stepZero_split`). So `HabStepZeroSmall`
follows (`habStepZeroSmall_of_pieces`) from
* the `A·∇` bound in the exact form of Lemma U1(i)'s `habU1_grad_slobNorm` (every frame), and
* a bilinear bound for the `q`-part at the frame `F` (Lemma U2, on the good set).
`X^{1/2}_{−ζ}(v) = X^{1/2}_ζ(conj v)` (`habX_neg_schwartzConj`) moves the conjugations.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D

/-- `X^b_{−ζ}(conj u) = X^b_ζ(u)`. -/
theorem habX_neg_schwartzConj (τ : ℝ) (F : HabFrame) (b : ℝ) (u : 𝓢(R3, ℂ)) :
    habX τ F.neg b (schwartzConj u) = habX τ F b u := by
  simp only [habX, habXHat, fourier_schwartzConj, habSym_neg, RCLike.eNorm_conj]
  have h := (Measure.measurePreserving_neg (volume : Measure R3)).lintegral_comp_emb
    (MeasurableEquiv.neg R3).measurableEmbedding
    (fun ξ => (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * b) *
      ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2)
  simpa [freq, smul_neg] using h

variable {P₁ P₂ : MagPot}

/-- The `q`-datum of the Step 0 form: `d₀ = ∑ⱼ (A₁ⱼ² − A₂ⱼ²) + g₀₁ − g₀₂`. -/
def stepZeroD0 (P₁ P₂ : MagPot) (x : R3) : ℂ :=
  (∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2)) + (P₁.g0 x - P₂.g0 x)

/-- The `q`-part of the Step 0 integrand, `d₀ uv − ∑ⱼ dⱼ (∂ⱼu v + u ∂ⱼv)`, `dⱼ = g₁ⱼ − g₂ⱼ`. -/
def stepZeroQIntegrand (P₁ P₂ : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  stepZeroD0 P₁ P₂ x * (u x * v x) -
    ∑ j, (P₁.g j x - P₂.g j x) * ((∂_{unitE j} u) x * v x + u x * (∂_{unitE j} v) x)

theorem stepZeroIntegrand_split (P₁ P₂ : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) :
    stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x =
      Complex.I * (∑ j, ((P₁.A j x : ℂ) - P₂.A j x) * (u x * (∂_{unitE j} v) x)) -
        Complex.I * (∑ j, ((P₁.A j x : ℂ) - P₂.A j x) * ((∂_{unitE j} u) x * v x)) +
        stepZeroQIntegrand P₁ P₂ u v x := by
  simp only [stepZeroIntegrand, stepZeroQIntegrand, stepZeroD0, sGrad, Fin.sum_univ_three]
  ring

theorem integral_stepZero_split (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂)
    (u v : 𝓢(R3, ℂ)) :
    ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x =
      Complex.I * (∑ j, ∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (u x * (∂_{unitE j} v) x)) -
        Complex.I * (∑ j, ∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * ((∂_{unitE j} u) x * v x)) +
        ∫ x, stepZeroQIntegrand P₁ P₂ u v x := by
  have hH : ∀ j, Integrable fun x => (P₁.A j x : ℂ) - P₂.A j x := fun j =>
    (hP₁.A j).sub (hP₂.A j)
  have h1 : ∀ j, Integrable fun x => ((P₁.A j x : ℂ) - P₂.A j x) * (u x * (∂_{unitE j} v) x) :=
    fun j => integrable_coeff_mul₂ (hH j) u _
  have h2 : ∀ j, Integrable fun x => ((P₁.A j x : ℂ) - P₂.A j x) * ((∂_{unitE j} u) x * v x) :=
    fun j => integrable_coeff_mul₂ (hH j) _ v
  have hI1 := (integrable_finsetSum Finset.univ fun j _ => h1 j).const_mul Complex.I
  have hI2 := (integrable_finsetSum Finset.univ fun j _ => h2 j).const_mul Complex.I
  have hQ : Integrable (stepZeroQIntegrand P₁ P₂ u v) := by
    have := ((hI1.sub hI2).neg.add (integrable_stepZeroIntegrand hP₁ hP₂ u v))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, stepZeroIntegrand_split]
    ring
  simp_rw [stepZeroIntegrand_split]
  have e := integral_add (hI1.sub hI2) hQ
  simp only [Pi.sub_apply] at e
  rw [e, integral_sub hI1 hI2, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun j _ => h1 j,
    integral_finsetSum _ fun j _ => h2 j]

/-- **MS6c-2a, step 1b.** If the `A·∇` pieces obey Lemma U1(i)'s bound (as `habU1_grad_slobNorm`
gives it, `habE j = unitE j`, constant `CA j` for `Hⱼ`, at `F` and `F.neg`) and the `q`-part obeys
`|q(u,v)| ≤ CQ X^{1/2}_ζ(u)^{1/2} X^{1/2}_{−ζ}(v)^{1/2}`, then
`HabStepZeroSmall τ F P₁ P₂ ((2 ∑ⱼ CA j + CQ)²)`. -/
theorem habStepZeroSmall_of_pieces (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {τ : ℝ}
    {F : HabFrame} (CA : Fin 3 → ℝ≥0∞) (CQ : ℝ≥0∞)
    (hA : ∀ G ∈ ({F, F.neg} : Set HabFrame), ∀ (j : Fin 3) (u w : 𝓢(R3, ℂ)),
      ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (w x)‖ₑ ≤
        CA j * (habX τ G (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) w ^ (1 / 2 : ℝ)))
    (hQ : ∀ u v : 𝓢(R3, ℂ), ‖∫ x, stepZeroQIntegrand P₁ P₂ u v x‖ₑ ≤
      CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F.neg (1 / 2) v ^ (1 / 2 : ℝ))) :
    HabStepZeroSmall τ F P₁ P₂ ((2 * ∑ j, CA j + CQ) ^ 2) := by
  intro u v
  set Xu := habX τ F (1 / 2) u
  set Xv := habX τ F.neg (1 / 2) v
  set M := Xu ^ (1 / 2 : ℝ) * Xv ^ (1 / 2 : ℝ)
  have hconj : ∀ w : 𝓢(R3, ℂ), ∀ x, conj (schwartzConj w x) = w x := fun w x => by
    rw [schwartzConj_apply, Complex.conj_conj]
  -- `∫ H u ∂v`: U1 at `F.neg`, roles `(v, conj u)`.
  have hT1 : ∀ j, ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (u x * (∂_{unitE j} v) x)‖ₑ ≤ CA j * M := by
    intro j
    have h := hA F.neg (by simp) j v (schwartzConj u)
    rw [habX_neg_schwartzConj] at h
    have e : (∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (u x * (∂_{unitE j} v) x)) =
        ∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} v) x * conj (schwartzConj u x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hconj]; ring
    rw [e]; refine h.trans (le_of_eq ?_); simp only [M, Xu, Xv]; ring
  -- `∫ H ∂u v`: U1 at `F`, roles `(u, conj v)`.
  have hT2 : ∀ j, ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * ((∂_{unitE j} u) x * v x)‖ₑ ≤ CA j * M := by
    intro j
    have h := hA F (by simp) j u (schwartzConj v)
    have hv : habX τ F (1 / 2) (schwartzConj v) = Xv := by
      have := habX_neg_schwartzConj τ F.neg (1 / 2) v
      rwa [habFrame_neg_neg] at this
    rw [hv] at h
    have e : (∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * ((∂_{unitE j} u) x * v x)) =
        ∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (schwartzConj v x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hconj]; ring
    rw [e]; exact h
  have hsum : ‖∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ≤
      (2 * ∑ j, CA j + CQ) * M := by
    rw [integral_stepZero_split hP₁ hP₂]
    refine (eNorm_add_le _ _).trans ?_
    refine (add_le_add_left (eNorm_sub_le (E := ℂ)) _).trans ?_
    have hI : ‖Complex.I‖ₑ = 1 := by simp [← ofReal_norm]
    simp only [eNorm_mul, hI, one_mul]
    refine (add_le_add (add_le_add (eNorm_sum_le _ _) (eNorm_sum_le _ _)) (hQ u v)).trans ?_
    refine (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => hT1 j)
      (Finset.sum_le_sum fun j _ => hT2 j)) le_rfl).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]; ring
  have hM : M ^ 2 = Xu * Xv := by
    simp only [M, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc ‖∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x‖ₑ ^ 2
      ≤ ((2 * ∑ j, CA j + CQ) * M) ^ 2 := by gcongr
    _ = (2 * ∑ j, CA j + CQ) ^ 2 * (Xu * Xv) := by rw [mul_pow, hM]
    _ = (2 * ∑ j, CA j + CQ) ^ 2 * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v := by
      rw [mul_assoc]

/-- The bilinear `q`-pairing of Lemma U2 (`habU2a_avg`, MS4): the body of
`UnboundedMagneticUniformQ3D.qPair` verbatim, `q(u, v) = ∫ g₀ u v̄ − ∑ⱼ ∫ gⱼ ∂ⱼ(u v̄)`. -/
def u2Pair (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (v : 𝓢(R3, ℂ)) : ℂ :=
  (∫ x, g0 x * b x * conj (v x)) - ∑ j, ∫ x, g j x * pd j (fun y => b y * conj (v y)) x

/-- The `q`-part is the U2 pairing of the difference datum against `(u, conj v)`. -/
theorem integral_stepZeroQ_eq_u2Pair (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂)
    (u v : 𝓢(R3, ℂ)) :
    ∫ x, stepZeroQIntegrand P₁ P₂ u v x =
      u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u (schwartzConj v) := by
  have hd0 : Integrable (stepZeroD0 P₁ P₂) :=
    (integrable_finsetSum _ fun j _ => (hP₁.A2 j).sub (hP₂.A2 j)).add (hP₁.g0.sub hP₂.g0)
  have hg : ∀ j, Integrable fun x => P₁.g j x - P₂.g j x := fun j => (hP₁.g j).sub (hP₂.g j)
  have hm : (fun y => u y * v y) = ⇑(schwartzMul u v) := by
    funext y; rw [schwartzMul_apply]
  have hpd : ∀ j x, pd j (fun y => u y * v y) x =
      (∂_{unitE j} u) x * v x + u x * (∂_{unitE j} v) x := fun j x => by
    rw [hm, UnboundedMagneticCGO3D.pd_schwartz,
      UnboundedMagneticCutDPhi3D.lineDeriv_schwartzMul]
  have hj : ∀ j, Integrable fun x => (P₁.g j x - P₂.g j x) *
      ((∂_{unitE j} u) x * v x + u x * (∂_{unitE j} v) x) := fun j =>
    ((integrable_coeff_mul₂ (hg j) (∂_{unitE j} u) v).add
      (integrable_coeff_mul₂ (hg j) u (∂_{unitE j} v))).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have h0 := integrable_coeff_mul₂ hd0 u v
  simp only [u2Pair, schwartzConj_apply, Complex.conj_conj, hpd]
  unfold stepZeroQIntegrand
  rw [integral_sub h0 (integrable_finsetSum _ fun j _ => hj j),
    integral_finsetSum _ fun j _ => hj j]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

/-- **MS6c-2a, step 1b, in the U1/U2 form.** The `A·∇` hypothesis is the conclusion of
`habU1_grad_slobNorm` (MS2) for `Hⱼ`, and the `q` hypothesis is the conclusion of
`habU2a_avg` (MS4) for the difference datum at the one frame `F`, with its frame-dependent
constant collapsed into `CQ`. Then `HabStepZeroSmall τ F P₁ P₂ ((2 ∑ⱼ CA j + CQ)²)`. -/
theorem habStepZeroSmall_of_U1_U2 (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {τ : ℝ}
    {F : HabFrame} (CA : Fin 3 → ℝ≥0∞) (CQ : ℝ≥0∞)
    (hA : ∀ G ∈ ({F, F.neg} : Set HabFrame), ∀ (j : Fin 3) (u w : 𝓢(R3, ℂ)),
      ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (w x)‖ₑ ≤
        CA j * (habX τ G (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) w ^ (1 / 2 : ℝ)))
    (hQ : ∀ u v : 𝓢(R3, ℂ),
      ‖u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u v‖ₑ ≤
        CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) :
    HabStepZeroSmall τ F P₁ P₂ ((2 * ∑ j, CA j + CQ) ^ 2) := by
  refine habStepZeroSmall_of_pieces hP₁ hP₂ CA CQ hA fun u v => ?_
  have hv : habX τ F (1 / 2) (schwartzConj v) = habX τ F.neg (1 / 2) v := by
    have := habX_neg_schwartzConj τ F.neg (1 / 2) v
    rwa [habFrame_neg_neg] at this
  rw [integral_stepZeroQ_eq_u2Pair hP₁ hP₂, ← hv]
  exact hQ u (schwartzConj v)

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
