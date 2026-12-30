/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingOps3D
public import MathlibExt.Analysis.Scattering.W12CompressionAlgebra

/-!
# The exact pairing identity `hpair` (RC1 rung 1c, part 3c-v)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Let `z₁` solve the
medium-1 equation `𝒯₁ z₁ = C₁⁺ g` (frame `F`) and `z₂` the medium-2 adjoint equation
`𝒯₂† z₂ = C₂⁻ k`. With equal DtN data,

`⟪k, (Q₁ - Q₂) g⟫ = ⟪C₁⁻ k, z₁⟫ - ⟪C₂⁻ k, z₁⟫ + ⟪z₂, C₁⁺ g⟫ - ⟪z₂, C₂⁺ g⟫ - ⟪z₂, (𝒯₁ - 𝒯₂) z₁⟫`,

which is the hypothesis `hpair` of `W12CompressionAlgebra.compression_eq`. The proof:

1. the second solution is the frame-`F.neg` fixed point (part 3c-ii, `adjoint_fixed_conj`);
2. both are `IsConjSol` (part 3b), so the exact pairing kills `∫_Q pert(u, u')` (part 3c-iii);
3. the box integral is an `ℝ³` integral (the coefficients agree off the box);
4. `pert(φ_g - a, φ' - c)` splits into four terms, each a pairing (part 3c-iv).

## Status

PARTIAL (RC1 rung 1c, part 3c-v of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PairingIdentity3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingTerms3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: pointwise algebra -/

section Alg

variable (ζ : Fin 3 → ℂ)

/-- The four-term split `pert(φ - a, φ' - c) = pert(φ,φ') - pert(φ,c) - pert(a,φ') + pert(a,c)`. -/
theorem pertPair_four (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (φ a φ' c : R3 → ℂ)
    (dφ da dφ' dc : Fin 3 → R3 → ℂ) (x : R3) :
    pertPair ζ r V G (fun y => φ y - a y) (fun m y => dφ m y - da m y) (fun y => φ' y - c y)
        (fun m y => dφ' m y - dc m y) x =
      pertPair ζ r V G φ dφ φ' dφ' x - pertPair ζ r V G φ dφ c dc x
        - pertPair ζ r V G a da φ' dφ' x + pertPair ζ r V G a da c dc x := by
  simp only [pertPair, Fin.sum_univ_three]
  ring

/-- `pert` only sees the coefficients at the point. -/
theorem pertPair_congr_coef {r V r' V' : R3 → ℂ} {G G' : Fin 3 → R3 → ℂ} {x : R3}
    (hr : r x = r' x) (hV : V x = V' x) (hG : ∀ m, G m x = G' m x) (u : R3 → ℂ)
    (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) :
    pertPair ζ r V G u du u' du' x = pertPair ζ r' V' G' u du u' du' x := by
  simp only [pertPair, hr, hV, hG]

/-- With zero coefficients at the point, `pert` vanishes there. -/
theorem pertPair_zero_coef {r V : R3 → ℂ} {G : Fin 3 → R3 → ℂ} {x : R3}
    (hr : r x = 0) (hV : V x = 0) (hG : ∀ m, G m x = 0) (u : R3 → ℂ)
    (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) :
    pertPair ζ r V G u du u' du' x = 0 := by
  simp only [pertPair, hr, hV, hG, zero_mul, Finset.sum_const_zero, sub_zero, add_zero]

/-- The integral of the eight-term combination. -/
theorem integral_eight {f₁ f₂ g₁ g₂ h₁ h₂ k₁ k₂ : R3 → ℂ} (i₁ : Integrable f₁) (i₂ : Integrable f₂)
    (j₁ : Integrable g₁) (j₂ : Integrable g₂) (l₁ : Integrable h₁) (l₂ : Integrable h₂)
    (m₁ : Integrable k₁) (m₂ : Integrable k₂) :
    ∫ x, ((f₁ x - g₁ x - h₁ x + k₁ x) - (f₂ x - g₂ x - h₂ x + k₂ x)) =
      ((∫ x, f₁ x) - ∫ x, f₂ x) - ((∫ x, g₁ x) - ∫ x, g₂ x) - ((∫ x, h₁ x) - ∫ x, h₂ x)
        + ((∫ x, k₁ x) - ∫ x, k₂ x) := by
  have e : ∀ x, (f₁ x - g₁ x - h₁ x + k₁ x) - (f₂ x - g₂ x - h₂ x + k₂ x) =
      (f₁ x - f₂ x) - (g₁ x - g₂ x) - (h₁ x - h₂ x) + (k₁ x - k₂ x) := fun x => by ring
  simp_rw [e]
  rw [integral_add (f := fun x => f₁ x - f₂ x - (g₁ x - g₂ x) - (h₁ x - h₂ x))
      (g := fun x => k₁ x - k₂ x) (((i₁.sub i₂).sub (j₁.sub j₂)).sub (l₁.sub l₂)) (m₁.sub m₂),
    integral_sub (f := fun x => f₁ x - f₂ x - (g₁ x - g₂ x)) (g := fun x => h₁ x - h₂ x)
      ((i₁.sub i₂).sub (j₁.sub j₂)) (l₁.sub l₂),
    integral_sub (f := fun x => f₁ x - f₂ x) (g := fun x => g₁ x - g₂ x) (i₁.sub i₂) (j₁.sub j₂),
    integral_sub i₁ i₂, integral_sub j₁ j₂, integral_sub l₁ l₂, integral_sub m₁ m₂]

theorem rearrange_five {q a b c d e : ℂ} (h : q = a - b + c - d - e) :
    q = a - d - e + c - b := by
  rw [h]; ring

end Alg

/-! ## Section 2: the conjugated realisation at `conj z` -/

section ConjAt

variable {τ : ℝ} (hτ : τ ≠ 0) {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
  {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem conjReal_opA_star (z : L2) :
    conjReal Φ (opA hτ F.neg (star z)) = fun x => conj (Φ (opA hτ F z) x) := by
  funext x
  simp only [conjReal, opA_star, habConjDotInv_habConjDot]

theorem conjRealD_opA_star (m : R3) (z : L2) :
    conjRealD DΦ m (opA hτ F.neg (star z)) = fun x => conj (DΦ m (opA hτ F z) x) := by
  funext x
  simp only [conjRealD, opA_star, habConjDotInv_habConjDot]

end ConjAt

/-! ## Section 3: from the box to `ℝ³` -/

section Box

variable {L : ℝ} {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} (ζ : Fin 3 → ℂ)
  (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- **Box to `ℝ³`.** If the two coefficient triples agree off `Q_L` and the `L^∞` coefficients
are a.e. those of Definition 2.2, the box integral of `pert(Δ)` is `∫_{ℝ³} pert₁ - pert₂`. -/
theorem integral_box_eq
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) :
    ∫ x, pertPair ζ (coefR γ₁ χ₁ - coefR γ₂ χ₂) (coefV γ₁ χ₁ - coefV γ₂ χ₂)
        (coefG γ₁ χ₁ - coefG γ₂ χ₂) u du u' du' x ∂(μBox3 L) =
      ∫ x, (pertPair ζ (fun x => r₁ x) (fun x => V₁ x) (fun m x => G₁ m x) u du u' du' x -
        pertPair ζ (fun x => r₂ x) (fun x => V₂ x) (fun m x => G₂ m x) u du u' du' x) := by
  rw [μBox3, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hout x hx
    exact pertPair_zero_coef ζ (by rw [Pi.sub_apply, h1, sub_self])
      (by rw [Pi.sub_apply, h2, sub_self]) (fun m => by rw [Pi.sub_apply, Pi.sub_apply, h3, sub_self])
      u du u' du']
  refine integral_congr_ae ?_
  filter_upwards [hcoef₁, hcoef₂] with x h1 h2
  rw [pertPair_sub]
  refine pertPair_congr_coef ζ ?_ ?_ (fun m => ?_) u du u' du'
  · rw [Pi.sub_apply, Pi.sub_apply, h1.1, h2.1]
  · rw [Pi.sub_apply, Pi.sub_apply, h1.2.1, h2.2.1]
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h1.2.2, h2.2.2]

end Box

/-! ## Section 4: the identity -/

section Main

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
  {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **Rung 1c part 3c: the exact pairing identity (`hpair`).** Let `z₁` solve the medium-1
equation `𝒯₁ z₁ = C₁⁺ g` and `z₂` the medium-2 adjoint equation `𝒯₂† z₂ = C₂⁻ k` (frame `F`,
coefficients of Definition 2.2, `γ₁, γ₂` with equal weak DtN maps on `Q_L`, coefficients agreeing
off `Q_L`). Then
`⟪k, (Q₁ - Q₂) g⟫ = ⟪C₁⁻k, z₁⟫ - ⟪C₂⁻k, z₁⟫ + ⟪z₂, C₁⁺g⟫ - ⟪z₂, C₂⁺g⟫ - ⟪z₂, (𝒯₁ - 𝒯₂) z₁⟫`. -/
theorem pairing_identity (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
    (z₁ z₂ : L2) (g k : Weights)
    (hfix₁ : opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) z₁ =
      srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)
    (hfix₂ : ContinuousLinearMap.adjoint (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld)) z₂ =
      srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k) :
    ⟪k, (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) g⟫_ℂ =
      ⟪srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ k, z₁⟫_ℂ
        - ⟪srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k, z₁⟫_ℂ
        + ⟪z₂, srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g⟫_ℂ
        - ⟪z₂, srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ g⟫_ℂ
        - ⟪z₂, (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) -
            opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld)) z₁⟫_ℂ := by
  have hfix₂' : opT hτ F.neg (formR (habZeta τ F.neg) r₂ V₂ G₂ (conjMap Lφ)
      fun m => conjMap (Ld m)) (star z₂) =
      opSrc hτ F.neg (formRSrc (habZeta τ F.neg) r₂ V₂ G₂ (conjMap Lφ) (fun m => conjMap (Ld m))
        (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3)
        fun m => extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
          (unitE m)) (star k) := by
    rw [adjoint_fixed_conj hτ F r₂ V₂ G₂ Lφ Ld hfix₂]
    exact star_star _
  have hR' := habRealise6_conj hR
  have h13' : inner ℝ F.neg.e1 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h13, neg_zero]
  have h23' : inner ℝ F.neg.e2 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h23, neg_zero]
  have hLφ' : ∀ ψ, (conjMap Lφ ψ : R3 → ℂ) =ᵐ[volume]
      fun x => conj (η x) * conjReal Φ ψ x := fun ψ => coeFn_conjMap hLφ ψ
  have hLd' : ∀ m ψ, (conjMap (Ld m) ψ : R3 → ℂ) =ᵐ[volume]
      fun x => conj (η x) * conjRealD DΦ (unitE m) ψ x := fun m ψ => coeFn_conjMap (hLd m) ψ
  have hsol₁ := fun ℓ => isConjSol_of_opT_eq_opSrc hτ hR r₁ V₁ G₁ hη hηc hLφ hLd he3 h13 h23 z₁ g
    hfix₁ hL hc_min hE₁ hγ₁ hCγ₁ hχ₁ hne₁ hc₁ hcoef₁ hηr₁ ℓ
  have hsol₂ := fun ℓ => isConjSol_of_opT_eq_opSrc hτ hR' r₂ V₂ G₂ (continuous_conj_cut hη)
    (hasCompactSupport_conj_cut hηc) hLφ' hLd' he3 h13' h23' (star z₂) (star k) hfix₂' hL hc_min
    hE₂ hγ₂ hCγ₂ hχ₂ hne₂ hc₂ hcoef₂ (hηr_conj r₂ V₂ G₂ hηr₂) ℓ
  have h0 := integral_pertPair_eq_zero hL hc_min hdtn hχ₁ hχ₂ hc₁ hc₂ hb _ _ _ _ _ _
    (hsol₁ Complex.reCLM) (hsol₁ Complex.imCLM) (hsol₂ Complex.reCLM) (hsol₂ Complex.imCLM)
  rw [integral_box_eq (habZeta τ F) r₁ V₁ r₂ V₂ G₁ G₂ hout hcoef₁ hcoef₂] at h0
  simp only [conjReal_opA_star, conjRealD_opA_star, pertPair_four] at h0
  have q₁ := inner_freeQ_eq (τ := τ) F hη hηc he3 r₁ V₁ G₁ hηr₁ k g
  have q₂ := inner_freeQ_eq (τ := τ) F hη hηc he3 r₂ V₂ G₂ hηr₂ k g
  have p₁ := inner_srcPlus_eq hτ F hη hηc he3 r₁ V₁ G₁ hLφ hLd hηr₁ z₂ g
  have p₂ := inner_srcPlus_eq hτ F hη hηc he3 r₂ V₂ G₂ hLφ hLd hηr₂ z₂ g
  have m₁ := inner_srcMinus_eq hτ F hη hηc he3 r₁ V₁ G₁ hLφ hLd hηr₁ k z₁
  have m₂ := inner_srcMinus_eq hτ F hη hηc he3 r₂ V₂ G₂ hLφ hLd hηr₂ k z₁
  have t₁ := inner_opPert_eq hτ F r₁ V₁ G₁ hLφ hLd hηr₁ z₁ z₂
  have t₂ := inner_opPert_eq hτ F r₂ V₂ G₂ hLφ hLd hηr₂ z₁ z₂
  rw [integral_eight q₁.2 q₂.2 p₁.2 p₂.2 m₁.2 m₂.2 t₁.2 t₂.2, ← q₁.1, ← q₂.1, ← p₁.1, ← p₂.1,
    ← m₁.1, ← m₂.1, ← t₁.1, ← t₂.1] at h0
  rw [sub_apply, inner_sub_right, sub_apply, opT, opT,
    add_apply, add_apply, inner_sub_right, inner_add_right,
    inner_add_right]
  linear_combination h0

open MathlibExt.Analysis.Scattering.W12CompressionAlgebra in
/-- **`hpair` of `compression_eq`, discharged.** For the concrete operators `𝒯_j = opT`,
`C₁⁺ = srcPlus₁`, `C₁⁻ = srcMinus₁`, `C₂⁺ = srcPlus₂`, `C₂⁻ = srcMinus₂`, `Q = Q₁ - Q₂` and any partial
inverses `W₁, W₂` with finite-rank defects `F₁, F₂`, the exact pairing identity holds on the
compatible weights. -/
theorem hpair_of_compat (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
{W₁ W₂ F₁ F₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld) - F₂) = 1) :
    ∀ g ∈ compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂),
      ∀ k ∈ compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂),
      ⟪k, (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) g⟫_ℂ =
        ⟪srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ k, W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)⟫_ℂ
        - ⟪ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k),
            srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ g⟫_ℂ
        - ⟪ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k),
            (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) -
              opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld))
              (W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g))⟫_ℂ
        + ⟪ContinuousLinearMap.adjoint W₂ (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k),
            srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g⟫_ℂ
        - ⟪srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂ k,
            W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁ g)⟫_ℂ := by
  intro g hg k hk
  have e₁ := solve₁ hW₁ (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).1)
  have e₂ := solve₂ hW₂ (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hk).2)
  have hp := pairing_identity hτ F hη hηc he3 hR hLφ hLd h13 h23 hL hc_min hdtn hγ₁ hγ₂ hCγ₁ hCγ₂
    hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout r₁ V₁ r₂ V₂ G₁ G₂ hcoef₁ hcoef₂ hηr₁ hηr₂ _ _ g k e₁ e₂
  exact rearrange_five hp

open MathlibExt.Analysis.Scattering.W12CompressionAlgebra in
/-- **Proposition 2.7 (2.7) for `W^{1,2}` conductivities**: `P Q P = P (N₁ - N₂) P` on the
compatible weights, with the concrete operators of rung 1c and no remaining pairing hypothesis. -/
theorem compression_eq_W12 (hR : HabRealise6 τ F Φ DΦ)
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable γ₁ volume) (hγ₂ : AEStronglyMeasurable γ₂ volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |γ₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |γ₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hne₁ : ∀ x, χ₁ x ≠ 0) (hne₂ : ∀ x, χ₂ x ≠ 0) (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hout : ∀ x ∉ boxSetND b3 L, coefR γ₁ χ₁ x = coefR γ₂ χ₂ x ∧
      coefV γ₁ χ₁ x = coefV γ₂ χ₂ x ∧ ∀ m, coefG γ₁ χ₁ m x = coefG γ₂ χ₂ m x)
    (r₁ V₁ r₂ V₂ : Lp ℂ ∞ (volume : Measure R3)) (G₁ G₂ : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3), r₁ x = coefR γ₁ χ₁ x ∧ V₁ x = coefV γ₁ χ₁ x ∧
      ∀ m, G₁ m x = coefG γ₁ χ₁ m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3), r₂ x = coefR γ₂ χ₂ x ∧ V₂ x = coefV γ₂ χ₂ x ∧
      ∀ m, G₂ m x = coefG γ₂ χ₂ m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₁ x = 0 ∧ V₁ x = 0 ∧ ∀ m, G₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r₂ x = 0 ∧ V₂ x = 0 ∧ ∀ m, G₂ m x = 0))
{W₁ W₂ F₁ F₂ : L2 →L[ℂ] L2}
    (hW₁ : (opT hτ F (formR (habZeta τ F) r₁ V₁ G₁ Lφ Ld) - F₁) ∘L W₁ = 1)
    (hW₂ : W₂ ∘L (opT hτ F (formR (habZeta τ F) r₂ V₂ G₂ Lφ Ld) - F₂) = 1)  :
    (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection ∘L
      (freeQ (τ := τ) F hη hηc he3 r₁ V₁ G₁ - freeQ (τ := τ) F hη hηc he3 r₂ V₂ G₂) ∘L
      (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection =
    (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection ∘L
      (respOp W₁ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁) (srcMinus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁) -
        respOp W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)
          (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)) ∘L
      (compat F₁ F₂ W₁ W₂ (srcPlus hτ F hη hηc he3 Lφ Ld r₁ V₁ G₁)
        (srcMinus hτ F hη hηc he3 Lφ Ld r₂ V₂ G₂)).starProjection :=
  compression_eq hW₁ hW₂ (hpair_of_compat hτ F hη hηc he3 hR hLφ hLd h13 h23 hL hc_min hdtn hγ₁ hγ₂
    hCγ₁ hCγ₂ hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout r₁ V₁ r₂ V₂ G₁ G₂ hcoef₁ hcoef₂ hηr₁ hηr₂ hW₁ hW₂)

end Main

end MathlibExt.Analysis.Scattering.W12PairingIdentity3D
