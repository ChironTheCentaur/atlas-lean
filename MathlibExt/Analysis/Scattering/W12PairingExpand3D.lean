/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12AdjointFrame3D

/-!
# The exact pairing in physical variables (RC1 rung 1c, part 3c-iii)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. The complex conjugated form
`conjFormC` (part 3c-i) of the realised solutions `W = e^{x·ζ} u` (frame `F`) and
`W' = e^{x·ζ'} u'` (any frame `F'`; in the application `F' = F.neg`, part 3c-ii) is the box
integral of the complex physical integrand:

  `B^ℂ(W, W') = ∫_{Q_L} γ ∇(χ W)·∇(χ W')`   (`conjFormC_expPart`).

Here `W = (Re, Im)` of `e^{x·ζ} u` as a pair of `H¹(Q_L)` elements (`expPartH1`).

## Status

PARTIAL (RC1 rung 1c, part 3c-iii of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PairingExpand3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the complex form of realised solutions as a box integral -/

section Box

variable {L : ℝ} {τ : ℝ} {F F' : HabFrame}

theorem cutPartH1_grad_ae (ℓ : ℂ →L[ℝ] ℝ) (hL : 0 < L) {χc : R3 → ℝ}
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du) :
    ∀ᵐ x ∂(μBox3 L), ∀ i : Fin 3,
      ((cutPartH1 (τ := τ) (F := F) ℓ hL hχc hu hdu hw).1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        ℓ (physGrad τ F χc u du x i) := by
  filter_upwards [toH1Box3_ae hL _ _ _ _ _] with x hx i
  unfold cutPartH1
  rw [hx]
  simp [jetW]
  rfl

theorem iso_dot (γ : R3 → ℝ) (x : R3) (a b : Fin 3 → ℝ) :
    dotProduct a ((isoMat3 γ x).mulVec b) = γ x * ∑ i, a i * b i := by
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The integrand of `conjForm A hc a b`. -/
def formIntegrand (A : AnisoMatR 3) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) (a b : H1Box3 L)
    (x : R3) : ℝ :=
  dotProduct (fun i : Fin 3 => ((cutH1 hc a).1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec fun j : Fin 3 => ((cutH1 hc b).1 x : EuclideanSpace ℝ (Fin 4)) j.succ)

variable {γ χc : R3 → ℝ} {M : ℝ} {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
  {u' : R3 → ℂ} {du' : Fin 3 → R3 → ℂ}

/-- Pointwise: the complex physical integrand is the complexified real form integrand. -/
theorem physPair_ae (hL : 0 < L) (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hc : IsCut χc M)
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du') :
    ∀ᵐ x ∂(μBox3 L),
      (γ x : ℂ) * ∑ m, physGrad τ F χc u du x m * physGrad τ F' χc u' du' x m =
        ((formIntegrand (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw)
              (expPartH1 (τ := τ) (F := F') Complex.reCLM hL hu' hdu' hw') x -
            formIntegrand (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)
              (expPartH1 (τ := τ) (F := F') Complex.imCLM hL hu' hdu' hw') x : ℝ) : ℂ) +
          ((formIntegrand (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw)
              (expPartH1 (τ := τ) (F := F') Complex.imCLM hL hu' hdu' hw') x +
            formIntegrand (isoMat3 γ) hc (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)
              (expPartH1 (τ := τ) (F := F') Complex.reCLM hL hu' hdu' hw') x : ℝ) : ℂ) *
            Complex.I := by
  have e₁ := cutH1_expPartH1 (τ := τ) (F := F) Complex.reCLM hL hχc hc hu hdu hw
  have e₂ := cutH1_expPartH1 (τ := τ) (F := F) Complex.imCLM hL hχc hc hu hdu hw
  have e₃ := cutH1_expPartH1 (τ := τ) (F := F') Complex.reCLM hL hχc hc hu' hdu' hw'
  have e₄ := cutH1_expPartH1 (τ := τ) (F := F') Complex.imCLM hL hχc hc hu' hdu' hw'
  filter_upwards [cutPartH1_grad_ae (τ := τ) (F := F) Complex.reCLM hL hχc hu hdu hw,
    cutPartH1_grad_ae (τ := τ) (F := F) Complex.imCLM hL hχc hu hdu hw,
    cutPartH1_grad_ae (τ := τ) (F := F') Complex.reCLM hL hχc hu' hdu' hw',
    cutPartH1_grad_ae (τ := τ) (F := F') Complex.imCLM hL hχc hu' hdu' hw']
    with x h₁ h₂ h₃ h₄
  simp only [formIntegrand, e₁, e₂, e₃, e₄, iso_dot, h₁, h₂, h₃, h₄, Complex.reCLM_apply,
    Complex.imCLM_apply]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun i _ => by ring

theorem integrable_formIntegrand (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ)) (hc : IsCut χc M)
    (a b : H1Box3 L) : Integrable (formIntegrand (isoMat3 γ) hc a b) (μBox3 L) :=
  integrable_h1AnisoBilin_integrand_meas hL hc_min hE (cutH1 hc a) (cutH1 hc b)

/-- The complex physical integrand is integrable on the box. -/
theorem integrable_physPair (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hc : IsCut χc M)
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du') :
    Integrable (fun x => (γ x : ℂ) * ∑ m, physGrad τ F χc u du x m * physGrad τ F' χc u' du' x m)
      (μBox3 L) := by
  have hi := integrable_formIntegrand hL hc_min hE hc
  refine Integrable.congr ?_ (Filter.EventuallyEq.symm
    (physPair_ae (γ := γ) (τ := τ) (F := F) (F' := F') hL hχc hc hu hdu hw hu' hdu' hw'))
  exact ((hi _ _).sub (hi _ _)).ofReal.add (((hi _ _).add (hi _ _)).ofReal.mul_const _)

/-- **The complex exact pairing as a physical box integral.** -/
theorem conjFormC_expPart (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hc : IsCut χc M)
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du') :
    conjFormC (isoMat3 γ) hc
        (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw,
          expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)
        (expPartH1 (τ := τ) (F := F') Complex.reCLM hL hu' hdu' hw',
          expPartH1 (τ := τ) (F := F') Complex.imCLM hL hu' hdu' hw') =
      ∫ x, (γ x : ℂ) * ∑ m, physGrad τ F χc u du x m * physGrad τ F' χc u' du' x m
        ∂(μBox3 L) := by
  have hi := integrable_formIntegrand hL hc_min hE hc
  rw [integral_congr_ae (physPair_ae (γ := γ) (τ := τ) (F := F) (F' := F') hL hχc hc hu hdu hw hu' hdu' hw'),
    integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub (hi _ _) (hi _ _), integral_add (hi _ _) (hi _ _)]
  · unfold conjFormC
    apply Complex.ext <;> simp [conjForm, h1AnisoBilin, formIntegrand]
  · exact ((hi _ _).sub (hi _ _)).ofReal
  · exact (((hi _ _).add (hi _ _)).ofReal).mul_const _

end Box

/-! ## Section 2: the second solution in the reflected frame; the two media -/

section Diff

variable {L τ : ℝ} {F : HabFrame}

/-- `e^{x·ζ} e^{-x·ζ} = 1`. -/
theorem habCGOExp_mul_neg (τ : ℝ) (F : HabFrame) (x : R3) :
    habCGOExp τ F x * habCGOExp τ F.neg x = 1 := by
  rw [habCGOExp, habCGOExp, ← Complex.exp_add]
  simp [habZeta_neg]

/-- The flat part `∑ₘ (∂ₘu + ζₘu)(∂ₘu' - ζₘu')` of the pairing. -/
def flatPair (ζ : Fin 3 → ℂ) (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ)
    (du' : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  ∑ m, (du m x + ζ m * u x) * (du' m x - ζ m * u' x)

/-- **The perturbation part of the pairing (2.5)**, at coefficients `r, V, G`:
`∑ₘ r (∂ₘu + ζₘu)(∂ₘu' - ζₘu') - ∑ₘ Gₘ (u (∂ₘu' - ζₘu') + u' (∂ₘu + ζₘu)) + V u u'`. -/
def pertPair (ζ : Fin 3 → ℂ) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (u : R3 → ℂ)
    (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ m, r x * ((du m x + ζ m * u x) * (du' m x - ζ m * u' x)))
    - (∑ m, G m x * (u x * (du' m x - ζ m * u' x) + u' x * (du m x + ζ m * u x)))
    + V x * (u x * u' x)

/-- The Definition 2.2 coefficients of `(γ, χ)` as complex functions. -/
def coefR (γ χ : R3 → ℝ) (x : R3) : ℂ := ((γ x * χ x ^ 2 - 1 : ℝ) : ℂ)

def coefV (γ χ : R3 → ℝ) (x : R3) : ℂ := ((γ x * ∑ m, (fderiv ℝ χ x (unitE m)) ^ 2 : ℝ) : ℂ)

def coefG (γ χ : R3 → ℝ) (m : Fin 3) (x : R3) : ℂ :=
  ((-(γ x * χ x * fderiv ℝ χ x (unitE m)) : ℝ) : ℂ)

/-- **Pointwise**: `γ ∇(χ e^{x·ζ} u)·∇(χ e^{-x·ζ} u') = flat + pert(r, V, G)`. -/
theorem physPair_neg (γ χ : R3 → ℝ) (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ)
    (du' : Fin 3 → R3 → ℂ) (x : R3) :
    (γ x : ℂ) * ∑ m, physGrad τ F χ u du x m * physGrad τ F.neg χ u' du' x m =
      flatPair (habZeta τ F) u du u' du' x +
        pertPair (habZeta τ F) (coefR γ χ) (coefV γ χ) (coefG γ χ) u du u' du' x := by
  have hE := habCGOExp_mul_neg τ F x
  simp only [physGrad, flatPair, pertPair, coefR, coefV, coefG, habZeta_neg_fun, Pi.neg_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  linear_combination (↑(γ x) * ((↑(fderiv ℝ χ x (unitE m)) * u x + ↑(χ x) * (du m x +
    habZeta τ F m * u x)) * (↑(fderiv ℝ χ x (unitE m)) * u' x + ↑(χ x) * (du' m x -
    habZeta τ F m * u' x)))) * hE

theorem pertPair_sub (ζ : Fin 3 → ℂ) (r₁ V₁ r₂ V₂ : R3 → ℂ) (G₁ G₂ : Fin 3 → R3 → ℂ)
    (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) (x : R3) :
    pertPair ζ r₁ V₁ G₁ u du u' du' x - pertPair ζ r₂ V₂ G₂ u du u' du' x =
      pertPair ζ (r₁ - r₂) (V₁ - V₂) (G₁ - G₂) u du u' du' x := by
  simp only [pertPair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

variable {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
  {u' : R3 → ℂ} {du' : Fin 3 → R3 → ℂ}

/-- **The difference of the two complex pairings is the perturbation integral.** For `W = e^{x·ζ} u`
and `W' = e^{-x·ζ} u'`, `B₁^ℂ(W, W') - B₂^ℂ(W, W') = ∫_{Q_L} pert(r₁ - r₂, V₁ - V₂, G₁ - G₂)`: the
flat parts `∫ (∇ + ζ)u·(∇ - ζ)u'` cancel. -/
theorem conjFormC_sub_expPart (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du') :
    conjFormC (isoMat3 γ₁) hc₁
        (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw,
          expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)
        (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw',
          expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw') -
      conjFormC (isoMat3 γ₂) hc₂
        (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw,
          expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)
        (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw',
          expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw') =
      ∫ x, pertPair (habZeta τ F) (coefR γ₁ χ₁ - coefR γ₂ χ₂) (coefV γ₁ χ₁ - coefV γ₂ χ₂)
        (coefG γ₁ χ₁ - coefG γ₂ χ₂) u du u' du' x ∂(μBox3 L) := by
  rw [conjFormC_expPart hL hc_min hE₁ hχ₁ hc₁ hu hdu hw hu' hdu' hw',
    conjFormC_expPart hL hc_min hE₂ hχ₂ hc₂ hu hdu hw hu' hdu' hw',
    ← integral_sub (integrable_physPair hL hc_min hE₁ hχ₁ hc₁ hu hdu hw hu' hdu' hw')
      (integrable_physPair hL hc_min hE₂ hχ₂ hc₂ hu hdu hw hu' hdu' hw')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [physPair_neg, ← pertPair_sub]
  ring

/-- **Part 3c-iii, packaged: the exact pairing kills the perturbation integral.** Equal weak
DtN data, cutoffs agreeing on `∂Q_L`, the realised solution `e^{x·ζ} u` (medium 1, frame `F`)
and `e^{-x·ζ} u'` (medium 2, frame `F.neg`, parts 3b + 3c-ii) give
`∫_{Q_L} pert(r₁ - r₂, V₁ - V₂, G₁ - G₂)(u, u') = 0`. -/
theorem integral_pertPair_eq_zero (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂) (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du')
    (h₁r : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw))
    (h₁i : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw))
    (h₂r : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw'))
    (h₂i : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw')) :
    ∫ x, pertPair (habZeta τ F) (coefR γ₁ χ₁ - coefR γ₂ χ₂) (coefV γ₁ χ₁ - coefV γ₂ χ₂)
      (coefG γ₁ χ₁ - coefG γ₂ χ₂) u du u' du' x ∂(μBox3 L) = 0 := by
  have h := conjFormC_eq_of_equalDtN
    (w₁ := (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw,
      expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw))
    (w₂ := (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw',
      expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw'))
    hL hc_min hdtn hc₁ hc₂ hb h₁r h₁i h₂r h₂i
  rw [← conjFormC_sub_expPart hL hc_min hE₁ hE₂ hχ₁ hχ₂ hc₁ hc₂ hu hdu hw hu' hdu' hw', h,
    sub_self]

end Diff

end MathlibExt.Analysis.Scattering.W12PairingExpand3D
