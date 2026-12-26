/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
public import MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D

/-!
# The conjugated magnetic form (Theorem A, MS5a kill sub-test)

B. Haberman, *Unique determination of a magnetic Schrödinger operator with unbounded magnetic
potential from boundary data*, IMRN (2018), arXiv:1512.01580, proof of Theorem 1.1, eq.
`(laqzdef)`: `L_{A,q,ζ} = e^{-x·ζ} L_{A,q} e^{x·ζ} = -Δ_ζ - 2iζ·A + D·A + 2A·D + A² + q`
(`D = -i∇`). The paper's display omits `A²`; its list `q_{j,1} = A_j²` of the terms in `Z₁`
shows it is meant.

This file checks that conjugation **in Lean**, against MS0's frozen `magIntegrand`, so that the
form MS5a bounds is the one whose zeros are MS0's weak solutions. With `u = e^{x·ζ} f` and the
test `w = e^{-x·ζ} χ`:

* `magIntegrand_conj`: pointwise, `magIntegrand P u ∇u w ∇w = lead + magConjIntegrand`, where
  `lead = Σⱼ (∂ⱼf + ζⱼ f)(∂ⱼχ − ζⱼ χ)` and `magConjIntegrand` is the weak form of
  `-2iζ·A + D·A + 2A·D + A² + q`;
* `pd_exp_mul`, `pd_expNeg_mul`: those gradients are the true ones;
* `integral_magLead`: `∫ lead = -∫ (Δ_ζ f) χ` for Schwartz `f` and a smooth compactly supported
  `χ`.

Status: kill sub-test of MS5a (signs of the conjugated operator).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D

/-- The leading part `Σⱼ (∂ⱼf + ζⱼ f)(∂ⱼχ − ζⱼ χ)` (weakly `-(Δ_ζ f) χ`). -/
def magLeadIntegrand (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ)
    (Dχ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  ∑ j, (Df j x + habZeta τ F j * f x) * (Dχ j x - habZeta τ F j * χ x)

/-- The weak integrand of `-2iζ·A + D·A + 2A·D + A² + q` (`D = -i∇`, `q = g₀ + Σⱼ ∂ⱼgⱼ`)
paired with `χ`: `D·(A f) + A·D f` tested on `χ` is `i Aⱼ (f ∂ⱼχ − ∂ⱼf χ)`. -/
def magConjIntegrand (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ)
    (χ : R3 → ℂ) (Dχ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (Complex.I * (P.A j x : ℂ) * (f x * Dχ j x - Df j x * χ x) -
      2 * Complex.I * habZeta τ F j * (P.A j x : ℂ) * (f x * χ x) +
      (P.A j x : ℂ) ^ 2 * (f x * χ x) - P.g j x * (Df j x * χ x + f x * Dχ j x))) +
    P.g0 x * (f x * χ x)

theorem habCGOExp_mul_neg (τ : ℝ) (F : HabFrame) (x : R3) :
    habCGOExp τ F x * habCGOExp τ F.neg x = 1 := by
  simp only [habCGOExp, habZeta_neg, neg_mul, Finset.sum_neg_distrib, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero]

/-- **Conjugation of MS0's integrand.** -/
theorem magIntegrand_conj (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ)
    (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ) (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P (fun y => habCGOExp τ F y * f y)
        (fun j y => habCGOExp τ F y * (Df j y + habZeta τ F j * f y))
        (fun y => habCGOExp τ F.neg y * χ y)
        (fun j y => habCGOExp τ F.neg y * (Dχ j y - habZeta τ F j * χ y)) x =
      magLeadIntegrand τ F f Df χ Dχ x + magConjIntegrand τ F P f Df χ Dχ x := by
  have h := habCGOExp_mul_neg τ F x
  have key : magIntegrand P (fun y => habCGOExp τ F y * f y)
        (fun j y => habCGOExp τ F y * (Df j y + habZeta τ F j * f y))
        (fun y => habCGOExp τ F.neg y * χ y)
        (fun j y => habCGOExp τ F.neg y * (Dχ j y - habZeta τ F j * χ y)) x =
      (habCGOExp τ F x * habCGOExp τ F.neg x) *
        (magLeadIntegrand τ F f Df χ Dχ x + magConjIntegrand τ F P f Df χ Dχ x) := by
    simp only [magIntegrand, magLeadIntegrand, magConjIntegrand, Fin.sum_univ_three]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [key, h, one_mul]

/-- `∂ⱼ(e^{x·ζ} f) = e^{x·ζ}(∂ⱼ f + ζⱼ f)`. -/
theorem pd_exp_mul (τ : ℝ) (F : HabFrame) {f : R3 → ℂ} (hf : Differentiable ℝ f) (j : Fin 3)
    (x : R3) :
    pd j (fun y => habCGOExp τ F y * f y) x =
      habCGOExp τ F x * (pd j f x + habZeta τ F j * f x) := by
  have := fderiv_exp_mul τ F hf x j
  simp only [unitE] at this
  rw [pd, this, pd, add_comm (habZeta τ F j * f x)]

/-- `∂ⱼ(e^{-x·ζ} χ) = e^{-x·ζ}(∂ⱼ χ − ζⱼ χ)`. -/
theorem pd_expNeg_mul (τ : ℝ) (F : HabFrame) {χ : R3 → ℂ} (hχ : Differentiable ℝ χ) (j : Fin 3)
    (x : R3) :
    pd j (fun y => habCGOExp τ F.neg y * χ y) x =
      habCGOExp τ F.neg x * (pd j χ x - habZeta τ F j * χ x) := by
  rw [pd_exp_mul τ F.neg hχ j x, habZeta_neg, neg_mul, ← sub_eq_add_neg]

/-- **The leading part is `-Δ_ζ`**: `∫ Σⱼ (∂ⱼf + ζⱼ f)(∂ⱼχ − ζⱼ χ) = -∫ (Δ_ζ f) χ`. -/
theorem integral_magLead (τ : ℝ) (F : HabFrame) (f : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : IsTest χ) :
    ∫ x, magLeadIntegrand τ F f (fun j => pd j f) χ (fun j => pd j χ) x =
      -∫ x, habDeltaZeta τ F f x * χ x := by
  obtain ⟨hχs, hχc⟩ := hχ
  have hχs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hχs
  have hχd : Differentiable ℝ χ := hχs'.differentiable (by simp)
  have hfd : Differentiable ℝ (f : R3 → ℂ) := f.differentiable
  have hpf : ∀ j x, pd j f x = (∂_{unitE j} f : 𝓢(R3, ℂ)) x := fun j x => by
    rw [pd, SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  -- the product `f χ` and its derivatives
  have hfχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => f x * χ x :=
    (f.smooth ⊤).mul hχs'
  have hfχc : HasCompactSupport fun x => f x * χ x := hχc.mul_left
  have hprod : ∀ j x, fderiv ℝ (fun x => f x * χ x) x (unitE j) =
      pd j f x * χ x + f x * pd j χ x := fun j x => by
    rw [fderiv_fun_mul (hfd x) (hχd x)]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, pd, unitE]
    ring
  have hpt : ∀ x, magLeadIntegrand τ F f (fun j => pd j f) χ (fun j => pd j χ) x =
      (∑ j, (fderiv ℝ χ x (unitE j) - 2 * habZeta τ F j * χ x) * (∂_{unitE j} f : 𝓢(R3, ℂ)) x) +
        ∑ j, habZeta τ F j * fderiv ℝ (fun x => f x * χ x) x (unitE j) -
        (∑ j, habZeta τ F j ^ 2) * (f x * χ x) := by
    intro x
    simp only [magLeadIntegrand, hprod, ← hpf]
    simp only [pd, unitE, Fin.sum_univ_three]
    ring
  simp only [sum_habZeta_sq, zero_mul, sub_zero] at hpt
  have hcf : ∀ j, Continuous fun x => (∂_{unitE j} f : 𝓢(R3, ℂ)) x := fun j =>
    (∂_{unitE j} f : 𝓢(R3, ℂ)).continuous
  have i1 : ∀ j, Integrable fun x =>
      (fderiv ℝ χ x (unitE j) - 2 * habZeta τ F j * χ x) * (∂_{unitE j} f : 𝓢(R3, ℂ)) x :=
    fun j => (integrable_cont_mul (hcf j)
      ((continuous_fderiv_apply hχs' (unitE j)).sub (continuous_const.mul hχs'.continuous))
      ((hasCompactSupport_fderiv_apply hχc (unitE j)).sub hχc.mul_left)).congr
      (Eventually.of_forall fun x => mul_comm _ _)
  have i2 : ∀ j, Integrable fun x => habZeta τ F j * fderiv ℝ (fun x => f x * χ x) x (unitE j) :=
    fun j => ((continuous_fderiv_apply hfχ (unitE j)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hfχc (unitE j))).const_mul _
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (integrable_finsetSum _ fun j _ => i1 j) (integrable_finsetSum _ fun j _ => i2 j),
    integral_finsetSum _ fun j _ => i2 j, integral_finsetSum _ fun j _ => i1 j,
    integral_habDeltaZeta_mul f hχs' hχc]
  simp only [integral_const_mul, integral_fderiv_eq_zero hfχ hfχc, mul_zero,
    Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib, ← integral_neg]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
