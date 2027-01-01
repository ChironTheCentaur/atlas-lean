/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

/-!
# Tests for `SUVHamiltonianIdentity3D`

Axiom audit, negative controls (each load-bearing hypothesis removed: the same closing term
fails), a concrete pair (flat cometric against the zero cometric) where the package is built,
lens data fail and the integral is NOT zero, and a check that SUV's printed `B`-form misses a
term that the true integrand has.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3)
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
open Set

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.SUVHamiltonianIdentity3D

/-! ## Negative controls -/

example {Gm₁ Gm₂ : CoMetric3D} {DGm₁ DGm₂ : CoDeriv3D} (g₁ : Form3D) (F : HamFlow Gm₂ DGm₂)
    (bdf : E3 → ℝ) (Fd : ℝ) {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hlens : F.Φ (Z 0) ℓ = Z ℓ)
    (hinv : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ ξ : Cov3, g₁ (Z s).1 (Gm₁ (Z s).1 ξ) = ξ)
    (hinv' : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v : E3, Gm₁ (Z s).1 (g₁ (Z s).1 v) = v)
    (hsymm : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v w : E3, g₁ (Z s).1 v w = g₁ (Z s).1 w v) :
    ∫ s in (0 : ℝ)..ℓ, suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F bdf Fd Z ℓ s = 0 := by
  fail_if_success
    (clear hlens
     exact suv_identity_u g₁ F bdf Fd hZ hV₁ (by assumption) (fun _ _ => rfl) hinv hinv' hsymm)
  fail_if_success
    (clear hsymm
     exact suv_identity_u g₁ F bdf Fd hZ hV₁ hlens (fun _ _ => rfl) hinv hinv' (by assumption))
  fail_if_success
    (clear hinv'
     exact suv_identity_u g₁ F bdf Fd hZ hV₁ hlens (fun _ _ => rfl) hinv (by assumption) hsymm)
  exact suv_identity_u g₁ F bdf Fd hZ hV₁ hlens (fun _ _ => rfl) hinv hinv' hsymm

/-! ## A concrete pair: flat cometric against the zero cometric -/

/-- The flat raising operator `c ↦ Σⱼ c(eⱼ) eⱼ`. -/
def flatGm : CoMetric3D := fun _ => ∑ j, (ContinuousLinearMap.apply ℝ ℝ (e j)).smulRight (e j)

/-- The zero cometric has the constant flow. -/
def zeroFlow : HamFlow (fun _ => 0) (fun _ => 0) where
  Φ p _ := p
  DΦ _ _ := ContinuousLinearMap.id ℝ Phase3
  cont_V := by
    have : hamField (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
      funext p; simp [hamField, quadDeriv]
    rw [this]; exact continuous_const
  cont_Φ := continuous_fst.continuousOn
  cont_D := continuousOn_const
  hasFDeriv p τ _ := by
    have h0 : hamField (fun _ => 0) (fun _ => 0) p = 0 := by simp [hamField, quadDeriv]
    change HasFDerivAt (fun q : Phase3 × ℝ => q.1) _ (p, τ)
    rw [h0]
    refine (hasFDerivAt_fst (p := (p, τ)) (𝕜 := ℝ) (E := Phase3) (F := ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    rw [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_zero, add_zero]
  transport p τ _ := by simp [hamField, quadDeriv]
  init _ := rfl
  D_zero _ := rfl

lemma flat_line_bichar (x₀ : E3) (ξ₀ : Cov3) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    IsBichar flatGm (fun _ => 0) (fun s => (x₀ + s • flatGm x₀ ξ₀, ξ₀)) ℓ := by
  refine ⟨hℓ, fun s _ => ?_⟩
  have h1 : HasDerivWithinAt (fun s : ℝ => x₀ + s • flatGm x₀ ξ₀) (flatGm x₀ ξ₀) (Icc 0 ℓ) s := by
    simpa using ((hasDerivWithinAt_id s (Icc 0 ℓ)).smul_const (flatGm x₀ ξ₀)).const_add x₀
  refine (h1.prodMk (hasDerivWithinAt_const s _ ξ₀)).congr_deriv ?_
  simp [hamField, quadDeriv, flatGm]

/-- Without lens data the identity is false: here the integral is `(ℓ v, 0) ≠ 0`. -/
example : ∃ (Z : ℝ → Phase3),
    IsBichar flatGm (fun _ => 0) Z 1 ∧ zeroFlow.Φ (Z 0) 1 ≠ Z 1 ∧
      ∫ s in (0 : ℝ)..1, hamIntegrand flatGm (fun _ => 0) zeroFlow Z 1 s ≠ 0 := by
  have hcont : Continuous (hamField flatGm (fun _ => (0 : E3 →L[ℝ] Cov3 →L[ℝ] E3))) := by
    have : hamField flatGm (fun _ => 0) = fun p => (flatGm p.1 p.2, 0) := by
      funext p; simp [hamField, quadDeriv]
    rw [this]
    exact (by fun_prop : Continuous fun p : Phase3 =>
      (∑ j, (ContinuousLinearMap.apply ℝ ℝ (e j)).smulRight (e j)) p.2).prodMk continuous_const
  have hv : flatGm 0 (eDual 0) = e 0 := by
    ext k
    fin_cases k <;> simp [flatGm, eDual, e, Fin.sum_univ_three]
  have hne : e 0 ≠ 0 := by
    intro h
    have := congrArg (fun v : E3 => v 0) h
    simp [e] at this
  refine ⟨fun s => (0 + s • flatGm 0 (eDual 0), eDual 0), flat_line_bichar _ _ _ zero_le_one,
    ?_, ?_⟩
  · simpa [zeroFlow, hv] using fun h => hne h.symm
  · rw [ham_su_defect zeroFlow (flat_line_bichar _ _ _ zero_le_one) hcont]
    simp [zeroFlow, hv, hne]

/-! ## SUV's printed `B`-term misses a term of the true integrand -/

/-- With the symmetric cometric difference `f c = c(e₀) e₁ + c(e₁) e₀` and `ξ = e⁰`, the quantity
`f(ξ, ξ) = ξ(f ξ)` vanishes, so SUV's printed term `Bᵢ f(ξ, ξ)` is `0`, while the true term
`∂Ξ̃/∂x (f ξ)` is `L(e₁)`, nonzero for a position-to-momentum block `L` that sees `e₁`. -/
example : ∃ (f : Cov3 →L[ℝ] E3) (L : E3 →L[ℝ] Cov3) (ξ : Cov3),
    (∀ c d : Cov3, d (f c) = c (f d)) ∧ ξ (f ξ) = 0 ∧ L (f ξ) ≠ 0 := by
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ (e 0)).smulRight (e 1) +
      (ContinuousLinearMap.apply ℝ ℝ (e 1)).smulRight (e 0),
    (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (eDual 0), eDual 0, ?_, ?_, ?_⟩
  · intro c d
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.apply_apply, map_add, map_smul, smul_eq_mul]
    ring
  · simp [eDual, e]
  · intro h
    have := congrArg (fun c : Cov3 => c (e 0)) h
    simp [eDual, e] at this

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D.suv_identity_u' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_identity_u

/--
info: 'MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D.isBichar_of_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBichar_of_geodesic

/--
info: 'MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D.suvA_zero_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suvA_zero_apply

end MathlibExtTest.Analysis.Scattering.SUVHamiltonianIdentity3D

end
