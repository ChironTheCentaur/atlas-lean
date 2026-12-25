/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingExpand3D

/-!
# The four terms of the exact pairing (RC1 rung 1c, part 3c-iv)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Part 3c-iii reduced the exact
pairing to `∫ pert(u, u') = 0`, `u = φ_g - Φ(𝒜z₁)`, `u' = φ'_k - conj Φ(𝒜z₂)`. Here every
source/perturbation form of parts 1-2 (`formRSrc`, hence `formR`) is identified with a
`pertPair` integral of realised functions:

  `formRSrc ζ r V G Lφ Ld Mφ Md b g = ∫ pert_ζ(r, V, G)(u, u')`

whenever `Mφ g = η u`, `Md g = η ∂u`, `Lφ b = η conj u'`, `Ld b = η conj ∂u'` and `|η| = 1` on the
coefficients (`formRSrc_eq_integral_pertPair`). `pertPair` is bilinear (`pertPair_sub_left`,
`pertPair_sub_right`) and swaps with `ζ ↦ -ζ` (`pertPair_swap`), which is how the reflected
frame's source forms enter.

## Status

PARTIAL (RC1 rung 1c, part 3c-iv of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PairingTerms3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: algebra of `pertPair` -/

section Alg

variable (ζ : Fin 3 → ℂ) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ)

theorem pertPair_swap (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ)
    (du' : Fin 3 → R3 → ℂ) (x : R3) :
    pertPair (-ζ) r V G u du u' du' x = pertPair ζ r V G u' du' u du x := by
  simp only [pertPair, Pi.neg_apply]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun m _ => by ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  · ring

theorem pertPair_sub_left (u₁ u₂ : R3 → ℂ) (du₁ du₂ : Fin 3 → R3 → ℂ) (u' : R3 → ℂ)
    (du' : Fin 3 → R3 → ℂ) (x : R3) :
    pertPair ζ r V G (u₁ - u₂) (du₁ - du₂) u' du' x =
      pertPair ζ r V G u₁ du₁ u' du' x - pertPair ζ r V G u₂ du₂ u' du' x := by
  simp only [pertPair, Pi.sub_apply, Fin.sum_univ_three]
  ring

theorem pertPair_sub_right (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u₁ u₂ : R3 → ℂ)
    (du₁ du₂ : Fin 3 → R3 → ℂ) (x : R3) :
    pertPair ζ r V G u du (u₁ - u₂) (du₁ - du₂) x =
      pertPair ζ r V G u du u₁ du₁ x - pertPair ζ r V G u du u₂ du₂ x := by
  simp only [pertPair, Pi.sub_apply, Fin.sum_univ_three]
  ring

end Alg

/-! ## Section 2: source forms are `pertPair` integrals -/

section Forms

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem integrable_coef_of_ae (c : Lp ℂ ∞ (volume : Measure R3)) (f₁ f₂ : L2) {g₁ g₂ : R3 → ℂ}
    (h₁ : (f₁ : R3 → ℂ) =ᵐ[volume] g₁) (h₂ : (f₂ : R3 → ℂ) =ᵐ[volume] g₂) :
    Integrable (fun x => conj (g₂ x) * (c x * g₁ x)) volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) f₂ (mulCoef c f₁)).congr ?_
  filter_upwards [coeFn_mulCoef c f₁, h₁, h₂] with x hx e1 e2
  rw [hx, RCLike.inner_apply, e1, e2, mul_comm]

/-- One coefficient form, with its integrability. -/
theorem coefForm₂_term (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2) (L₂ : X →L[ℂ] L2)
    {b : X} {g : Y} {f₁ f₂ : R3 → ℂ} (h₁ : (L₁ g : R3 → ℂ) =ᵐ[volume] f₁)
    (h₂ : (L₂ b : R3 → ℂ) =ᵐ[volume] f₂) :
    coefForm₂ c L₁ L₂ b g = ∫ x, conj (f₂ x) * (c x * f₁ x) ∧
      Integrable (fun x => conj (f₂ x) * (c x * f₁ x)) volume :=
  ⟨coefForm₂_eq_integral_of_ae c L₁ L₂ h₁ h₂, integrable_coef_of_ae c _ _ h₁ h₂⟩

theorem ae_add_smul {L M : Y →L[ℂ] L2} {g : Y} {f h : R3 → ℂ}
    (hL : (L g : R3 → ℂ) =ᵐ[volume] f) (hM : (M g : R3 → ℂ) =ᵐ[volume] h) (c : ℂ) :
    ((L + c • M) g : R3 → ℂ) =ᵐ[volume] fun x => f x + c * h x := by
  rw [add_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (L g) (c • M g), Lp.coeFn_smul c (M g), hL, hM] with x e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]

theorem ae_sub_smul {L M : Y →L[ℂ] L2} {g : Y} {f h : R3 → ℂ}
    (hL : (L g : R3 → ℂ) =ᵐ[volume] f) (hM : (M g : R3 → ℂ) =ᵐ[volume] h) (c : ℂ) :
    ((L - c • M) g : R3 → ℂ) =ᵐ[volume] fun x => f x - c * h x := by
  rw [sub_apply, smul_apply]
  filter_upwards [Lp.coeFn_sub (L g) (c • M g), Lp.coeFn_smul c (M g), hL, hM] with x e1 e2 e3 e4
  rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]

/-- Pointwise: the coefficient-form integrands add up to `pertPair` where `|η|² = 1`, and both
sides vanish where the coefficients do. -/
theorem terms_eq_pertPair (ζ : Fin 3 → ℂ) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (η : R3 → ℂ)
    (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ) (u' : R3 → ℂ) (du' : Fin 3 → R3 → ℂ) (x : R3)
    (hx : conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0)) :
    (∑ m, conj (η x * conj (du' m x - ζ m * u' x)) * (r x * (η x * (du m x + ζ m * u x))))
      - (∑ m, (conj (η x * conj (u' x)) * (G m x * (η x * du m x)) +
          conj (η x * conj (du' m x)) * (G m x * (η x * u x))))
      + conj (η x * conj (u' x)) * (V x * (η x * u x)) =
      pertPair ζ r V G u du u' du' x := by
  simp only [pertPair, map_mul, Complex.conj_conj, Fin.sum_univ_three]
  rcases hx with h | ⟨h1, h2, h3⟩
  · linear_combination (r x * ((du 0 x + ζ 0 * u x) * (du' 0 x - ζ 0 * u' x)) +
      r x * ((du 1 x + ζ 1 * u x) * (du' 1 x - ζ 1 * u' x)) +
      r x * ((du 2 x + ζ 2 * u x) * (du' 2 x - ζ 2 * u' x)) -
      (G 0 x * (u' x * du 0 x + du' 0 x * u x) + G 1 x * (u' x * du 1 x + du' 1 x * u x) +
        G 2 x * (u' x * du 2 x + du' 2 x * u x)) + V x * (u x * u' x)) * h
  · simp [h1, h2, h3]

/-- **Every source form (2.5) is a `pertPair` integral of realised functions.** If
`Mφ g = η u`, `Md g = η ∂u`, `Lφ b = η conj u'`, `Ld b = η conj ∂u'` a.e. and `|η|² = 1` wherever a
coefficient is nonzero, then `ℛ(b, g) = ∫ pert_ζ(r, V, G)(u, u')`, and the integrand is integrable. -/
theorem formRSrc_eq_integral_pertPair (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    (Mφ : Y →L[ℂ] L2) (Md : Fin 3 → Y →L[ℂ] L2) {η : R3 → ℂ} {b : X} {g : Y}
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ} {u' : R3 → ℂ} {du' : Fin 3 → R3 → ℂ}
    (hM : (Mφ g : R3 → ℂ) =ᵐ[volume] fun x => η x * u x)
    (hMd : ∀ m, (Md m g : R3 → ℂ) =ᵐ[volume] fun x => η x * du m x)
    (hL : (Lφ b : R3 → ℂ) =ᵐ[volume] fun x => η x * conj (u' x))
    (hLd : ∀ m, (Ld m b : R3 → ℂ) =ᵐ[volume] fun x => η x * conj (du' m x))
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0)) :
    formRSrc ζ r V G Lφ Ld Mφ Md b g =
        ∫ x, pertPair ζ (fun x => r x) (fun x => V x) (fun m x => G m x) u du u' du' x ∧
      Integrable (pertPair ζ (fun x => r x) (fun x => V x) (fun m x => G m x) u du u' du')
        volume := by
  have hP : ∀ m, ((Md m + ζ m • Mφ) g : R3 → ℂ) =ᵐ[volume]
      fun x => η x * (du m x + ζ m * u x) := fun m => by
    filter_upwards [ae_add_smul (hMd m) hM (ζ m)] with x hx
    rw [hx]; ring
  have hQ : ∀ m, ((Ld m - (starRingEnd ℂ) (ζ m) • Lφ) b : R3 → ℂ) =ᵐ[volume]
      fun x => η x * conj (du' m x - ζ m * u' x) := fun m => by
    filter_upwards [ae_sub_smul (hLd m) hL ((starRingEnd ℂ) (ζ m))] with x hx
    rw [hx, map_sub, map_mul]; ring
  have tR := fun m => coefForm₂_term r _ _ (hP m) (hQ m)
  have tG₁ := fun m => coefForm₂_term (G m) _ _ (hMd m) hL
  have tG₂ := fun m => coefForm₂_term (G m) _ _ hM (hLd m)
  have tV := coefForm₂_term V _ _ hM hL
  have hexp : formRSrc ζ r V G Lφ Ld Mφ Md b g =
      (∑ m, coefForm₂ r (Md m + ζ m • Mφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ) b g)
        - (∑ m, (coefForm₂ (G m) (Md m) Lφ b g + coefForm₂ (G m) Mφ (Ld m) b g))
        + coefForm₂ V Mφ Lφ b g := by
    simp [formRSrc]
  have hFe : ∀ᵐ x ∂(volume : Measure R3),
      ((∑ m, conj (η x * conj (du' m x - ζ m * u' x)) * (r x * (η x * (du m x + ζ m * u x))))
        - (∑ m, (conj (η x * conj (u' x)) * (G m x * (η x * du m x)) +
            conj (η x * conj (du' m x)) * (G m x * (η x * u x))))
        + conj (η x * conj (u' x)) * (V x * (η x * u x))) =
      pertPair ζ (fun x => r x) (fun x => V x) (fun m x => G m x) u du u' du' x := by
    filter_upwards [hηr] with x hx
    exact terms_eq_pertPair ζ (fun x => r x) (fun x => V x) (fun m x => G m x) η u du u' du' x hx
  have hi1 : Integrable (fun x => ∑ m, conj (η x * conj (du' m x - ζ m * u' x)) *
      (r x * (η x * (du m x + ζ m * u x)))) volume :=
    integrable_finsetSum Finset.univ fun m _ => (tR m).2
  have hG : ∀ m, Integrable (fun x => conj (η x * conj (u' x)) * (G m x * (η x * du m x)) +
      conj (η x * conj (du' m x)) * (G m x * (η x * u x))) volume :=
    fun m => (tG₁ m).2.add (tG₂ m).2
  have hi2 : Integrable (fun x => ∑ m, (conj (η x * conj (u' x)) * (G m x * (η x * du m x)) +
      conj (η x * conj (du' m x)) * (G m x * (η x * u x)))) volume :=
    integrable_finsetSum Finset.univ fun m _ => hG m
  have h12 : Integrable (fun x =>
      (∑ m, conj (η x * conj (du' m x - ζ m * u' x)) * (r x * (η x * (du m x + ζ m * u x))))
        - (∑ m, (conj (η x * conj (u' x)) * (G m x * (η x * du m x)) +
          conj (η x * conj (du' m x)) * (G m x * (η x * u x))))) volume := hi1.sub hi2
  have hFi := h12.add tV.2
  refine ⟨?_, hFi.congr hFe⟩
  rw [← integral_congr_ae hFe, integral_add h12 tV.2, integral_sub hi1 hi2,
    integral_finsetSum _ fun m _ => (tR m).2,
    integral_finsetSum _ fun m _ => hG m, hexp, tV.1]
  congr 2
  · exact Finset.sum_congr rfl fun m _ => (tR m).1
  · exact Finset.sum_congr rfl fun m _ => by
      rw [integral_add (tG₁ m).2 (tG₂ m).2, (tG₁ m).1, (tG₂ m).1]

end Forms

end MathlibExt.Analysis.Scattering.W12PairingTerms3D
