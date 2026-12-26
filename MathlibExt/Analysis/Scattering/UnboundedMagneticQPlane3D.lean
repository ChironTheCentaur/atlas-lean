/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

/-!
# Unbounded magnetic stability, q step Q3a: the pairing at a plane wave is `q̂`

PAPER_STEP Step 6: when the amplitude product is the plane wave `e(x) = e^{−2πi⟨x,k⟩}` (and the
products of amplitudes and gradients are `∂ⱼe = −2πi kⱼ e`), the `q` part of the Step 0 pairing
is exactly `q̂(k) = ĝ₀(k) + ∑ⱼ 2πi kⱼ ĝⱼ(k)` (`qHat`, the convention of `HabStep6Bound`), for the
representation differences of two potentials of Haberman's class. This fixes the `2π` convention
(mismatch M5 of `HANDOFF_ASSEMBLY.md`): the frequency of the q step is `k` itself, with the
`e^{−2πi⟨x,k⟩}` normalisation of Mathlib's `𝓕`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D

open MeasureTheory Metric
open scoped FourierTransform InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The plane wave `e^{−2πi⟨x,k⟩}` of Mathlib's Fourier convention. -/
def planeW (k x : R3) : ℂ := (𝐞 (-⟪x, k⟫_ℝ) : ℂ)

theorem norm_planeW (k x : R3) : ‖planeW k x‖ = 1 := Circle.norm_coe _

theorem continuous_planeW (k : R3) : Continuous (planeW k) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)

theorem integral_mul_planeW (f : R3 → ℂ) (k : R3) : ∫ x, f x * planeW k x = 𝓕 f k := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [planeW, Circle.smul_def, smul_eq_mul, mul_comm]

theorem integrable_mul_planeW {f : R3 → ℂ} (hf : Integrable f) (k : R3) :
    Integrable fun x => f x * planeW k x :=
  hf.mul_bdd (c := 1) (continuous_planeW k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_planeW k x).le)

/-- **Q3a.** At a plane-wave amplitude product the `q` pairing on `B` is `q̂(k)`. -/
theorem integral_qPart_planeW {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (k : R3) {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hf : ∀ x, f₁ x * f₂ x = planeW k x)
    (hD : ∀ j x, Df₁ j x * f₂ x + f₁ x * Df₂ j x =
      -(2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) * planeW k x) :
    ∫ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB = qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k := by
  have hi0 : Integrable (g0Diff P₁ P₂) := (integrable_g0 h₁).sub (integrable_g0 h₂)
  have hij : ∀ j, Integrable (gDiff P₁ P₂ j) := fun j => (integrable_g h₁ j).sub (integrable_g h₂ j)
  have hpt : ∀ x, qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = g0Diff P₁ P₂ x * planeW k x +
      ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (gDiff P₁ P₂ j x * planeW k x) := by
    intro x
    simp only [qPart, hf, hD, g0Diff, gDiff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hz : ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → qPart P₁ P₂ f₁ Df₁ f₂ Df₂ x = 0 := by
    filter_upwards [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1 0, h₂.2.2.2.2.2.2.1 0,
      h₁.2.2.2.2.2.2.1 1, h₂.2.2.2.2.2.2.1 1, h₁.2.2.2.2.2.2.1 2, h₂.2.2.2.2.2.2.1 2]
      with x a1 a2 b1 b2 c1 c2 d1 d2 hx
    have hx' : x ∉ closedBall (0 : R3) (3 / 4) := fun h =>
      hx (closedBall_subset_ball (by norm_num) h)
    simp only [qPart, Fin.sum_univ_three, a1 hx', a2 hx', b1 hx', b2 hx', c1 hx', c2 hx', d1 hx',
      d2 hx', sub_self, zero_mul, add_zero]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  simp only [hpt]
  rw [integral_add (integrable_mul_planeW hi0 k)
      (integrable_finsetSum _ fun j _ => (integrable_mul_planeW (hij j) k).const_mul _),
    integral_finsetSum _ fun j _ => (integrable_mul_planeW (hij j) k).const_mul _,
    integral_mul_planeW, qHat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_planeW]

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D
