/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcA2_3D

/-!
# The source functional split into its `A`-part and `q`-part (assembly rung A2-1)

Rung A2-1 of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file splits one functional, it does not prove the theorem.

MS5c's source functional `magSrc τ F hP a w = b(w, conj a) − ∫ conj(Δ_ζ a) w` is split pointwise:
* `srcA2I`, `srcAgradI`, `srcAzetaI`, `srcQI`: the `A²`, `A·∇`, `ζ·A` and `q` integrands of `b`,
  `magBilinIntegrand_split`, integrability of each;
* `srcA` (the `A`-part, including `−∫ conj(Δ_ζ a) w`), `srcQ` (the Lemma aq part), and
  `magSrc_eq_srcA_add_srcQ` (the decomposition the KU thread sums in step A1);
* `norm_integral_srcA2I_le`: the `A²` piece is `≤ (Σⱼ‖Aⱼ‖₄²)‖conj a‖_∞ (τ⁻¹ X^{1/2}(w))^{1/2}`,
  from A2-0's `habA2_src_le`, so its share of the source size is `O(τ⁻¹)`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

variable {P : MagPot}

/-- The `A²` integrand of `b(u, v)`. -/
def srcA2I (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  ∑ j, (P.A j x : ℂ) ^ 2 * (u x * v x)

/-- The `A·∇` integrand of `b(u, v)`. -/
def srcAgradI (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  ∑ j, (Complex.I * (P.A j x : ℂ) * (u x * sGrad v j x) -
    Complex.I * (P.A j x : ℂ) * (sGrad u j x * v x))

/-- The `ζ·A` integrand of `b(u, v)`. -/
def srcAzetaI (τ : ℝ) (F : HabFrame) (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  ∑ j, 2 * Complex.I * conj (habZeta τ F j) * (P.A j x : ℂ) * (u x * v x)

/-- The `q` integrand of `b(u, v)`. -/
def srcQI (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  (∑ j, (-(conj (P.g j x) * (u x * sGrad v j x)) - conj (P.g j x) * (sGrad u j x * v x))) +
    conj (P.g0 x) * (u x * v x)

theorem magBilinIntegrand_split (τ : ℝ) (F : HabFrame) (P : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) :
    magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x =
      srcA2I P u v x + srcAgradI P u v x + srcAzetaI τ F P u v x + srcQI P u v x := by
  simp only [magBilinIntegrand, srcA2I, srcAgradI, srcAzetaI, srcQI, Fin.sum_univ_three]
  ring

theorem integrable_srcA2I (hP : MagIntCoeff P) (u v : 𝓢(R3, ℂ)) :
    Integrable (srcA2I P u v) :=
  integrable_finsetSum _ fun j _ => integrable_coeff_mul₂ (hP.A2 j) u v

theorem integrable_srcAgradI (hP : MagIntCoeff P) (u v : 𝓢(R3, ℂ)) :
    Integrable (srcAgradI P u v) :=
  integrable_finsetSum _ fun j _ =>
    (integrable_coeff_mul₂ ((hP.A j).const_mul Complex.I) u (∂_{unitE j} v)).sub
      (integrable_coeff_mul₂ ((hP.A j).const_mul Complex.I) (∂_{unitE j} u) v)

theorem integrable_srcAzetaI (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (u v : 𝓢(R3, ℂ)) :
    Integrable (srcAzetaI τ F P u v) :=
  integrable_finsetSum _ fun j _ =>
    integrable_coeff_mul₂ ((hP.A j).const_mul (2 * Complex.I * conj (habZeta τ F j))) u v

theorem integrable_srcQI (hP : MagIntCoeff P) (u v : 𝓢(R3, ℂ)) :
    Integrable (srcQI P u v) :=
  (integrable_finsetSum _ fun j _ =>
    (integrable_coeff_mul₂ (integrable_conj (hP.g j)) u (∂_{unitE j} v)).neg.sub
      (integrable_coeff_mul₂ (integrable_conj (hP.g j)) (∂_{unitE j} u) v)).add
    (integrable_coeff_mul₂ (integrable_conj hP.g0) u v)

/-- The `A`-part of the source functional: `A²`, `A·∇`, `ζ·A` terms and `−∫ conj(Δ_ζ a) w`. -/
def srcA (τ : ℝ) (F : HabFrame) (P : MagPot) (a w : 𝓢(R3, ℂ)) : ℂ :=
  (∫ x, srcA2I P w (schwartzConj a) x) + (∫ x, srcAgradI P w (schwartzConj a) x) +
    (∫ x, srcAzetaI τ F P w (schwartzConj a) x) - ∫ x, conj (habDeltaZeta τ F a x) * w x

/-- The `q`-part of the source functional (the Lemma aq data `g₀, g`). -/
def srcQ (P : MagPot) (a w : 𝓢(R3, ℂ)) : ℂ := ∫ x, srcQI P w (schwartzConj a) x

/-- **Decomposition** `ℓ_a(w) = srcA a w + srcQ a w`. -/
theorem magSrc_eq_srcA_add_srcQ (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    magSrc τ F hP a w = srcA τ F P a w + srcQ P a w := by
  set v := schwartzConj a
  have h1 := integrable_srcA2I hP w v
  have h2 := integrable_srcAgradI hP w v
  have h3 := integrable_srcAzetaI τ F hP w v
  have h4 := integrable_srcQI hP w v
  have e : ∫ x, magBilinIntegrand τ F P w (sGrad w) v (sGrad v) x =
      (∫ x, srcA2I P w v x) + (∫ x, srcAgradI P w v x) + (∫ x, srcAzetaI τ F P w v x) +
        ∫ x, srcQI P w v x := by
    simp_rw [magBilinIntegrand_split]
    rw [integral_add (f := fun x => srcA2I P w v x + srcAgradI P w v x + srcAzetaI τ F P w v x)
        ((h1.add h2).add h3) h4,
      integral_add (f := fun x => srcA2I P w v x + srcAgradI P w v x) (h1.add h2) h3,
      integral_add h1 h2]
  rw [magSrc_apply, srcA, srcQ, e]
  ring

/-! ## The `A²` piece -/

/-- `x² ≤ c² y` gives `x ≤ c y^{1/2}` in `ℝ≥0∞`. -/
theorem le_mul_rpow_half_of_sq_le {x c y : ℝ≥0∞} (h : x ^ 2 ≤ c ^ 2 * y) :
    x ≤ c * y ^ (1 / 2 : ℝ) := by
  have h2 : ((x ^ 2) ^ (1 / 2 : ℝ)) ≤ (c ^ 2 * y) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  have e : ∀ z : ℝ≥0∞, (z ^ 2) ^ (1 / 2 : ℝ) = z := fun z => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e, e] at h2

/-- **The `A²` piece of the source**:
`|∫ Σⱼ Aⱼ² w v| ≤ (Σⱼ ‖Aⱼ‖₄²) ‖v‖_∞ (τ⁻¹ ‖w‖²_{X^{1/2}})^{1/2}`. -/
theorem norm_integral_srcA2I_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (hP : MagIntCoeff P)
    (v w : 𝓢(R3, ℂ)) :
    ‖∫ x, srcA2I P w v x‖ₑ ≤ (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) *
      eLpNorm (⇑v) ⊤ volume * ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := by
  have hv : AEStronglyMeasurable (⇑v) volume := v.continuous.aestronglyMeasurable
  have hj : ∀ j, ‖∫ x, (P.A j x : ℂ) ^ 2 * (w x * v x)‖ₑ ≤
      eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2 * eLpNorm (⇑v) ⊤ volume *
        ((ENNReal.ofReal τ)⁻¹ * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := fun j => by
    have hA := (hP.A j).aestronglyMeasurable
    have h := habA2_src_le hτ F hA hA hv w
    have e : ∫ x, (P.A j x : ℂ) ^ 2 * (w x * v x) =
        ∫ x, (P.A j x : ℂ) * (P.A j x : ℂ) * v x * w x :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e]
    refine le_mul_rpow_half_of_sq_le (h.trans (le_of_eq ?_))
    ring
  unfold srcA2I
  rw [integral_finsetSum _ fun j _ => integrable_coeff_mul₂ (hP.A2 j) w v, Finset.sum_mul,
    Finset.sum_mul]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
