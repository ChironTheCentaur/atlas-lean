/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingTerms3D

/-!
# The operators of the exact pairing (RC1 rung 1c, part 3c-iv(b))

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. The four terms of the
expanded pairing `∫ pert(φ_g - Φ𝒜z₁, φ'_k - conj Φ𝒜z₂) = 0` are pairings of the operators

* `srcPlus`  `C⁺ = 𝒜⁻¹ S♯` (part 2): `⟪z, C⁺ g⟫ = ∫ pert(φ_g, conj Φ𝒜z)`;
* `srcMinus` `C⁻ k = conj (C'⁺ (conj k))`, the source of the reflected frame: `⟪C⁻ k, z⟫ =
  ∫ pert(Φ𝒜z, φ'_{conj k})`;
* `opPert` (`𝒯 - 𝒯₀`): `⟪z₂, (𝒯 - 𝒯₀) z₁⟫ = ∫ pert(Φ𝒜z₁, conj Φ𝒜z₂)`;
* `freeQ`, the free response on weights: `⟪k, Q g⟫ = ∫ pert(φ_g, φ'_{conj k})`.

## Status

PARTIAL (RC1 rung 1c, part 3c-iv(b) of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PairingOps3D

open MeasureTheory
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingTerms3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: conjugation of weights -/

section ConjW

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem star_add_Lp' (f g : Lp ℂ 2 μ) : star (f + g) = star f + star g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f, Lp.coeFn_star g] with x h1 h2 h3 h4 h5
  rw [h1, h3, Pi.star_apply, h2, Pi.add_apply, Pi.add_apply, star_add, h4, h5, Pi.star_apply,
    Pi.star_apply]

theorem star_smul_Lp' (c : ℂ) (f : Lp ℂ 2 μ) : star (c • f) = (starRingEnd ℂ c) • star f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (starRingEnd ℂ c) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h2, Pi.smul_apply, Pi.smul_apply, h4, Pi.star_apply, smul_eq_mul,
    smul_eq_mul, star_mul', Complex.star_def]

theorem norm_star_Lp' (f : Lp ℂ 2 μ) : ‖star f‖ = ‖f‖ := by
  have h : eLpNorm (⇑(star f : Lp ℂ 2 μ)) 2 μ = eLpNorm (⇑f) 2 μ :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) (by
      filter_upwards [Lp.coeFn_star f] with x hx
      rw [hx, Pi.star_apply, norm_star])
  rw [Lp.norm_def, Lp.norm_def, h]

/-- Complex conjugation on `L²(μ)`, conjugate-linear. -/
def conjLp (μ : Measure α) : Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := star
       map_add' := star_add_Lp'
       map_smul' := star_smul_Lp' } : Lp ℂ 2 μ →ₗ⋆[ℂ] Lp ℂ 2 μ) 1
    fun f => by rw [one_mul]; exact (norm_star_Lp' f).le

theorem conjLp_apply (f : Lp ℂ 2 μ) : conjLp μ f = star f := rfl

end ConjW

/-! ## Section 2: the operators -/

section Ops

theorem continuous_conj_cut {η : R3 → ℂ} (hη : Continuous η) : Continuous fun x => conj (η x) :=
  Complex.continuous_conj.comp hη

theorem hasCompactSupport_conj_cut {η : R3 → ℂ} (hηc : HasCompactSupport η) :
    HasCompactSupport fun x => conj (η x) :=
  hηc.comp_left (map_zero _)

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (Lφ : HabXDotSp τ F →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- The source `C⁺ g = 𝒜⁻¹ S♯ g` of part 2 (frame `F`). -/
def srcPlus : Weights →L[ℂ] L2 :=
  opSrc hτ F (formRSrc (habZeta τ F) r V G Lφ Ld (extOp hη hηc τ F e3)
    fun m => extDOp hη hηc τ F he3 (unitE m))

/-- The source of the reflected frame `F.neg`, conjugated back: `C⁻ k = conj (C'⁺ (conj k))`. -/
def srcMinus : Weights →L[ℂ] L2 :=
  (habConjL volume).comp
    ((opSrc hτ F.neg (formRSrc (habZeta τ F.neg) r V G (conjMap Lφ) (fun m => conjMap (Ld m))
      (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3)
      fun m => extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
        (unitE m))).comp (conjLp circleMeasure))

/-- `k ↦ conj (η̄ φ'_{conj k})`, the realised conjugated reflected plane wave. -/
def conjExt : Weights →L[ℂ] L2 :=
  (habConjL volume).comp
    ((extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3).comp
      (conjLp circleMeasure))

/-- Its derivatives. -/
def conjExtD (m : Fin 3) : Weights →L[ℂ] L2 :=
  (habConjL volume).comp
    ((extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
      (unitE m)).comp (conjLp circleMeasure))

/-- **The free response on weights**, `⟪k, Q g⟫ = ℛ(conj-realised k, realised g)`. -/
def freeQ : Weights →L[ℂ] Weights :=
  opOfForm₂ (formRSrc (habZeta τ F) r V G (conjExt (τ := τ) (e3 := e3) F hη hηc) (conjExtD (τ := τ) F hη hηc he3)
    (extOp hη hηc τ F e3) fun m => extDOp hη hηc τ F he3 (unitE m))

/-! ### The pairings -/

theorem inner_srcPlus (z : L2) (g : Weights) :
    ⟪z, srcPlus hτ F hη hηc he3 Lφ Ld r V G g⟫_ℂ =
      formRSrc (habZeta τ F) r V G Lφ Ld (extOp hη hηc τ F e3)
        (fun m => extDOp hη hηc τ F he3 (unitE m)) (opA hτ F z) g :=
  inner_opSrc hτ F _ z g

theorem inner_star_left (y z : L2) : ⟪star y, z⟫_ℂ = ⟪star z, y⟫_ℂ := by
  rw [← inner_conj_symm, inner_star_right, Complex.conj_conj]

theorem inner_srcMinus (k : Weights) (z : L2) :
    ⟪srcMinus hτ F hη hηc he3 Lφ Ld r V G k, z⟫_ℂ =
      formRSrc (habZeta τ F.neg) r V G (conjMap Lφ) (fun m => conjMap (Ld m))
        (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3)
        (fun m => extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
          (unitE m))
        (habConjDot τ F (opA hτ F z)) (star k) := by
  change ⟪star (opSrc hτ F.neg _ (star k)), z⟫_ℂ = _
  rw [inner_star_left, inner_opSrc, opA_star]

theorem inner_freeQ (k g : Weights) :
    ⟪k, freeQ (τ := τ) F hη hηc he3 r V G g⟫_ℂ =
      formRSrc (habZeta τ F) r V G (conjExt (τ := τ) (e3 := e3) F hη hηc)
        (conjExtD (τ := τ) F hη hηc he3) (extOp hη hηc τ F e3)
        (fun m => extDOp hη hηc τ F he3 (unitE m)) k g :=
  inner_opOfForm₂ _ k g

end Ops

/-! ## Section 3: the four terms as perturbation integrals -/

section Terms

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
  (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
  (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
  (hηr : ∀ᵐ x ∂(volume : Measure R3),
    conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))

theorem hηr_conj (hηr : ∀ᵐ x ∂(volume : Measure R3),
    conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0)) :
    ∀ᵐ x ∂(volume : Measure R3),
      conj (conj (η x)) * conj (η x) = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0) := by
  filter_upwards [hηr] with x hx
  rwa [Complex.conj_conj, mul_comm]

include hLφ hLd hηr in
/-- **The `C⁺` term**: `⟪z, C⁺ g⟫ = ∫ pert(φ_g, conj Φ𝒜z)`. -/
theorem inner_srcPlus_eq (z : L2) (g : Weights) :
    ⟪z, srcPlus hτ F hη hηc he3 Lφ Ld r V G g⟫_ℂ =
        ∫ x, pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m))
          (fun x => conj (Φ (opA hτ F z) x)) (fun m x => conj (DΦ (unitE m) (opA hτ F z) x)) x ∧
      Integrable (pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m))
          (fun x => conj (Φ (opA hτ F z) x)) (fun m x => conj (DΦ (unitE m) (opA hτ F z) x)))
        volume := by
  rw [inner_srcPlus]
  refine formRSrc_eq_integral_pertPair _ r V G Lφ Ld _ _ (coeFn_extOp_eq hη hηc τ F e3 g)
    (fun m => coeFn_extDOp_eq hη hηc τ F he3 (unitE m) g) ?_ ?_ hηr
  · filter_upwards [hLφ (opA hτ F z)] with x hx
    rw [hx, Complex.conj_conj]
  · intro m
    filter_upwards [hLd m (opA hτ F z)] with x hx
    rw [hx, Complex.conj_conj]

include hLφ hLd hηr in
/-- **The perturbation term**: `⟪z₂, (𝒯 - 𝒯₀) z₁⟫ = ∫ pert(Φ𝒜z₁, conj Φ𝒜z₂)`. -/
theorem inner_opPert_eq (z₁ z₂ : L2) :
    ⟪z₂, opPert hτ F (formR (habZeta τ F) r V G Lφ Ld) z₁⟫_ℂ =
        ∫ x, pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (Φ (opA hτ F z₁)) (fun m => DΦ (unitE m) (opA hτ F z₁))
          (fun x => conj (Φ (opA hτ F z₂) x)) (fun m x => conj (DΦ (unitE m) (opA hτ F z₂) x)) x ∧
      Integrable (pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (Φ (opA hτ F z₁)) (fun m => DΦ (unitE m) (opA hτ F z₁))
          (fun x => conj (Φ (opA hτ F z₂) x)) (fun m x => conj (DΦ (unitE m) (opA hτ F z₂) x)))
        volume := by
  rw [inner_opPert, ← formRSrc_self]
  refine formRSrc_eq_integral_pertPair _ r V G Lφ Ld Lφ Ld (hLφ _) (fun m => hLd m _) ?_ ?_ hηr
  · filter_upwards [hLφ (opA hτ F z₂)] with x hx
    rw [hx, Complex.conj_conj]
  · intro m
    filter_upwards [hLd m (opA hτ F z₂)] with x hx
    rw [hx, Complex.conj_conj]

include hLφ hLd hηr in
/-- **The `C⁻` term**: `⟪C⁻ k, z⟫ = ∫ pert(Φ𝒜z, φ'_{conj k})`, with `φ'` the plane wave of the
reflected frame. -/
theorem inner_srcMinus_eq (k : Weights) (z : L2) :
    ⟪srcMinus hτ F hη hηc he3 Lφ Ld r V G k, z⟫_ℂ =
        ∫ x, pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z))
          (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights))
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights)) x
            (unitE m)) x ∧
      Integrable (pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (Φ (opA hτ F z)) (fun m => DΦ (unitE m) (opA hτ F z))
          (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights))
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights)) x
            (unitE m))) volume := by
  rw [inner_srcMinus]
  have h := formRSrc_eq_integral_pertPair (habZeta τ F.neg) r V G (conjMap Lφ)
    (fun m => conjMap (Ld m)) _ _ (b := habConjDot τ F (opA hτ F z))
    (u' := Φ (opA hτ F z)) (du' := fun m => DΦ (unitE m) (opA hτ F z))
    (coeFn_extOp_eq (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3 (star k))
    (fun m => coeFn_extDOp_eq (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg
      he3 (unitE m) (star k)) ?_ ?_ (hηr_conj r V G hηr)
  · rw [habZeta_neg_fun] at h ⊢
    refine ⟨h.1.trans ?_, h.2.congr (Filter.Eventually.of_forall fun x => by
      simp only [pertPair_swap])⟩
    simp only [pertPair_swap]
  · rw [conjMap_habConjDot]
    filter_upwards [Lp.coeFn_star (Lφ (opA hτ F z)), hLφ (opA hτ F z)] with x h1 h2
    rw [h1, Pi.star_apply, h2, Complex.star_def, map_mul]
  · intro m
    rw [conjMap_habConjDot]
    filter_upwards [Lp.coeFn_star (Ld m (opA hτ F z)), hLd m (opA hτ F z)] with x h1 h2
    rw [h1, Pi.star_apply, h2, Complex.star_def, map_mul]

include hηr in
/-- **The free term**: `⟪k, Q g⟫ = ∫ pert(φ_g, φ'_{conj k})`. -/
theorem inner_freeQ_eq (k g : Weights) :
    ⟪k, freeQ (τ := τ) F hη hηc he3 r V G g⟫_ℂ =
        ∫ x, pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m))
          (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights))
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights)) x
            (unitE m)) x ∧
      Integrable (pertPair (habZeta τ F) (fun x => r x) (fun x => V x) (fun m x => G m x)
          (planeFun (circleFreq τ F e3) circleMeasure g)
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m))
          (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights))
          (fun m x => fderiv ℝ (planeFun (circleFreq τ F.neg e3) circleMeasure ⇑(star k : Weights)) x
            (unitE m))) volume := by
  rw [inner_freeQ]
  refine formRSrc_eq_integral_pertPair _ r V G _ _ _ _ (coeFn_extOp_eq hη hηc τ F e3 g)
    (fun m => coeFn_extDOp_eq hη hηc τ F he3 (unitE m) g) ?_ ?_ hηr
  · change ⇑(star (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg e3
      (star k)) : L2) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_star (extOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc)
      τ F.neg e3 (star k)), coeFn_extOp_eq (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc)
      τ F.neg e3 (star k)] with x h1 h2
    rw [h1, Pi.star_apply, h2, Complex.star_def, map_mul, Complex.conj_conj]
  · intro m
    change ⇑(star (extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc) τ F.neg he3
      (unitE m) (star k)) : L2) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_star (extDOp (continuous_conj_cut hη) (hasCompactSupport_conj_cut hηc)
      τ F.neg he3 (unitE m) (star k)), coeFn_extDOp_eq (continuous_conj_cut hη)
      (hasCompactSupport_conj_cut hηc) τ F.neg he3 (unitE m) (star k)] with x h1 h2
    rw [h1, Pi.star_apply, h2, Complex.star_def, map_mul, Complex.conj_conj]

end Terms

end MathlibExt.Analysis.Scattering.W12PairingOps3D
