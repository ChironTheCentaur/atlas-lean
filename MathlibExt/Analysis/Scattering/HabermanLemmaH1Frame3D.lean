/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Symbol3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# The cut-off Cauchy operator on one frame: Fourier symbol and Plancherel (Lemma h1, frame part)

For a frame `ζ₀` and `g : ℝ³ → ℂ` let `Φ_κ g(x) = ∫_ℂ κ(w) g(x - planeMap ζ₀ w) dw`
(`κ = kapC`, the cut-off Cauchy kernel). For continuous integrable `g`:

* `fourier_phiK`: `𝓕(Φ_κ g)(ξ) = κ̂(projC ζ₀ ξ) · 𝓕 g(ξ)`;
* `lintegral_phiK_sq`: if `g` is also bounded, `∫ |Φ_κ g|² = ∫ |κ̂(projC ζ₀ ξ)|² |𝓕 g(ξ)|²`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The cut-off Cauchy operator in the plane of `ζ₀`. -/
def phiK (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) : ℂ :=
  ∫ w : ℂ, kapC w * g (x - planeMap ζ0 w)

theorem measurable_kapC : Measurable kapC :=
  contDiff_chiC.continuous.measurable.mul measurable_inv

theorem inner_planeMap (ζ0 : Fin 3 → ℂ) (w : ℂ) (ξ : R3) :
    inner ℝ (planeMap ζ0 w) ξ = inner ℝ w (projC ζ0 ξ) := by
  rw [planeMap_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp [projC, Complex.inner, real_inner_comm]; ring

variable {ζ0 : Fin 3 → ℂ} {g : R3 → ℂ}

theorem integrable_phiK_prod (hg : Continuous g) (hgi : Integrable g) :
    Integrable (fun p : ℂ × R3 => kapC p.1 * g (p.2 - planeMap ζ0 p.1)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × R3 => kapC p.1 * g (p.2 - planeMap ζ0 p.1))
      (volume.prod volume) :=
    ((measurable_kapC.comp measurable_fst).mul (hg.comp (continuous_snd.sub
      ((planeL ζ0).continuous.comp continuous_fst))).measurable).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
  · simpa using (hgi.comp_sub_right (planeMap ζ0 w)).const_mul (kapC w)
  · have : (fun w : ℂ => ∫ x, ‖kapC (w, x).1 * g ((w, x).2 - planeMap ζ0 (w, x).1)‖) =
        fun w => ‖kapC w‖ * ∫ x, ‖g x‖ := by
      funext w
      simp only [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖g x‖)]
    rw [this]
    exact integrable_kapC.norm.mul_const _

theorem integrable_phiK (hg : Continuous g) (hgi : Integrable g) :
    Integrable (phiK ζ0 g) volume :=
  (integrable_phiK_prod hg hgi).integral_prod_right

theorem norm_phiK_le {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : R3) :
    ‖phiK ζ0 g x‖ ≤ M * kapK0 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  calc ‖phiK ζ0 g x‖ ≤ ∫ w, ‖kapC w * g (x - planeMap ζ0 w)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, M * ‖kapC w‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_kapC.norm.const_mul M) (Filter.Eventually.of_forall fun w => ?_)
        simp only [norm_mul]; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    _ = M * kapK0 := by rw [integral_const_mul, kapK0]

theorem memLp_two_of_integrable_bdd' {c : R3 → ℂ} (hc : Integrable c) {K : ℝ}
    (hK : ∀ x, ‖c x‖ ≤ K) : MemLp c 2 := by
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (hc.norm.const_mul K).mono' (hc.aestronglyMeasurable.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have h0 := norm_nonneg (c x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hK x) h0

/-- **Fourier symbol of the cut-off Cauchy operator**. -/
theorem fourier_phiK (hg : Continuous g) (hgi : Integrable g) (ξ : R3) :
    𝓕 (phiK ζ0 g) ξ = 𝓕 kapC (projC ζ0 ξ) * 𝓕 g ξ := by
  have hP := integrable_phiK_prod (ζ0 := ζ0) hg hgi
  have hP' : Integrable (Function.uncurry fun (x : R3) (w : ℂ) =>
      ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (kapC w * g (x - planeMap ζ0 w))) (volume.prod volume) := by
    refine (hP.swap.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun a : R3 × ℂ => ((𝐞 (-inner ℝ a.1 ξ) : Circle) : ℂ)))
        ((measurable_kapC.comp measurable_snd).mul (hg.comp
        (continuous_fst.sub ((planeL ζ0).continuous.comp continuous_snd))).measurable).aestronglyMeasurable
    · rcases p with ⟨x, w⟩
      rw [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul]; rfl
  have hL : 𝓕 (phiK ζ0 g) ξ =
      ∫ w : ℂ, ∫ x : R3, ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (kapC w * g (x - planeMap ζ0 w)) := by
    rw [fourier_eq, ← integral_integral_swap hP']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul, phiK]
    exact (integral_const_mul _ _).symm
  have hG : 𝓕 g ξ = ∫ y : R3, ((𝐞 (-inner ℝ y ξ) : Circle) : ℂ) * g y := by
    rw [fourier_eq]; simp only [Circle.smul_def, smul_eq_mul]
  have hR : 𝓕 kapC (projC ζ0 ξ) * 𝓕 g ξ =
      ∫ w : ℂ, ((𝐞 (-inner ℝ w (projC ζ0 ξ)) : Circle) : ℂ) * kapC w * 𝓕 g ξ := by
    rw [fourier_eq, ← integral_mul_const]; simp only [Circle.smul_def, smul_eq_mul]
  rw [hL, hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have htr : ∫ x, ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) * (kapC w * g (x - planeMap ζ0 w)) =
      ∫ y, ((𝐞 (-inner ℝ (y + planeMap ζ0 w) ξ) : Circle) : ℂ) * (kapC w * g y) := by
    rw [← integral_add_right_eq_self _ (planeMap ζ0 w)]; simp
  simp only
  rw [htr, hG, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, inner_planeMap, Circle.coe_mul]
  ring

theorem lintegral_enorm_sq_eq {f : R3 → ℂ} (hf : MemLp f 2) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
    (Filter.Eventually.of_forall fun _ => by positivity)]
  congr 1; funext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Plancherel on one frame**: `∫ |Φ_κ g|² = ∫ |κ̂(projC ζ₀ ξ)|² |𝓕 g(ξ)|²`. -/
theorem lintegral_phiK_sq (hg : Continuous g) (hgi : Integrable g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) :
    ∫⁻ x, ‖phiK ζ0 g x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 kapC (projC ζ0 ξ)‖ₑ ^ 2 * ‖𝓕 g ξ‖ₑ ^ 2 := by
  have h1 := integrable_phiK (ζ0 := ζ0) hg hgi
  have h2 : MemLp (phiK ζ0 g) 2 := memLp_two_of_integrable_bdd' h1 (norm_phiK_le hM)
  rw [lintegral_enorm_sq_eq h2, ← integral_norm_sq_fourier_eq h1 h2,
    ← lintegral_enorm_sq_eq (memLp_two_fourier h1 h2)]
  congr 1; funext ξ
  rw [fourier_phiK hg hgi, eNorm_mul, mul_pow]

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
