/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D

/-!
# Piece (d) of d5c, the frequency `r` of `jKer` (`DJKerStmt`)

For the amplitude `g = χ e^{−iΦ_U}` and the kernel `jKer r U = e^{−2πi⟨x, r U e₃⟩}`,

  `wMassF (habV U) σ' (∂ₗ(jKer · g)) ≤ wMassF (habV U) σ' (∂ₗ g) + 2πr · wMassF (habV U) σ' g`
  (`djKer_holds`).

Proof: `g` is smooth with compact support (`contDiff_habPhase`), so
`∂ₗ(jKer g) = jKer ∂ₗg + cₗ jKer g` with `|cₗ| = 2πr|(Ue₃)ₗ| ≤ 2πr`; `𝓕(jKer h)(ξ) = 𝓕h(ξ + rUe₃)`
and the weight `wtF (habV U)` only sees `⟨U e₁, ξ⟩`, `⟨U e₂, ξ⟩`, which the shift along `U e₃`
leaves alone, so `wMassF (jKer h) = wMassF h` (`wMassF_jKer_mul`); Minkowski for `wMassF`
(`wMassF_add_le`) and `wMassF (c h) = |c| wMassF h` (`wMassF_const_mul`).

`DJKerStmt` and `ampE` are the definitions of `a2/d5c/D_FREEZE.lean` (sha 2ffe01c5), verbatim.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal ContDiff SchwartzMap FourierTransform

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D

open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The phase factor of the amplitude, `e^{−iΦ_U}` with
`Φ_U = cauchyPhase (rotFrameZ U) (gsOne ψ N U P)`. -/
def ampE (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)

/-- **(d), the frequency `r` of `jKer`.** Pointwise in the frame: `jKer r U` only shifts frequencies
along `U e₃` (normal to the plane of `habV U`), so it costs `2πr`
times the undifferentiated mass. -/
def DJKerStmt (ψ χ : 𝓢(R3, ℂ)) (σ' : ℝ) : Prop :=
  ∀ (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
    ∀ (U : Rot) (r : ℝ), 0 ≤ r → ∀ l : Fin 3,
      wMassF (habV U) σ' (pd l fun x => jKer r U x * (χ x * ampE ψ N U P x)) ≤
        wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
          ENNReal.ofReal (2 * Real.pi * r) *
            wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)

/-! ## `wMassF` facts -/

theorem wtF_nonneg (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (ξ : R3) : 0 ≤ wtF V σ' ξ :=
  Real.rpow_nonneg (by positivity) _

theorem measurable_wtF (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) : Measurable (wtF V σ') := by
  unfold wtF; fun_prop

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

theorem fourier_add_apply {a b : R3 → ℂ} (ha : Integrable a) (hb : Integrable b) (ξ : R3) :
    𝓕 (fun x => a x + b x) ξ = 𝓕 a ξ + 𝓕 b ξ := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 ha)
    ((Real.fourierIntegral_convergent_iff ξ).2 hb)

theorem fourier_const_mul_apply (c : ℂ) (f : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_const_mul]
  congr 1
  funext x
  exact (mul_smul_comm _ _ _).symm

/-- `wMassF` as an `L²` norm of `√w · |𝓕 g|`. -/
theorem wMassF_eq_sqrt (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (g : R3 → ℂ) :
    wMassF V σ' g =
      (∫⁻ ξ, (ENNReal.ofReal √(wtF V σ' ξ) * ‖𝓕 g ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  unfold wMassF
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
    Real.sq_sqrt (wtF_nonneg V σ' ξ)]

/-- **Minkowski** for `wMassF`. -/
theorem wMassF_add_le (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) {a b : R3 → ℂ} (ha : Integrable a)
    (hb : Integrable b) :
    wMassF V σ' (fun x => a x + b x) ≤ wMassF V σ' a + wMassF V σ' b := by
  set s : R3 → ℝ≥0∞ := fun ξ => ENNReal.ofReal √(wtF V σ' ξ)
  have hs : Measurable s := ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (measurable_wtF V σ'))
  have hfa : AEMeasurable (fun ξ => s ξ * ‖𝓕 a ξ‖ₑ) volume :=
    (hs.mul (continuous_fourier_of_integrable ha).measurable.eNorm).aemeasurable
  have hfb : AEMeasurable (fun ξ => s ξ * ‖𝓕 b ξ‖ₑ) volume :=
    (hs.mul (continuous_fourier_of_integrable hb).measurable.eNorm).aemeasurable
  rw [wMassF_eq_sqrt, wMassF_eq_sqrt, wMassF_eq_sqrt]
  calc (∫⁻ ξ, (s ξ * ‖𝓕 (fun x => a x + b x) ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ξ, ((fun ξ => s ξ * ‖𝓕 a ξ‖ₑ) + fun ξ => s ξ * ‖𝓕 b ξ‖ₑ) ξ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ => ?_) (by norm_num)
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [fourier_add_apply ha hb, Pi.add_apply, ← mul_add]
        exact mul_le_mul' le_rfl (eNorm_add_le _ _)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le hfa hfb (by norm_num)

theorem wMassF_const_mul (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (c : ℂ) (f : R3 → ℂ) :
    wMassF V σ' (fun x => c * f x) = ‖c‖ₑ * wMassF V σ' f := by
  unfold wMassF
  have e : ∀ ξ, ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 (fun x => c * f x) ξ‖ₑ ^ (2 : ℝ) =
      ‖c‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 f ξ‖ₑ ^ (2 : ℝ)) := fun ξ => by
    rw [fourier_const_mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-! ## The shift by `jKer` -/

/-- `𝓕(jKer h)(ξ) = 𝓕h(ξ + r U e₃)`. -/
theorem fourier_jKer_mul (r : ℝ) (U : Rot) (h : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => jKer r U x * h x) ξ = 𝓕 h (ξ + r • rotU U (bv 2)) := by
  simp only [Real.fourier_eq', jKer, smul_eq_mul]
  congr 1
  funext v
  rw [← mul_assoc, ← Complex.exp_add, inner_add_right]
  congr 2
  push_cast
  ring

theorem inner_habV_shift0 (U : Rot) (r : ℝ) :
    inner ℝ (habV U (HabermanMixedNorm3D.ev 0)) (r • rotU U (bv 2)) = 0 := by
  rw [inner_smul_right]
  simp only [habV, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map, reflE2_ev0]
  simp [HabermanMixedNorm3D.ev, bv, EuclideanSpace.inner_single_left]

theorem inner_habV_shift1 (U : Rot) (r : ℝ) :
    inner ℝ (habV U (HabermanMixedNorm3D.ev 1)) (r • rotU U (bv 2)) = 0 := by
  rw [inner_smul_right]
  simp only [habV, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map, reflE2_ev1,
    inner_neg_left]
  simp [HabermanMixedNorm3D.ev, bv, EuclideanSpace.inner_single_left]

theorem wtF_habV_shift (U : Rot) (σ' r : ℝ) (ξ : R3) :
    wtF (habV U) σ' (ξ + r • rotU U (bv 2)) = wtF (habV U) σ' ξ := by
  unfold wtF
  rw [inner_add_right, inner_add_right, inner_habV_shift0, inner_habV_shift1, add_zero, add_zero]

/-- `jKer r U` does not change the plane mass of the frame `habV U`. -/
theorem wMassF_jKer_mul (U : Rot) (σ' r : ℝ) (h : R3 → ℂ) :
    wMassF (habV U) σ' (fun x => jKer r U x * h x) = wMassF (habV U) σ' h := by
  unfold wMassF
  congr 1
  simp_rw [fourier_jKer_mul]
  rw [← lintegral_add_right_eq_self
    (fun ξ => ENNReal.ofReal (wtF (habV U) σ' ξ) * ‖𝓕 h ξ‖ₑ ^ (2 : ℝ)) (r • rotU U (bv 2))]
  refine lintegral_congr fun ξ => ?_
  rw [wtF_habV_shift]

/-! ## The derivative of `jKer` -/

/-- `cₗ = −2πi⟨eₗ, rUe₃⟩`. -/
def jCoef (r : ℝ) (U : Rot) (l : Fin 3) : ℂ :=
  ((-2 * Real.pi * inner ℝ (EuclideanSpace.single l 1 : R3) (r • rotU U (bv 2)) : ℝ) : ℂ) *
    Complex.I

theorem hasFDerivAt_jKer (r : ℝ) (U : Rot) (x : R3) :
    HasFDerivAt (jKer r U) (jKer r U x • (Complex.I •
      (Complex.ofRealCLM.comp ((-2 * Real.pi) • innerSL ℝ (r • rotU U (bv 2)))))) x := by
  set k : R3 := r • rotU U (bv 2)
  have h1 : HasFDerivAt (fun y : R3 => ((-2 * Real.pi) • innerSL ℝ k) y)
      ((-2 * Real.pi) • innerSL ℝ k) x := ContinuousLinearMap.hasFDerivAt _
  have h2 := (Complex.ofRealCLM.hasFDerivAt (x := ((-2 * Real.pi) • innerSL ℝ k) x)).comp x h1
  have h3 := h2.mul_const Complex.I
  have h4 := h3.cexp
  have e : (fun y => Complex.exp ((Complex.ofRealCLM ∘ fun y : R3 =>
      ((-2 * Real.pi) • innerSL ℝ k) y) y * Complex.I)) = jKer r U := by
    funext y
    simp only [jKer, Function.comp_apply, Complex.ofRealCLM_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    congr 2
    push_cast
    rw [real_inner_comm]
  rw [e] at h4
  convert h4 using 2
  exact (congrFun e x).symm

theorem pd_jKer (r : ℝ) (U : Rot) (l : Fin 3) (x : R3) :
    pd l (jKer r U) x = jCoef r U l * jKer r U x := by
  rw [pd, (hasFDerivAt_jKer r U x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, jCoef]
  push_cast
  rw [real_inner_comm _ (EuclideanSpace.single l 1)]
  ring

theorem norm_jCoef_le {r : ℝ} (hr : 0 ≤ r) (U : Rot) (l : Fin 3) :
    ‖jCoef r U l‖ ≤ 2 * Real.pi * r := by
  have hk : ‖r • rotU U (bv 2)‖ = r := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_bv, mul_one, Real.norm_of_nonneg hr]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single l (1 : ℝ) : R3) (r • rotU U (bv 2))
  rw [hk, show ‖(EuclideanSpace.single l (1 : ℝ) : R3)‖ = 1 by simp, one_mul] at hi
  rw [jCoef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  have := Real.pi_pos
  nlinarith

/-! ## (d), the `jKer` half -/

/-- **(d), the frequency `r` of `jKer`** (`DJKerStmt` of `a2/d5c/D_FREEZE.lean`). -/
theorem djKer_holds (ψ χ : 𝓢(R3, ℂ)) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1)
    (hχ : HasCompactSupport (χ : R3 → ℂ)) (σ' : ℝ) : DJKerStmt ψ χ σ' := by
  intro N hN P hA U r hr l
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  set g : R3 → ℂ := fun x => χ x * ampE ψ N U P x with hg_def
  have hgs : ContDiff ℝ ∞ g := (χ.smooth ⊤).mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (contDiff_habPhase (ψ.smooth ⊤) hψc (by linarith) U hA)))
  have hgc : HasCompactSupport g := hχ.mul_right
  have hgi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hpgi : Integrable (pd l g) :=
    (contDiff_pd_inf hgs l).continuous.integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) _)
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x => hgs.differentiable (by simp) x
  have hprod : (pd l fun x => jKer r U x * g x) =
      fun x => jKer r U x * pd l g x + jCoef r U l * (jKer r U x * g x) := by
    funext x
    have hj := pd_jKer r U l x
    simp only [pd] at hj ⊢
    rw [fderiv_fun_mul (hasFDerivAt_jKer r U x).differentiableAt (hgd x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hj]
    ring
  have hbdd : ∀ {f : R3 → ℂ}, Integrable f → Integrable (fun x => jKer r U x * f x) :=
    fun hf => hf.bdd_mul (continuous_jKer r U).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_jKer r U x).le)
  rw [hprod]
  calc wMassF (habV U) σ' (fun x => jKer r U x * pd l g x + jCoef r U l * (jKer r U x * g x))
      ≤ wMassF (habV U) σ' (fun x => jKer r U x * pd l g x) +
          wMassF (habV U) σ' (fun x => jCoef r U l * (jKer r U x * g x)) :=
        wMassF_add_le _ _ (hbdd hpgi) ((hbdd hgi).const_mul _)
    _ = wMassF (habV U) σ' (pd l g) + ‖jCoef r U l‖ₑ * wMassF (habV U) σ' g := by
        rw [wMassF_jKer_mul, wMassF_const_mul, wMassF_jKer_mul]
    _ ≤ _ := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_jCoef_le hr U l)

end MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D
