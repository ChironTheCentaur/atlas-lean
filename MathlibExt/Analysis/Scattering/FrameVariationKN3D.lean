/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Variable symbols with Sobolev regularity in `Z` are `L²`-bounded (E_frame, route (ii-a))

For a symbol `b(Z, ν)` that is compactly supported in `Z` (a box cut-off) the operator

  `Op(b) u (Z) = ∫ e^{2πi⟨ν, Z⟩} b(Z, ν) 𝓕u(ν) dν`

is bounded on `L²` as soon as `b(·, ν)` has two `Z`-derivatives in `L²`, uniformly in `ν`:

  `‖Op(b) u‖²_{L²} ≤ (W / R³) · B² · ‖u‖²_{L²}`,  `W = ∫ (1 + |η|²)⁻² dη`,
  `B² = sup_ν ∫ (1 + R²|η|²)² |𝓕_Z b(η, ν)|² dη`,

where `R` is the support radius in `Z`. The weight is scaled by `R` so that the constant is
scale invariant: for `b(Z, ν) = β(Z/R, ν)`, `B² ~ R³` and `W/R³ · B²` does not depend on `R`.

This is the Kohn–Nirenberg argument with a Fourier *transform* in `Z` instead of a Fourier
series on a periodised box (the box cut-off makes `b` compactly supported in `Z`, so no torus is
needed): write `b(Z, ν) = ∫ e^{2πi⟨η, Z⟩} b̂(η, ν) dη`, so that `Op(b) u = ∫ e^{2πi⟨η,·⟩} g_η dη`
with `g_η = 𝓕⁻(b̂(η, ·) 𝓕u)`; weighted Cauchy–Schwarz in `η`, then Plancherel for each `g_η`.

## Main results

* `knOp`, `KNSymbol`: the operator and the hypotheses on the symbol (continuity, support in
  `‖Z‖ ≤ R`, the bound `|b| ≤ M`, and the Fourier-side Sobolev bound `B`).
* `knOp_lintegral_le`: the `L²` bound above, as a lower Lebesgue integral.
* `integrable_knWeight`: `W < ∞` in dimension `3`.
* `integral_knWeightS`: the scaled constant is `W / |R|³`.

The `H¹` bound (rung 4f's `(C/R + C x_j R)` shape for `E_frame`) applies this to the
derivative symbols `∂_{Z_k} b` and `2πi ν_k b` (`knOp_h1` below).

No mathematical novelty is claimed. Kohn–Nirenberg (Comm. Pure Appl. Math. 18 (1965)); the
use here follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal. Math. 136 (2018)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrameVariationKN3D

open MeasureTheory Filter Complex Real
open scoped FourierTransform ENNReal SchwartzMap RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The weight `(1 + |η|²)²`. -/
def knW (η : E3) : ℝ := (1 + ‖η‖ ^ 2) ^ 2

/-- The constant `W = ∫ (1 + |η|²)⁻² dη`. -/
def knWConst : ℝ := ∫ η : E3, (knW η)⁻¹

theorem knW_pos (η : E3) : 0 < knW η := by unfold knW; positivity

theorem knW_inv_le (η : E3) : (knW η)⁻¹ ≤ 4 * (1 + ‖η‖) ^ (-(4 : ℝ)) := by
  have h1 : 0 < 1 + ‖η‖ := by positivity
  have h2 : (1 + ‖η‖) ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) := by nlinarith [sq_nonneg (‖η‖ - 1)]
  rw [Real.rpow_neg h1.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (1 + ‖η‖) ^ 4 ≤ 4 * knW η := by
    unfold knW
    calc (1 + ‖η‖) ^ 4 = ((1 + ‖η‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖η‖ ^ 2)) ^ 2 := by gcongr
      _ = 4 * (1 + ‖η‖ ^ 2) ^ 2 := by ring
  rw [inv_le_iff_one_le_mul₀ (knW_pos η)]
  have h4 : 0 < (1 + ‖η‖) ^ 4 := by positivity
  calc (1 : ℝ) = (1 + ‖η‖) ^ 4 * ((1 + ‖η‖) ^ 4)⁻¹ := by field_simp
    _ ≤ 4 * knW η * ((1 + ‖η‖) ^ 4)⁻¹ := by gcongr
    _ = ((4 : ℕ) : ℝ) * ((1 + ‖η‖) ^ 4)⁻¹ * knW η := by push_cast; ring

/-- **`W < ∞`**: `(1 + |η|²)⁻²` is integrable on `ℝ³`. -/
theorem integrable_knWeight : Integrable (fun η : E3 => (knW η)⁻¹) := by
  have h : Integrable (fun η : E3 => 4 * (1 + ‖η‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm (E := E3) (by simp; norm_num)).const_mul 4
  refine h.mono' (by unfold knW; fun_prop) (ae_of_all _ fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (knW_pos η))]
  exact knW_inv_le η

theorem knWConst_nonneg : 0 ≤ knWConst :=
  integral_nonneg fun η => (inv_pos.2 (knW_pos η)).le

theorem lintegral_knWeight :
    ∫⁻ η : E3, ENNReal.ofReal (knW η)⁻¹ = ENNReal.ofReal knWConst :=
  (ofReal_integral_eq_lintegral_ofReal integrable_knWeight
    (ae_of_all _ fun η => (inv_pos.2 (knW_pos η)).le)).symm

/-- The weight scaled by `L`: `(1 + L²|η|²)²`. -/
def knWs (L : ℝ) (η : E3) : ℝ := knW (L • η)

/-- `W / |L|³ = ∫ (1 + L²|η|²)⁻² dη` (see `integral_knWeightS`). -/
def knWConstS (L : ℝ) : ℝ := knWConst / |L| ^ 3

theorem knWs_pos (L : ℝ) (η : E3) : 0 < knWs L η := knW_pos _

theorem knWConstS_nonneg (L : ℝ) : 0 ≤ knWConstS L :=
  div_nonneg knWConst_nonneg (by positivity)

theorem integrable_knWeightS {L : ℝ} (hL : L ≠ 0) : Integrable (fun η : E3 => (knWs L η)⁻¹) :=
  integrable_knWeight.comp_smul hL

theorem integral_knWeightS (L : ℝ) : ∫ η : E3, (knWs L η)⁻¹ = knWConstS L := by
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure E3)
    (fun η : E3 => (knW η)⁻¹) L
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  simp only [knWs, knWConstS, h, knWConst]
  rw [abs_inv, abs_pow]
  ring

theorem lintegral_knWeightS {L : ℝ} (hL : L ≠ 0) :
    ∫⁻ η : E3, ENNReal.ofReal (knWs L η)⁻¹ = ENNReal.ofReal (knWConstS L) := by
  rw [← integral_knWeightS L]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_knWeightS hL)
    (ae_of_all _ fun η => (inv_pos.2 (knWs_pos L η)).le)).symm

/-- **Weighted Cauchy–Schwarz**, lower-integral form:
`(∫ |f|)² ≤ (W/|L|³) · ∫ (1 + L²|η|²)² |f|²`. -/
theorem lintegral_enorm_sq_le {L : ℝ} (hL : L ≠ 0) (f : E3 → ℂ) (hf : AEMeasurable f) :
    (∫⁻ η, ‖f η‖ₑ) ^ 2 ≤
      ENNReal.ofReal (knWConstS L) * ∫⁻ η, ENNReal.ofReal (knWs L η) * ‖f η‖ₑ ^ 2 := by
  have hsplit : ∀ η, ‖f η‖ₑ =
      ENNReal.ofReal (√(knWs L η))⁻¹ * (ENNReal.ofReal (√(knWs L η)) * ‖f η‖ₑ) := by
    intro η
    have hs : 0 < √(knWs L η) := Real.sqrt_pos.2 (knWs_pos L η)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hs).le, inv_mul_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul]
  have hA : AEMeasurable (fun η : E3 => ENNReal.ofReal (√(knWs L η))⁻¹) := by
    unfold knWs knW; fun_prop
  have hB : AEMeasurable (fun η : E3 => ENNReal.ofReal (√(knWs L η)) * ‖f η‖ₑ) := by
    have : AEMeasurable (fun η : E3 => ENNReal.ofReal (√(knWs L η))) := by unfold knWs knW; fun_prop
    exact this.mul hf.eNorm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hA hB
  simp only [Pi.mul_apply] at hH
  simp_rw [← hsplit] at hH
  have e1 : ∀ η, (ENNReal.ofReal (√(knWs L η))⁻¹) ^ (2 : ℝ) = ENNReal.ofReal (knWs L η)⁻¹ := by
    intro η
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (by norm_num),
      Real.inv_rpow (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt (knWs_pos L η).le]
  have e2 : ∀ η, (ENNReal.ofReal (√(knWs L η)) * ‖f η‖ₑ) ^ (2 : ℝ) =
      ENNReal.ofReal (knWs L η) * ‖f η‖ₑ ^ 2 := by
    intro η
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ENNReal.rpow_natCast,
      Real.sq_sqrt (knWs_pos L η).le]
  simp_rw [e1, e2, lintegral_knWeightS hL] at hH
  calc (∫⁻ η, ‖f η‖ₑ) ^ 2
      ≤ ((ENNReal.ofReal (knWConstS L)) ^ (1 / 2 : ℝ) *
          (∫⁻ η, ENNReal.ofReal (knWs L η) * ‖f η‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ENNReal.ofReal (knWConstS L) * ∫⁻ η, ENNReal.ofReal (knWs L η) * ‖f η‖ₑ ^ 2 := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-! ## The operator and the hypotheses on the symbol -/

/-- The variable-symbol operator `Op(b) u (Z) = 𝓕⁻(b(Z, ·) 𝓕u)(Z)`. -/
def knOp (b : E3 → E3 → ℂ) (u : E3 → ℂ) (Z : E3) : ℂ := 𝓕⁻ (fun ν => b Z ν * 𝓕 u ν) Z

/-- The Fourier transform of the symbol in `Z`, `b̂(η, ν) = 𝓕_Z b(·, ν)(η)`. -/
def bhat (b : E3 → E3 → ℂ) (η ν : E3) : ℂ := 𝓕 (fun Z => b Z ν) η

/-- Hypotheses on the symbol: jointly continuous, supported in `‖Z‖ ≤ R` (`R > 0`), bounded by
`M`, and `∫ (1 + R²|η|²)² |b̂(η, ν)|² dη ≤ B²` for every `ν`. The weight is scaled by the box size
`R`, so that `B` is scale invariant (`B ~ ‖b‖_{L^∞} · R^{3/2}` for `b(Z) = β(Z/R)`, and the
constant `W/R³` of the estimate cancels the `R³`). -/
structure KNSymbol (b : E3 → E3 → ℂ) (R M B : ℝ) : Prop where
  pos : 0 < R
  cont : Continuous (Function.uncurry b)
  supp : ∀ Z ν, R < ‖Z‖ → b Z ν = 0
  bound : ∀ Z ν, ‖b Z ν‖ ≤ M
  sob : ∀ ν, ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖bhat b η ν‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2)

namespace KNSymbol

variable {b : E3 → E3 → ℂ} {R M B : ℝ}

theorem continuous_slice (h : KNSymbol b R M B) (ν : E3) : Continuous (fun Z => b Z ν) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

theorem eq_indicator (h : KNSymbol b R M B) (ν : E3) :
    (fun Z => b Z ν) = (Metric.closedBall (0 : E3) R).indicator (fun Z => b Z ν) := by
  funext Z
  by_cases hZ : Z ∈ Metric.closedBall (0 : E3) R
  · rw [Set.indicator_of_mem hZ]
  · rw [Set.indicator_of_notMem hZ]
    exact h.supp Z ν (by simpa [Metric.mem_closedBall, dist_zero_right] using hZ)

theorem hasCompactSupport_slice (h : KNSymbol b R M B) (ν : E3) :
    HasCompactSupport (fun Z => b Z ν) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) ?_
  intro Z hZ
  by_contra hn
  exact hZ (h.supp Z ν (by simpa [Metric.mem_closedBall, dist_zero_right] using hn))

theorem integrable_slice (h : KNSymbol b R M B) (ν : E3) : Integrable (fun Z => b Z ν) :=
  (h.continuous_slice ν).integrable_of_hasCompactSupport (h.hasCompactSupport_slice ν)

/-- The bound on `b̂`: `|b̂(η, ν)| ≤ M · |B_R|`. -/
def Mb (R M : ℝ) : ℝ := M * volume.real (Metric.closedBall (0 : E3) R)

theorem norm_bhat_le (h : KNSymbol b R M B) (η ν : E3) : ‖bhat b η ν‖ ≤ Mb R M := by
  refine (norm_fourier_le_integral_norm _ η).trans ?_
  have hz : ∀ Z ∉ Metric.closedBall (0 : E3) R, ‖b Z ν‖ = 0 := fun Z hZ => by
    rw [h.supp Z ν (by simpa [Metric.mem_closedBall, dist_zero_right] using hZ), norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc ∫ Z in Metric.closedBall (0 : E3) R, ‖b Z ν‖
      ≤ ∫ _ in Metric.closedBall (0 : E3) R, M := by
        refine setIntegral_mono_on ?_ (integrableOn_const measure_closedBall_lt_top.ne)
          measurableSet_closedBall fun Z _ => h.bound Z ν
        exact (h.continuous_slice ν).norm.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
    _ = Mb R M := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl

theorem continuous_bhat (h : KNSymbol b R M B) :
    Continuous (fun p : E3 × E3 => bhat b p.1 p.2) := by
  have e : (fun p : E3 × E3 => bhat b p.1 p.2) = fun p =>
      ∫ Z in Metric.closedBall (0 : E3) R, 𝐞 (-⟪Z, p.1⟫) • b Z p.2 := by
    funext p
    simp only [bhat, fourier_eq]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun Z hZ => ?_).symm
    rw [h.supp Z p.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hZ), smul_zero]
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_closedBall _ _)
  have h1 : Continuous (fun q : (E3 × E3) × E3 => 𝐞 (-⟪q.2, q.1.1⟫)) :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have h2 : Continuous (fun q : (E3 × E3) × E3 => b q.2 q.1.2) :=
    h.cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact h1.smul h2

/-- **Fourier inversion in `Z`**: `b(Z, ν) = 𝓕⁻(b̂(·, ν))(Z)`, once `b̂(·, ν)` is integrable. -/
theorem inversion (h : KNSymbol b R M B) (ν : E3) (hint : Integrable (fun η => bhat b η ν))
    (Z : E3) : b Z ν = 𝓕⁻ (fun η => bhat b η ν) Z := by
  have := (h.continuous_slice ν).fourierInv_fourier_eq (h.integrable_slice ν) hint
  exact (congrFun this Z).symm

/-- `b̂(·, ν)` is integrable: Cauchy–Schwarz against the Sobolev bound. -/
theorem lintegral_bhat_le (h : KNSymbol b R M B) (ν : E3) :
    (∫⁻ η, ‖bhat b η ν‖ₑ) ^ 2 ≤ ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B ^ 2) := by
  have hm : AEMeasurable (fun η => bhat b η ν) :=
    (h.continuous_bhat.comp (continuous_id.prodMk continuous_const)).aemeasurable
  exact (lintegral_enorm_sq_le h.pos.ne' _ hm).trans (mul_le_mul_right (h.sob ν) _)

theorem integrable_bhat (h : KNSymbol b R M B) (ν : E3) : Integrable (fun η => bhat b η ν) := by
  refine ⟨(h.continuous_bhat.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
    ?_⟩
  have h1 := h.lintegral_bhat_le ν
  have h2 : ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B ^ 2) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h3 : (∫⁻ η, ‖bhat b η ν‖ₑ) ^ 2 < ⊤ := h1.trans_lt h2
  have h4 : (∫⁻ η, ‖bhat b η ν‖ₑ) ≠ ⊤ := fun ht => by
    rw [ht, ENNReal.top_pow two_ne_zero] at h3; exact lt_irrefl _ h3
  exact h4.lt_top

end KNSymbol

/-! ## Plancherel in lower-integral form -/

theorem lintegral_sq_of_eLpNorm_eq {f g : E3 → ℂ} (hf : AEStronglyMeasurable f)
    (hg : AEStronglyMeasurable g) (h : eLpNorm f 2 volume = eLpNorm g 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg] at h
  simp only [ENNReal.toReal_ofNat] at h
  have h2 := ENNReal.rpow_left_injective (x := 1 / (2 : ℝ)) (by norm_num) h
  simp only [ENNReal.rpow_two] at h2
  exact h2

/-- **Plancherel**, `∫ |𝓕 f|² = ∫ |f|²`, lower-integral form, for `f ∈ L¹ ∩ L²`. -/
theorem lintegral_fourier_sq {f : E3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 :=
  lintegral_sq_of_eLpNorm_eq (FourierPlancherelL1L2.memLp_two_fourier h1 h2).aestronglyMeasurable
    h2.aestronglyMeasurable
    (FourierPlancherelL1L2.eLpNorm_two_fourier h1 h2)

/-- **Plancherel for `𝓕⁻`**, lower-integral form. -/
theorem lintegral_fourierInv_sq {f : E3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫⁻ x, ‖𝓕⁻ f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simp_rw [fourierInv_eq_fourier_neg]
  rw [lintegral_neg_eq_self (fun x => ‖𝓕 f x‖ₑ ^ 2)]
  exact lintegral_fourier_sq h1 h2

theorem continuous_fourier_of_integrable {u : E3 → ℂ} (hu : Integrable u) : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simpa using (continuous_fst.inner continuous_snd :
      Continuous fun p : E3 × E3 => ⟪p.1, p.2⟫)) hu

/-! ## The main estimate -/

/-- The pieces `g_η = 𝓕⁻(b̂(η, ·) 𝓕u)`. -/
def gPiece (b : E3 → E3 → ℂ) (u : E3 → ℂ) (η Z : E3) : ℂ :=
  𝓕⁻ (fun ν => bhat b η ν * 𝓕 u ν) Z

namespace KNSymbol

variable {b : E3 → E3 → ℂ} {R M B : ℝ} {u : E3 → ℂ}

/-- `∫ |b̂(η, ν)| dη ≤ √(W B²)`. -/
theorem integral_norm_bhat_le (h : KNSymbol b R M B) (ν : E3) :
    ∫ η, ‖bhat b η ν‖ ≤ √(knWConstS R * B ^ 2) := by
  have hm := (h.integrable_bhat ν).1
  rw [integral_norm_eq_lintegral_eNorm hm]
  have h1 := h.lintegral_bhat_le ν
  rw [← ENNReal.ofReal_mul (knWConstS_nonneg R)] at h1
  have hfin : (∫⁻ η, ‖bhat b η ν‖ₑ) ≠ ⊤ := (h.integrable_bhat ν).2.ne
  refine Real.le_sqrt_of_sq_le ?_
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (knWConstS_nonneg R) (sq_nonneg B))]
    at this

theorem continuous_gPiece (h : KNSymbol b R M B) (hu : Integrable u) (hu3 : Integrable (𝓕 u)) :
    Continuous (fun p : E3 × E3 => gPiece b u p.1 p.2) := by
  simp only [gPiece, fourierInv_eq]
  have hF := continuous_fourier_of_integrable hu
  refine continuous_of_dominated (bound := fun ν => Mb R M * ‖𝓕 u ν‖) ?_ ?_ ?_ ?_
  · intro p
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_fourierChar.comp (by fun_prop)).smul
      ((h.continuous_bhat.comp (continuous_const.prodMk continuous_id)).mul hF)
  · intro p
    refine ae_of_all _ fun ν => ?_
    rw [Circle.norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h.norm_bhat_le _ _) (norm_nonneg _)
  · exact hu3.norm.const_mul _
  · refine ae_of_all _ fun ν => ?_
    exact (Real.continuous_fourierChar.comp (by fun_prop)).smul
      ((h.continuous_bhat.comp (continuous_fst.prodMk continuous_const)).mul continuous_const)

theorem continuous_char_inner (Z : E3) : Continuous (fun ν : E3 => 𝐞 ⟪ν, Z⟫) :=
  Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)

/-- **Step A (Fubini)**: `Op(b) u (Z) = ∫ e^{2πi⟨η, Z⟩} g_η(Z) dη`. -/
theorem knOp_eq (h : KNSymbol b R M B) (hu : Integrable u) (hu3 : Integrable (𝓕 u)) (Z : E3) :
    knOp b u Z = ∫ η, 𝐞 ⟪η, Z⟫ • gPiece b u η Z := by
  have hF := continuous_fourier_of_integrable hu
  -- the integrand on the product
  set G : E3 → E3 → ℂ := fun ν η => 𝐞 ⟪ν, Z⟫ • 𝐞 ⟪η, Z⟫ • (bhat b η ν * 𝓕 u ν) with hG
  have hGc : Continuous (Function.uncurry G) := by
    refine ((continuous_char_inner Z).comp continuous_fst).smul
      (((continuous_char_inner Z).comp continuous_snd).smul ?_)
    exact (h.continuous_bhat.comp continuous_swap).mul (hF.comp continuous_fst)
  have hnorm : ∀ ν η, ‖G ν η‖ = ‖bhat b η ν‖ * ‖𝓕 u ν‖ := fun ν η => by
    simp only [hG, Circle.norm_smul, norm_mul]
  have hGint : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (integrable_prod_iff hGc.aestronglyMeasurable).2 ⟨ae_of_all _ fun ν => ?_, ?_⟩
    · refine Integrable.mono' ((h.integrable_bhat ν).norm.mul_const ‖𝓕 u ν‖)
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun η => (hnorm ν η).le)
    · refine Integrable.mono' (hu3.norm.const_mul √(knWConstS R * B ^ 2))
        (hGc.aestronglyMeasurable.norm.integral_prod_right') (ae_of_all _ fun ν => ?_)
      simp only [Function.uncurry_apply_pair, hnorm]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => by positivity),
        integral_mul_const]
      exact mul_le_mul_of_nonneg_right (h.integral_norm_bhat_le ν) (norm_nonneg _)
  -- rewrite the symbol by Fourier inversion
  have hinv : ∀ ν, b Z ν * 𝓕 u ν = ∫ η, 𝐞 ⟪η, Z⟫ • (bhat b η ν * 𝓕 u ν) := fun ν => by
    rw [h.inversion ν (h.integrable_bhat ν) Z, fourierInv_eq, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [Circle.smul_def, smul_eq_mul, mul_assoc]
  have e1 : knOp b u Z = ∫ ν, ∫ η, G ν η := by
    simp only [knOp, fourierInv_eq, hG]
    refine integral_congr_ae (ae_of_all _ fun ν => ?_)
    change 𝐞 ⟪ν, Z⟫ • (b Z ν * 𝓕 u ν) = ∫ η, 𝐞 ⟪ν, Z⟫ • 𝐞 ⟪η, Z⟫ • (bhat b η ν * 𝓕 u ν)
    rw [hinv ν]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
  rw [e1, integral_integral_swap hGint]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [hG, gPiece, fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ν => ?_)
  ring

/-- **Step B (weighted Cauchy–Schwarz in `η`)**, pointwise in `Z`. -/
theorem enorm_knOp_sq_le (h : KNSymbol b R M B) (hu : Integrable u) (hu3 : Integrable (𝓕 u))
    (Z : E3) :
    ‖knOp b u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knWConstS R) * ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖gPiece b u η Z‖ₑ ^ 2 := by
  rw [h.knOp_eq hu hu3 Z]
  have hg : AEMeasurable (fun η => gPiece b u η Z) :=
    ((h.continuous_gPiece hu hu3).comp (continuous_id.prodMk continuous_const)).aemeasurable
  refine le_trans ?_ (lintegral_enorm_sq_le h.pos.ne' _ hg)
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine lintegral_congr fun η => ?_
  exact Circle.eNorm_smul _ _

/-- **Step D (Plancherel for each piece)**. -/
theorem lintegral_gPiece_sq (h : KNSymbol b R M B) (hu : Integrable u) (hu2 : MemLp u 2)
    (hu3 : Integrable (𝓕 u)) (η : E3) :
    ∫⁻ Z, ‖gPiece b u η Z‖ₑ ^ 2 = ∫⁻ ν, ‖bhat b η ν‖ₑ ^ 2 * ‖𝓕 u ν‖ₑ ^ 2 := by
  have hF := continuous_fourier_of_integrable hu
  have hmeas : AEStronglyMeasurable (fun ν => bhat b η ν * 𝓕 u ν) :=
    ((h.continuous_bhat.comp (continuous_const.prodMk continuous_id)).mul hF).aestronglyMeasurable
  have hb : ∀ ν, ‖bhat b η ν * 𝓕 u ν‖ ≤ Mb R M * ‖𝓕 u ν‖ := fun ν => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.norm_bhat_le η ν) (norm_nonneg _)
  have h1 : Integrable (fun ν => bhat b η ν * 𝓕 u ν) :=
    Integrable.mono' (hu3.norm.const_mul _) hmeas (ae_of_all _ hb)
  have h2 : MemLp (fun ν => bhat b η ν * 𝓕 u ν) 2 :=
    (FourierPlancherelL1L2.memLp_two_fourier hu hu2).of_le_mul hmeas (ae_of_all _ hb)
  simp only [gPiece]
  rw [lintegral_fourierInv_sq h1 h2]
  refine lintegral_congr fun ν => ?_
  rw [eNorm_mul, mul_pow]

end KNSymbol

/-- **The Kohn–Nirenberg `L²` bound** (route (ii-a), Fourier transform in `Z`): for a symbol
supported in `‖Z‖ ≤ R` with `sup_ν ∫ (1 + |η|²)² |b̂(η, ν)|² dη ≤ B²`, and `u ∈ L¹ ∩ L²` with
`𝓕u ∈ L¹`,
`∫ |Op(b) u|² ≤ W · B² · ∫ |u|²`, `W = ∫ (1 + |η|²)⁻² dη`. -/
theorem knOp_lintegral_le {b : E3 → E3 → ℂ} {R M B : ℝ} (h : KNSymbol b R M B) {u : E3 → ℂ}
    (hu : Integrable u) (hu2 : MemLp u 2) (hu3 : Integrable (𝓕 u)) :
    ∫⁻ Z, ‖knOp b u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have hF := continuous_fourier_of_integrable hu
  have hgc := h.continuous_gPiece hu hu3
  have hbc := h.continuous_bhat
  -- Step B, integrated
  have hB : ∫⁻ Z, ‖knOp b u Z‖ₑ ^ 2 ≤ ENNReal.ofReal (knWConstS R) *
      ∫⁻ Z, ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖gPiece b u η Z‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun Z => h.enorm_knOp_sq_le hu hu3 Z
  -- Step C, Tonelli in `(Z, η)`
  have hm1 : AEMeasurable (Function.uncurry fun (Z η : E3) =>
      ENNReal.ofReal (knWs R η) * ‖gPiece b u η Z‖ₑ ^ 2) (volume.prod volume) := by
    have hw : Measurable (fun p : E3 × E3 => ENNReal.ofReal (knWs R p.2)) :=
      ENNReal.measurable_ofReal.comp (by unfold knWs knW; fun_prop)
    exact (hw.mul (((hgc.comp continuous_swap).measurable.eNorm).pow_const 2)).aemeasurable
  rw [lintegral_lintegral_swap hm1] at hB
  -- Step D in each `η`
  have hC : ∀ η, ∫⁻ Z, ENNReal.ofReal (knWs R η) * ‖gPiece b u η Z‖ₑ ^ 2 =
      ∫⁻ ν, ENNReal.ofReal (knWs R η) * ‖bhat b η ν‖ₑ ^ 2 * ‖𝓕 u ν‖ₑ ^ 2 := fun η => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.lintegral_gPiece_sq hu hu2 hu3 η,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ν => ?_
    ring
  simp_rw [hC] at hB
  -- Step E, Tonelli in `(η, ν)` and the Sobolev bound
  have hm2 : AEMeasurable (Function.uncurry fun (η ν : E3) =>
      ENNReal.ofReal (knWs R η) * ‖bhat b η ν‖ₑ ^ 2 * ‖𝓕 u ν‖ₑ ^ 2) (volume.prod volume) := by
    have hw : Measurable (fun p : E3 × E3 => ENNReal.ofReal (knWs R p.1)) :=
      ENNReal.measurable_ofReal.comp (by unfold knWs knW; fun_prop)
    exact ((hw.mul (hbc.measurable.eNorm.pow_const 2)).mul
      ((hF.comp continuous_snd).measurable.eNorm.pow_const 2)).aemeasurable
  rw [lintegral_lintegral_swap hm2] at hB
  have hE : ∀ ν, ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖bhat b η ν‖ₑ ^ 2 * ‖𝓕 u ν‖ₑ ^ 2 ≤
      ENNReal.ofReal (B ^ 2) * ‖𝓕 u ν‖ₑ ^ 2 := fun ν => by
    rw [lintegral_mul_const' _ _ (by simp)]
    exact mul_le_mul_left (h.sob ν) _
  calc ∫⁻ Z, ‖knOp b u Z‖ₑ ^ 2
      ≤ ENNReal.ofReal (knWConstS R) * ∫⁻ ν, ENNReal.ofReal (B ^ 2) * ‖𝓕 u ν‖ₑ ^ 2 :=
        hB.trans (mul_le_mul_right (lintegral_mono hE) _)
    _ = ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_fourier_sq hu hu2, mul_assoc]

/-! ## The `H¹` part: derivatives of `Op(b) u` -/

/-- The coordinate direction `e_k`. -/
def eDir (k : Fin 3) : E3 := EuclideanSpace.single k 1

/-- The symbol `2πi ν_k b(Z, ν)` (the derivative falling on `e^{2πi⟨ν, Z⟩}`). -/
def knMulSym (b : E3 → E3 → ℂ) (k : Fin 3) (Z ν : E3) : ℂ :=
  (2 * π * ν k : ℝ) * Complex.I * b Z ν

theorem inner_add_smul_eDir (ν Z : E3) (k : Fin 3) (t : ℝ) :
    ⟪ν, Z + t • eDir k⟫ = ⟪ν, Z⟫ + t * ν k := by
  rw [inner_add_right, inner_smul_right, eDir, EuclideanSpace.inner_single_right]
  simp

/-- The character along a coordinate line. -/
theorem hasDerivAt_char (ν Z : E3) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((𝐞 ⟪ν, Z + s • eDir k⟫ : Circle) : ℂ))
      ((2 * π * ν k : ℝ) * Complex.I * (𝐞 ⟪ν, Z + t • eDir k⟫ : ℂ)) t := by
  simp_rw [inner_add_smul_eDir, Real.fourierChar_apply]
  have hlin : HasDerivAt (fun s : ℝ => ((2 * π * (⟪ν, Z⟫ + s * ν k) : ℝ) : ℂ) * Complex.I)
      (((2 * π * ν k : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * π * (⟪ν, Z⟫ + s * ν k) : ℝ)) (2 * π * ν k) t := by
      have := ((hasDerivAt_id t).mul_const (ν k)).const_add ⟪ν, Z⟫ |>.const_mul (2 * π)
      simpa using this
    exact (h1.ofReal_comp).mul_const Complex.I
  have := hlin.cexp
  convert this using 1
  ring

namespace KNSymbol

variable {b : E3 → E3 → ℂ} {R M B : ℝ} {u : E3 → ℂ}

/-- **The derivative of `Op(b) u` along `e_k`**: `∂_k Op(b) u = Op(∂_k b) u + Op(2πi ν_k b) u`.
Hypotheses: `db` is the `e_k`-derivative of `b` in `Z` (continuous, bounded by `M₁`), and
`|2π ν_k b| ≤ M₂`. -/
theorem hasDerivAt_knOp (h : KNSymbol b R M B) {db : E3 → E3 → ℂ} {k : Fin 3} {M₁ M₂ : ℝ}
    (hdb : ∀ Z ν t, HasDerivAt (fun s : ℝ => b (Z + s • eDir k) ν) (db (Z + t • eDir k) ν) t)
    (hdbc : Continuous (Function.uncurry db)) (hdbM : ∀ Z ν, ‖db Z ν‖ ≤ M₁)
    (hb2 : ∀ Z ν, ‖knMulSym b k Z ν‖ ≤ M₂)
    (hu : Integrable u) (hu3 : Integrable (𝓕 u)) (Z : E3) :
    HasDerivAt (fun t : ℝ => knOp b u (Z + t • eDir k))
      (knOp db u Z + knOp (knMulSym b k) u Z) 0 := by
  have hF := continuous_fourier_of_integrable hu
  set F : ℝ → E3 → ℂ := fun t ν =>
    (𝐞 ⟪ν, Z + t • eDir k⟫ : ℂ) * (b (Z + t • eDir k) ν * 𝓕 u ν) with hFdef
  set F' : ℝ → E3 → ℂ := fun t ν =>
    (𝐞 ⟪ν, Z + t • eDir k⟫ : ℂ) *
      ((db (Z + t • eDir k) ν + knMulSym b k (Z + t • eDir k) ν) * 𝓕 u ν) with hF'def
  have hline : Continuous (fun t : ℝ => Z + t • eDir k) := by fun_prop
  have hcharc : Continuous (fun p : ℝ × E3 => ((𝐞 ⟪p.2, Z + p.1 • eDir k⟫ : Circle) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_snd.inner (hline.comp continuous_fst)))
  have hbc : Continuous (fun p : ℝ × E3 => b (Z + p.1 • eDir k) p.2) :=
    h.cont.comp ((hline.comp continuous_fst).prodMk continuous_snd)
  have hdbc' : Continuous (fun p : ℝ × E3 => db (Z + p.1 • eDir k) p.2) :=
    hdbc.comp ((hline.comp continuous_fst).prodMk continuous_snd)
  have hmulc : Continuous (fun p : ℝ × E3 => knMulSym b k (Z + p.1 • eDir k) p.2) := by
    unfold knMulSym
    refine (Continuous.mul ?_ continuous_const).mul hbc
    exact Complex.continuous_ofReal.comp (by fun_prop)
  have hmz : Continuous (fun ν => knMulSym b k Z ν) := by
    unfold knMulSym
    exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).mul
      (h.cont.comp (continuous_const.prodMk continuous_id))
  have hFc : Continuous (Function.uncurry F) :=
    hcharc.mul (hbc.mul (hF.comp continuous_snd))
  have hF'c : Continuous (Function.uncurry F') :=
    hcharc.mul ((hdbc'.add hmulc).mul (hF.comp continuous_snd))
  have hslice : ∀ {G : ℝ → E3 → ℂ}, Continuous (Function.uncurry G) → ∀ t,
      Continuous (G t) := fun hG t => hG.comp (continuous_const.prodMk continuous_id)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := F) (F' := F') (bound := fun ν => (M₁ + M₂) * ‖𝓕 u ν‖) (s := Set.univ)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hslice hFc t).aestronglyMeasurable)
    (Integrable.mono' (hu3.norm.const_mul M) (hslice hFc 0).aestronglyMeasurable
      (ae_of_all _ fun ν => by
        simp only [hFdef, norm_mul, Circle.norm_coe, one_mul]
        exact mul_le_mul_of_nonneg_right (h.bound _ _) (norm_nonneg _)))
    (hslice hF'c 0).aestronglyMeasurable
    (ae_of_all _ fun ν t _ => by
      simp only [hF'def, norm_mul, Circle.norm_coe, one_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      exact add_le_add (hdbM _ _) (hb2 _ _))
    (hu3.norm.const_mul _)
    (ae_of_all _ fun ν t _ => by
      have h1 := hasDerivAt_char ν Z k t
      have h2 := (hdb Z ν t).mul_const (𝓕 u ν)
      have h3 := h1.mul h2
      simp only [hFdef, hF'def, knMulSym]
      convert h3 using 1
      ring)
  have e0 : ∀ t, knOp b u (Z + t • eDir k) = ∫ ν, F t ν := fun t => by
    simp only [knOp, fourierInv_eq, hFdef, Circle.smul_def, smul_eq_mul]
  simp_rw [e0]
  convert key.2 using 1
  simp only [knOp, fourierInv_eq, hF'def, Circle.smul_def, smul_eq_mul, zero_smul, add_zero]
  rw [← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun ν => ?_)
    ring
  · exact Integrable.mono' (hu3.norm.const_mul M₁)
      ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).mul ((hdbc.comp
          (continuous_const.prodMk continuous_id)).mul hF)).aestronglyMeasurable
      (ae_of_all _ fun ν => by
        simp only [norm_mul, Circle.norm_coe, one_mul]
        exact mul_le_mul_of_nonneg_right (hdbM _ _) (norm_nonneg _))
  · exact Integrable.mono' (hu3.norm.const_mul M₂)
      ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).mul (hmz.mul hF)).aestronglyMeasurable
      (ae_of_all _ fun ν => by
        simp only [norm_mul, Circle.norm_coe, one_mul]
        exact mul_le_mul_of_nonneg_right (hb2 Z ν) (norm_nonneg _))

end KNSymbol

/-- **The `H¹` bound** (route (ii-a)): `Op(b) u` has, along every coordinate `e_k`, a derivative
`D_k = Op(∂_k b) u + Op(2πi ν_k b) u`, and each of the two pieces obeys the `L²` bound of
`knOp_lintegral_le` with its own Sobolev constant. -/
theorem knOp_h1 {b db : E3 → E3 → ℂ} {k : Fin 3} {R M B M₁ B₁ M₂ B₂ : ℝ}
    (h : KNSymbol b R M B) (h₁ : KNSymbol db R M₁ B₁) (h₂ : KNSymbol (knMulSym b k) R M₂ B₂)
    (hdb : ∀ Z ν t, HasDerivAt (fun s : ℝ => b (Z + s • eDir k) ν) (db (Z + t • eDir k) ν) t)
    {u : E3 → ℂ} (hu : Integrable u) (hu2 : MemLp u 2) (hu3 : Integrable (𝓕 u)) :
    (∀ Z, HasDerivAt (fun t : ℝ => knOp b u (Z + t • eDir k))
      (knOp db u Z + knOp (knMulSym b k) u Z) 0) ∧
    ∫⁻ Z, ‖knOp db u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B₁ ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 ∧
    ∫⁻ Z, ‖knOp (knMulSym b k) u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knWConstS R) * ENNReal.ofReal (B₂ ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 :=
  ⟨fun Z => h.hasDerivAt_knOp hdb h₁.cont h₁.bound h₂.bound hu hu3 Z,
    knOp_lintegral_le h₁ hu hu2 hu3, knOp_lintegral_le h₂ hu hu2 hu3⟩

end MathlibExt.Analysis.Scattering.FrameVariationKN3D
