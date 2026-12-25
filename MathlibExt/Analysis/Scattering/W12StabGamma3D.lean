/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabKernelRate3D

/-!
# Explicit `Γ_T(q_T)` (SB3 slice 2, Q3 and Q4)

CAL-STAB-ROUGH-W12-3D, rung SB3 (paper `PAPER_STABILITY.md` §4.3). The rank rate `kRateOmega` of
slice 1 still contains `Γ_T(qSrc (V_g) (G_T))` for each medium. This file bounds it explicitly.

* `lintegral_high_fourier_le` (replaces the paper's `c_η` step of Q3): if `f ∈ L¹ ∩ L²` has
  `‖f(· − t eₖ) − f‖₂² ≤ δ` for `0 ≤ t ≤ 4/ρ₁`, then `∫_{|η| ≥ ρ₁} |f̂(η/2π)|² ≤ 3 (2π)³ δ`.
  Route: average the Plancherel identity for `f(· − t eₖ) − f` over `t ∈ [0, 4/ρ₁]` and the three
  axes; the averaged multiplier `(1/ε)∑ₖ∫₀^ε (2 − 2 cos t ηₖ) dt` is `≥ 1` on `|η| ≥ ρ₁`.
  The paper used `c_η = inf_{|ζ|≥1} |1 − η̂(ζ)|` of the mollifier instead; this route needs no
  Fourier transform of the mollifier and gives the same shape, `C ω(4/ρ₁)²`.
* `gammaW_qSrc_le_split`: `Γ_T(q_T) ≤ 2X + 12 ∑ₘ (Dₘ + Cₘ)` at one `T` (RC1's split).
* Piece D, `lintegral_fourier_molG_sub_le`: `Dₘ ≤ (2π)³ gL2`, `gL2 = O(ω(1/T)²)`.
* Piece C, `lintegral_wG_sq_fourier_aC_le`: `Cₘ ≤ (ρ₁/T)(2π)³ ‖a‖₂² + 3 (2π)³ ω(4/ρ₁)²`.
  With D this is the paper's Q3, `Γ_divG ≤ C[ω(·/T)² + M²ρ₁/T + ω(·/ρ₁)²]`.
* Piece X, `lintegral_wG_fourier_molVg_le` (Q4): `X ≤ T⁻¹ M² ρ₂² J + (2π)³ M/ρ₂` with
  `M = vgMass ≥ ‖V_g‖₁` (`integral_norm_molVg_le`); `ρ₂ = T^{1/3}` gives the paper's `T^{-1/3}`.
* `gammaW_qSrc_le_gamOmega`, `toReal_gammaW_qSrc_le`, `gammaW_qSrc_ne_top`: the combined
  explicit bound `gamOmega B A ω T ρ₁ ρ₂`.
* `kRateExplicit`, `Kmol_le_explicit`: slice 1's `Kmol_le_omega` with both `Γ` terms replaced
  by `gamOmega` and its finiteness hypotheses discharged.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabGamma3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12PairingIdentity3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12TraceSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12CompressionW12Inst3D
open MathlibExt.Analysis.Scattering.W12FrameBound3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12FrameInstance3D
open MathlibExt.Analysis.Scattering.W12TraceBound3D
open MathlibExt.Analysis.Scattering.W12SourceColumns3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12SourceFourier3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open Filter Set Metric Topology
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12StabRank3D
open MathlibExt.Analysis.Scattering.W12StabKernel3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12UniformConstants3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
open MathlibExt.Analysis.Scattering.W12RefOpBound3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)
open MathlibExt.Analysis.Scattering.W12StabKernelRate3D
open MathlibExt.Analysis.Scattering.W12LowPiecesHS3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12SourceBound3D
open Filter Set

/-! ## Section 1: the high frequencies of an `L²` function with a translation modulus -/

/-- Translation multiplies the Fourier transform by a phase. -/
theorem fourier_comp_sub (f : R3 → ℂ) (z w : R3) :
    𝓕 (fun x => f (x - z)) w =
      Complex.exp (((-2 * π * inner ℝ z w : ℝ) : ℂ) * Complex.I) * 𝓕 f w := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun v => Complex.exp (((-2 * π * inner ℝ v w : ℝ) : ℂ) * Complex.I) • f (v - z)) z
  rw [← this, ← integral_const_mul]
  congr 1
  funext v
  simp only [add_sub_cancel_right, inner_add_left, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem fourier_translate_sub {f : R3 → ℂ} (hf : Integrable f) (z w : R3) :
    𝓕 (fun x => f (x - z) - f x) w =
      (Complex.exp (((-2 * π * inner ℝ z w : ℝ) : ℂ) * Complex.I) - 1) * 𝓕 f w := by
  rw [fourier_sub_int (hf.comp_sub_right z) hf, fourier_comp_sub]
  ring

theorem norm_exp_sub_one_sq (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_pow]
  have h2 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  rw [h2, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

theorem inner_axis (t : ℝ) (k : Fin 3) (η : R3) :
    -2 * π * inner ℝ (t • unitE k) ((2 * π)⁻¹ • η) = -(t * η k) := by
  rw [inner_smul_left, inner_smul_right, unitE, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, conj_trivial]
  field_simp

/-- `∫₀^ε (2 − 2 cos(t u)) dt ≥ ε` once `ε |u| ≥ 2`. -/
theorem integral_two_sub_cos_ge {ε u : ℝ} (hu : 2 ≤ ε * |u|) :
    ε ≤ ∫ t in (0 : ℝ)..ε, (2 - 2 * Real.cos (t * u)) := by
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hu; linarith
  have hc : ∫ t in (0 : ℝ)..ε, Real.cos (t * u) = Real.sin (ε * u) / u := by
    rw [intervalIntegral.integral_comp_mul_right (fun t => Real.cos t) hu0, integral_cos]
    simp [div_eq_inv_mul]
  have hci : IntervalIntegrable (fun t => 2 * Real.cos (t * u)) volume 0 ε :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have e : ∫ t in (0 : ℝ)..ε, (2 - 2 * Real.cos (t * u)) = ε * 2 - 2 * (Real.sin (ε * u) / u) := by
    rw [intervalIntegral.integral_sub (f := fun _ => (2 : ℝ)) (g := fun t => 2 * Real.cos (t * u))
      intervalIntegrable_const hci, intervalIntegral.integral_const_mul, hc,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [e]
  have hs : Real.sin (ε * u) / u ≤ 1 / |u| :=
    (le_abs_self _).trans (by
      rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
  have hu' : 1 / |u| ≤ ε / 2 := by
    rw [div_le_iff₀ (abs_pos.2 hu0)]; linarith
  linarith

theorem two_sub_two_cos_nonneg (x : ℝ) : 0 ≤ 2 - 2 * Real.cos x := by
  linarith [Real.cos_le_one x]

/-- `∫_{[0,ε]} (2 − 2 cos(t u)) dt ≥ ε` once `ε |u| ≥ 2`, as a lower Lebesgue integral. -/
theorem lintegral_two_sub_cos_ge {ε u : ℝ} (hε : 0 < ε) (hu : 2 ≤ ε * |u|) :
    ENNReal.ofReal ε ≤ ∫⁻ t in Icc (0 : ℝ) ε, ENNReal.ofReal (2 - 2 * Real.cos (t * u)) := by
  have hc : Continuous fun t : ℝ => 2 - 2 * Real.cos (t * u) :=
    continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
      (continuous_id.mul continuous_const)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (Eventually.of_forall fun t => two_sub_two_cos_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.le]
  exact ENNReal.ofReal_le_ofReal (integral_two_sub_cos_ge hu)

/-- Some coordinate of a vector of norm `≥ ρ₁` has `ε |ηₖ| ≥ 2` for `ε = 4/ρ₁`. -/
theorem exists_coord_ge {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {η : R3} (hη : ρ₁ ≤ ‖η‖) :
    ∃ k : Fin 3, 2 ≤ 4 / ρ₁ * |η k| := by
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin 3, η k ^ 2 < ρ₁ ^ 2 / 4 := by
    intro k
    have h1 := hne k
    rw [div_mul_eq_mul_div, div_lt_iff₀ hρ₁] at h1
    have h2 : |η k| < ρ₁ / 2 := by linarith
    have h3 : |η k| ^ 2 < (ρ₁ / 2) ^ 2 := pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h3; linarith
  have hn := EuclideanSpace.real_norm_sq_eq η
  rw [Fin.sum_univ_three] at hn
  have : ρ₁ ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ hρ₁.le hη 2
  nlinarith [hk 0, hk 1, hk 2, pow_pos hρ₁ 2]

/-- **High frequencies from a translation modulus.** If `f ∈ L¹ ∩ L²` and
`‖f(· − t eₖ) − f‖₂² ≤ δ` for `t ∈ [0, 4/ρ₁]` and each axis `k`, then
`∫_{|η| ≥ ρ₁} |f̂(η/2π)|² ≤ 3 (2π)³ δ`. -/
theorem lintegral_high_fourier_le {f : R3 → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume)
    {δ ρ₁ : ℝ} (hδ : 0 ≤ δ) (hρ₁ : 0 < ρ₁)
    (hmod : ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) (4 / ρ₁),
      ∫⁻ x, ‖f (x - t • unitE k) - f x‖ₑ ^ 2 ≤ ENNReal.ofReal δ) :
    ∫⁻ η in {η : R3 | ρ₁ ≤ ‖η‖}, ‖𝓕 f ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 * ((2 * π) ^ 3 * δ)) := by
  set ε := 4 / ρ₁ with hεdef
  have hε : 0 < ε := by positivity
  set F : R3 → ℝ≥0∞ := fun η => ‖𝓕 f ((2 * π)⁻¹ • η)‖ₑ ^ 2 with hF
  have hFm : Measurable F := ((continuous_fourier_of_integrable hf).comp
    (continuous_const_smul _)).measurable.eNorm.pow_const 2
  set W : Fin 3 → ℝ → R3 → ℝ≥0∞ := fun k t η =>
    ENNReal.ofReal (2 - 2 * Real.cos (t * η k)) * F η with hW
  have hWm : ∀ k, Measurable (Function.uncurry fun η t => W k t η) := by
    intro k
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hFm.comp measurable_fst)
    exact (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
      (continuous_snd.mul ((continuous_apply k).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)))))).measurable
  -- the phase identity
  have hphase : ∀ k t η, W k t η =
      ‖𝓕 (fun x => f (x - t • unitE k) - f x) ((2 * π)⁻¹ • η)‖ₑ ^ 2 := by
    intro k t η
    rw [fourier_translate_sub hf, eNorm_mul, mul_pow, inner_axis, hW]
    simp only [hF]
    congr 1
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.ofReal_neg,
      ← Complex.ofReal_neg, norm_exp_sub_one_sq, Real.cos_neg]
  -- Plancherel for each translate
  have hpl : ∀ k, ∀ t ∈ Icc (0 : ℝ) ε, ∫⁻ η, W k t η ≤
      ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal δ := by
    intro k t ht
    set g : R3 → ℂ := fun x => f (x - t • unitE k) - f x
    have hg1 : Integrable g := (hf.comp_sub_right _).sub hf
    have hg2 : MemLp g 2 volume :=
      (hf2.comp_measurePreserving (measurePreserving_sub_right volume _)).sub hf2
    simp_rw [hphase]
    rw [lintegral_comp_smul_eq
      ((continuous_fourier_of_integrable hg1).measurable.eNorm.pow_const 2),
      lintegral_fourier_sq hg1 hg2]
    exact mul_le_mul' le_rfl (hmod k t ht)
  -- pointwise on the high set
  have hpt : ∀ η, ρ₁ ≤ ‖η‖ → ENNReal.ofReal ε * F η ≤ ∑ k, ∫⁻ t in Icc (0 : ℝ) ε, W k t η := by
    intro η hη
    obtain ⟨k, hk⟩ := exists_coord_ge hρ₁ hη
    have h1 : ∫⁻ t in Icc (0 : ℝ) ε, W k t η =
        (∫⁻ t in Icc (0 : ℝ) ε, ENNReal.ofReal (2 - 2 * Real.cos (t * η k))) * F η := by
      rw [hW]
      exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (continuous_const.sub
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.mul continuous_const)))).measurable)
    calc ENNReal.ofReal ε * F η
        ≤ (∫⁻ t in Icc (0 : ℝ) ε, ENNReal.ofReal (2 - 2 * Real.cos (t * η k))) * F η :=
          mul_le_mul' (lintegral_two_sub_cos_ge hε hk) le_rfl
      _ = ∫⁻ t in Icc (0 : ℝ) ε, W k t η := h1.symm
      _ ≤ ∑ k, ∫⁻ t in Icc (0 : ℝ) ε, W k t η :=
          Finset.single_le_sum (f := fun k => ∫⁻ t in Icc (0 : ℝ) ε, W k t η)
            (fun _ _ => zero_le) (Finset.mem_univ k)
  set S : Set R3 := {η : R3 | ρ₁ ≤ ‖η‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have key : ENNReal.ofReal ε * ∫⁻ η in S, F η ≤
      ENNReal.ofReal ε * ENNReal.ofReal (3 * ((2 * π) ^ 3 * δ)) := by
    rw [← lintegral_const_mul _ hFm]
    calc ∫⁻ η in S, ENNReal.ofReal ε * F η
        ≤ ∫⁻ η in S, ∑ k, ∫⁻ t in Icc (0 : ℝ) ε, W k t η :=
          setLIntegral_mono' hS fun η hη => hpt η hη
      _ ≤ ∫⁻ η, ∑ k, ∫⁻ t in Icc (0 : ℝ) ε, W k t η := setLIntegral_le_lintegral _ _
      _ = ∑ k, ∫⁻ η, ∫⁻ t in Icc (0 : ℝ) ε, W k t η := by
          refine lintegral_finsetSum' _ fun k _ => ?_
          exact ((hWm k).lintegral_prod_right'.aemeasurable)
      _ = ∑ k, ∫⁻ t in Icc (0 : ℝ) ε, ∫⁻ η, W k t η := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact lintegral_lintegral_swap (hWm k).aemeasurable
      _ ≤ ∑ _k : Fin 3, ∫⁻ t in Icc (0 : ℝ) ε,
            ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal δ := by
          refine Finset.sum_le_sum fun k _ => setLIntegral_mono' measurableSet_Icc fun t ht =>
            hpl k t ht
      _ = ENNReal.ofReal ε * ENNReal.ofReal (3 * ((2 * π) ^ 3 * δ)) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hε) ENNReal.ofReal_ne_top).1 key

/-! ## Section 2: the split of `Γ_T(q_T)` (RC1's `tendsto_gammaW_qSrc`, at one `T`) -/

section Split

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {ω : ℝ → ℝ}

/-- **The split** `Γ_T(q_T) ≤ 2 X + 12 ∑ₘ (Dₘ + Cₘ)` at one `T > 0`, with
`X = ∫ w_T |V̂_g|²`, `Dₘ = ∫ |(G_{T,m} − aₘ)^|²`, `Cₘ = ∫ w_T |η|² |âₘ|²` (all at `η/2π`). -/
theorem gammaW_qSrc_le_split (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    {T : ℝ} (hT : 0 < T) :
    gammaW T (qSrc (molVg T h) (molG T (expW h) h)) ≤
      2 * (∫⁻ η, wG T η * ‖𝓕 (molVg T h : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
        12 * ∑ m, ((∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
          ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
          ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2) := by
  set r : ℝ := (2 * π)⁻¹
  set X : ℝ → R3 → ℝ≥0∞ := fun T η => wG T η * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2
  set D : ℝ → Fin 3 → R3 → ℝ≥0∞ := fun T m η =>
    ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η)‖ₑ ^ 2
  set C : ℝ → Fin 3 → R3 → ℝ≥0∞ := fun T m η =>
    wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2
  have hXm : ∀ T, 0 ≤ T → Measurable (X T) := fun T hT => (measurable_wG T).mul
    (((continuous_fourier_of_integrable (integrable_molVg hT hh hB hR)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  have hDm : ∀ T m, Measurable (D T m) := fun T m =>
    ((continuous_fourier_of_integrable ((integrable_molG T hh hB hR m).sub
      (integrable_aC hh hR hw ha m))).comp (continuous_const_smul r)).measurable.eNorm.pow_const 2
  have hCm : ∀ T m, Measurable (C T m) := fun T m => ((measurable_wG T).mul
    (ENNReal.measurable_ofReal.comp (by fun_prop))).mul
    (((continuous_fourier_of_integrable (integrable_aC hh hR hw ha m)).comp
      (continuous_const_smul r)).measurable.eNorm.pow_const 2)
  -- pointwise
  have pt : ∀ η, wG T η * qSrc (molVg T h) (molG T (expW h) h) η ≤
      2 * X T η + 12 * ∑ m, (D T m η + C T m η) := by
    intro η
    set b : Fin 3 → ℂ := fun m => 𝓕 (molG T (expW h) h m : R3 → ℂ) (r • η)
    have hq : qSrc (molVg T h) (molG T (expW h) h) η ≤
        2 * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2 +
          2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2) :=
      (enorm_add_sq_le _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl
        (enorm_div_part_le η b)))
    have hb : ∀ m, ‖b m‖ₑ ^ 2 ≤ 2 * D T m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2 := by
      intro m
      have e : b m = 𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) (r • η) +
          𝓕 (aC a m) (r • η) := by
        rw [fourier_sub_int (integrable_molG T hh hB hR m) (integrable_aC hh hR hw ha m)]
        simp [b]
      rw [e]; exact enorm_add_sq_le _ _
    have hws := wG_mul_sq_le hT η
    have hsum : ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2 ≤
        ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η) +
          2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      calc ENNReal.ofReal (‖η‖ ^ 2) * ‖b m‖ₑ ^ 2
          ≤ ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η + 2 * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2) :=
            mul_le_mul' le_rfl (hb m)
        _ = _ := by ring
    calc wG T η * qSrc (molVg T h) (molG T (expW h) h) η
        ≤ wG T η * (2 * ‖𝓕 (molVg T h : R3 → ℂ) (r • η)‖ₑ ^ 2 +
            2 * (3 * ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := mul_le_mul' le_rfl hq
      _ = 2 * X T η + 6 * (wG T η * (ENNReal.ofReal (‖η‖ ^ 2) * ∑ m, ‖b m‖ₑ ^ 2)) := by
          simp only [X]; ring
      _ ≤ 2 * X T η + 6 * (wG T η * ∑ m, (ENNReal.ofReal (‖η‖ ^ 2) * (2 * D T m η) +
            2 * (ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) (r • η)‖ₑ ^ 2))) := by gcongr
      _ = 2 * X T η + 12 * ∑ m, ((wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D T m η + C T m η) := by
          simp only [C, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 2 * X T η + 12 * ∑ m, (D T m η + C T m η) := by
          gcongr with m
          calc (wG T η * ENNReal.ofReal (‖η‖ ^ 2)) * D T m η ≤ 1 * D T m η :=
                mul_le_mul' hws le_rfl
            _ = D T m η := one_mul _
  rw [gammaW_eq_wG]
  refine (lintegral_mono pt).trans (le_of_eq ?_)
  rw [lintegral_add_left ((hXm T hT.le).const_mul 2), lintegral_const_mul _ (hXm T hT.le),
    lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun m a => D T m a + C T m a) _
      fun m _ => (hDm T m).add (hCm T m)]
  congr 2
  refine Finset.sum_congr rfl fun m _ => lintegral_add_left (hDm T m) _


/-- **Piece D**: `∫ |(G_{T,m} − aₘ)^(η/2π)|² ≤ (2π)³ gL2`. -/
theorem lintegral_fourier_molG_sub_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ 3 * gL2 B ω T) := by
  have hi : Integrable fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x :=
    (integrable_molG T hh hB hR m).sub (integrable_aC hh hR hw ha m)
  have h2 : MemLp (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x) 2 volume :=
    (memLp_two_of_Linf _ (integrable_molG T hh hB hR m)).sub (memLp_aC ha m)
  rw [lintegral_comp_smul_eq ((continuous_fourier_of_integrable hi).measurable.eNorm.pow_const 2),
    lintegral_fourier_sq hi h2, lintegral_enorm_sq_eq h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact integral_sq_molG_sub_le_omega hh hB hR hw ha hωm hω0 hω m hT

/-- `w_T(η) |η|² ≤ ρ₁/T` on `|η| ≤ ρ₁`. -/
theorem wG_mul_sq_le_low {T ρ₁ : ℝ} (hT : 0 < T) {η : R3} (hη : ‖η‖ ≤ ρ₁) :
    wG T η * ENNReal.ofReal (‖η‖ ^ 2) ≤ ENNReal.ofReal (ρ₁ / T) := by
  rcases eq_or_lt_of_le (norm_nonneg η) with h0 | hpos
  · rw [← h0]; simp
  · rw [wG, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hT]
    have := mul_le_mul_of_nonneg_left hη (le_of_lt (mul_pos hT hpos))
    nlinarith [mul_pos hpos hpos]

/-- **Piece C**: `∫ w_T |η|² |âₘ(η/2π)|² ≤ (ρ₁/T)(2π)³ ‖a‖₂² + 3 (2π)³ ω(4/ρ₁)²`. -/
theorem lintegral_wG_sq_fourier_aC_le (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T ρ₁ : ℝ} (hT : 0 < T) (hρ₁ : 0 < ρ₁) :
    ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal (ρ₁ / T * ((2 * π) ^ 3 * ∫ x, ‖a x‖ ^ 2) +
        3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2)) := by
  have hi := integrable_aC hh hR hw ha m
  have h2 := memLp_aC ha m
  set F : R3 → ℝ≥0∞ := fun η => ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2 with hF
  have hFm : Measurable F := ((continuous_fourier_of_integrable hi).comp
    (continuous_const_smul _)).measurable.eNorm.pow_const 2
  set S : Set R3 := {η : R3 | ρ₁ ≤ ‖η‖} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have pt : ∀ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * F η ≤
      Sᶜ.indicator (fun η => ENNReal.ofReal (ρ₁ / T) * F η) η + S.indicator F η := by
    intro η
    by_cases hη : η ∈ S
    · rw [indicator_of_notMem (show η ∉ Sᶜ from fun h' => h' hη), indicator_of_mem hη, zero_add]
      calc wG T η * ENNReal.ofReal (‖η‖ ^ 2) * F η ≤ 1 * F η :=
            mul_le_mul' (wG_mul_sq_le hT η) le_rfl
        _ = F η := one_mul _
    · rw [indicator_of_mem (show η ∈ Sᶜ from hη), indicator_of_notMem hη, add_zero]
      have hle : ‖η‖ ≤ ρ₁ := le_of_lt (not_le.1 hη)
      exact mul_le_mul' (wG_mul_sq_le_low hT hle) le_rfl
  have hmod : ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) (4 / ρ₁),
      ∫⁻ x, ‖aC a m (x - t • unitE k) - aC a m x‖ₑ ^ 2 ≤ ENNReal.ofReal (ω (4 / ρ₁) ^ 2) := by
    intro k t ht
    have e : ∀ x, ‖aC a m (x - t • unitE k) - aC a m x‖ₑ ^ 2 =
        ENNReal.ofReal ((gradComp a m (x - t • unitE k) - gradComp a m x) ^ 2) := by
      intro x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 1
      simp only [aC, gradComp]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    refine (lintegral_sq_gradComp_sub_le hω m _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn : ‖t • unitE k‖ = t := by
      rw [norm_smul, W12RefPiecesHS3D.norm_unitE, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hn]
    exact pow_le_pow_left₀ (hω0 _) (hωm ht.2) 2
  have hhigh := lintegral_high_fourier_le hi h2 (sq_nonneg (ω (4 / ρ₁))) hρ₁ hmod
  have hA : ∫ x, ‖aC a m x‖ ^ 2 ≤ ∫ x, ‖a x‖ ^ 2 := by
    have e : ∀ x, ‖aC a m x‖ ^ 2 = gradComp a m x ^ 2 := fun x => by
      simp only [aC, gradComp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    exact integral_sq_gradComp_le ha m
  have hall : ∫⁻ η, F η ≤ ENNReal.ofReal ((2 * π) ^ 3 * ∫ x, ‖a x‖ ^ 2) := by
    rw [hF, lintegral_comp_smul_eq
      ((continuous_fourier_of_integrable hi).measurable.eNorm.pow_const 2),
      lintegral_fourier_sq hi h2, lintegral_enorm_sq_eq h2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA (by positivity))
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left ((hFm.const_mul _).indicator hS.compl), lintegral_indicator hS.compl,
    lintegral_indicator hS, lintegral_const_mul _ hFm,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact add_le_add (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hall) _) hhigh


/-- **Piece X** (Q4): `∫ w_T |V̂_g(η/2π)|² ≤ T⁻¹ M² ρ₂² J + (2π)³ M/ρ₂` for any `M ≥ ‖V_g‖₁`
and any split radius `ρ₂ > 0` (`J = ∫_{|η|<1} |η|⁻¹`). With `ρ₂ = T^{1/3}` both terms are
`O(T^{-1/3})`, the paper's rate. -/
theorem lintegral_wG_fourier_molVg_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) {T ρ₂ Mv : ℝ} (hT : 0 < T) (hρ₂ : 0 < ρ₂)
    (hM : ∫ x, ‖(molVg T h : R3 → ℂ) x‖ ≤ Mv) :
    ∫⁻ η, wG T η * ‖𝓕 (molVg T h : R3 → ℂ) ((2 * π)⁻¹ • η)‖ₑ ^ 2 ≤
      ENNReal.ofReal (T⁻¹ * Mv ^ 2 * ρ₂ ^ 2 * ballJ.toReal + (2 * π) ^ 3 * Mv / ρ₂) := by
  have hVi := integrable_molVg hT.le hh hB hR
  have hV2 := memLp_two_of_Linf (molVg T h) hVi
  set M := ∫ x, ‖(molVg T h : R3 → ℂ) x‖ with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hL := lintegral_wG_fourier_le hVi hV2 hT hρ₂
  have hsq : ∫⁻ x, ‖(molVg T h : R3 → ℂ) x‖ₑ ^ 2 ≤ ENNReal.ofReal (T * M) := by
    rw [ENNReal.ofReal_mul hT.le, hMdef, ofReal_integral_norm_eq_lintegral_eNorm hVi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [norm_molVg_ae_le hT.le hh hB hR] with x hx
    rw [sq]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.2
  set J := ballJ.toReal with hJdef
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hJ : ballJ = ENNReal.ofReal J := (ENNReal.ofReal_toReal ballJ_lt_top.ne).symm
  have hMv : 0 ≤ Mv := hM0.trans hM
  refine hL.trans ?_
  calc ENNReal.ofReal (T⁻¹ * M ^ 2) * (ENNReal.ofReal (ρ₂ ^ 2) * ballJ) +
        ENNReal.ofReal (T * ρ₂)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) *
          ∫⁻ x, ‖(molVg T h : R3 → ℂ) x‖ₑ ^ 2)
      ≤ ENNReal.ofReal (T⁻¹ * M ^ 2) * (ENNReal.ofReal (ρ₂ ^ 2) * ENNReal.ofReal J) +
        ENNReal.ofReal (T * ρ₂)⁻¹ * (ENNReal.ofReal ((2 * π) ^ 3) * ENNReal.ofReal (T * M)) := by
        rw [hJ]; gcongr
    _ = ENNReal.ofReal (T⁻¹ * M ^ 2 * (ρ₂ ^ 2 * J) + (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (T * M))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (T * ρ₂)⁻¹ * ((2 * π) ^ 3 * (T * M)) = (2 * π) ^ 3 * M / ρ₂ := by
          field_simp
        have e2 : T⁻¹ * M ^ 2 * (ρ₂ ^ 2 * J) = T⁻¹ * M ^ 2 * ρ₂ ^ 2 * J := by ring
        rw [e1, e2]
        gcongr

/-- The `L¹` mass bound used for `V_g`: `vgMass = 3(18 B κ e^{4B} + 2) √A ω(1/T) + 3A`. -/
def vgMass (B A : ℝ) (ω : ℝ → ℝ) (T : ℝ) : ℝ :=
  3 * (18 * B * molKap * Real.exp (4 * B) + 2) * √A * ω T⁻¹ + 3 * A

/-- `‖V_g‖₁ ≤ ‖V_T − |∇h|²‖₁ + ‖|∇h|²‖₁ ≤ vgMass`. -/
theorem integral_norm_molVg_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖(molVg T h : R3 → ℂ) x‖ ≤ vgMass B (∫ y, ‖a y‖ ^ 2) ω T := by
  have hT0 : 0 < T := by linarith
  have h1 := integral_norm_molV_sub_le_omega hh hB hR hw ha hωm hω0 hω hT
  have h2 := integral_norm_limW_le ha
  have hVi := integrable_molVg hT0.le hh hB hR
  have hV := integrable_molV T hh hB hR
  have hW := integrable_limW ha
  have hD : Integrable fun x => ‖molV T (expW h) h x - limW a x‖ := (hV.sub hW).norm
  have h3 : ∫ x, ‖(molVg T h : R3 → ℂ) x‖ ≤
      ∫ x, (‖molV T (expW h) h x - limW a x‖ + ‖limW a x‖) := by
    refine integral_mono_ae hVi.norm (hD.add hW.norm) ?_
    filter_upwards [norm_molVg_ae_le hT0.le hh hB hR] with x hx
    refine hx.1.trans ?_
    calc ‖(molV T (expW h) h : R3 → ℂ) x‖ = ‖(molV T (expW h) h x - limW a x) + limW a x‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have e : ∫ x, (‖molV T (expW h) h x - limW a x‖ + ‖limW a x‖) =
      (∫ x, ‖molV T (expW h) h x - limW a x‖) + ∫ x, ‖limW a x‖ := integral_add hD hW.norm
  rw [e] at h3
  unfold vgMass
  linarith

/-- **The explicit `Γ` bound** (Q3 + Q4): `Γ_T(q_T) ≤ gamOmega`, with a free low/high radius
`ρ₁` for `∇h` and a free split radius `ρ₂` for `V_g`. -/
def gamOmega (B A : ℝ) (ω : ℝ → ℝ) (T ρ₁ ρ₂ : ℝ) : ℝ :=
  2 * (T⁻¹ * vgMass B A ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal + (2 * π) ^ 3 * vgMass B A ω T / ρ₂) +
    12 * (3 * ((2 * π) ^ 3 * gL2 B ω T +
      (ρ₁ / T * ((2 * π) ^ 3 * A) + 3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2))))

theorem gamOmega_nonneg (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 ≤ T⁻¹ * vgMass B (∫ y, ‖a y‖ ^ 2) ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal +
        (2 * π) ^ 3 * vgMass B (∫ y, ‖a y‖ ^ 2) ω T / ρ₂ ∧
      0 ≤ ρ₁ / T * ((2 * π) ^ 3 * ∫ y, ‖a y‖ ^ 2) + 3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2) ∧
      0 ≤ gamOmega B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂ := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 ≤ ∫ y, ‖a y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hvg : 0 ≤ vgMass B (∫ y, ‖a y‖ ^ 2) ω T :=
    (integral_nonneg fun _ => norm_nonneg _).trans
      (integral_norm_molVg_le hh hB hR hw ha hωm hω0 hω hT)
  have hg : 0 ≤ gL2 B ω T := gL2_nonneg B ω T
  have hx : 0 ≤ T⁻¹ * vgMass B (∫ y, ‖a y‖ ^ 2) ω T ^ 2 * ρ₂ ^ 2 * ballJ.toReal +
      (2 * π) ^ 3 * vgMass B (∫ y, ‖a y‖ ^ 2) ω T / ρ₂ :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hT0.le) (sq_nonneg _))
      (sq_nonneg _)) ENNReal.toReal_nonneg) (div_nonneg (mul_nonneg (by positivity) hvg) hρ₂.le)
  have hc : 0 ≤ ρ₁ / T * ((2 * π) ^ 3 * ∫ y, ‖a y‖ ^ 2) + 3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2) :=
    add_nonneg (mul_nonneg (div_nonneg hρ₁.le hT0.le) (mul_nonneg (by positivity) hA0))
      (by positivity)
  refine ⟨hx, hc, ?_⟩
  unfold gamOmega
  have hd : 0 ≤ (2 * π) ^ 3 * gL2 B ω T := mul_nonneg (by positivity) hg
  have := add_nonneg hd hc
  positivity

theorem gammaW_qSrc_le_gamOmega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    gammaW T (qSrc (molVg T h) (molG T (expW h) h)) ≤
      ENNReal.ofReal (gamOmega B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hx, hc, -⟩ := gamOmega_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have hd : 0 ≤ (2 * π) ^ 3 * gL2 B ω T := mul_nonneg (by positivity) (gL2_nonneg B ω T)
  have hX := lintegral_wG_fourier_molVg_le hh hB hR hT0 hρ₂
    (integral_norm_molVg_le hh hB hR hw ha hωm hω0 hω hT)
  have hS : ∑ m, ((∫⁻ η, ‖𝓕 (fun x => (molG T (expW h) h m : R3 → ℂ) x - aC a m x)
        ((2 * π)⁻¹ • η)‖ₑ ^ 2) +
        ∫⁻ η, wG T η * ENNReal.ofReal (‖η‖ ^ 2) * ‖𝓕 (aC a m) ((2 * π)⁻¹ • η)‖ₑ ^ 2) ≤
      ∑ _m : Fin 3, (ENNReal.ofReal ((2 * π) ^ 3 * gL2 B ω T) +
        ENNReal.ofReal (ρ₁ / T * ((2 * π) ^ 3 * ∫ y, ‖a y‖ ^ 2) +
          3 * ((2 * π) ^ 3 * ω (4 / ρ₁) ^ 2))) :=
    Finset.sum_le_sum fun m _ => add_le_add
      (lintegral_fourier_molG_sub_le hh hB hR hw ha hωm hω0 hω m hT)
      (lintegral_wG_sq_fourier_aC_le hh hR hw ha hωm hω0 hω m hT0 hρ₁)
  refine (gammaW_qSrc_le_split hh hB hR hw ha hT0).trans ?_
  refine (add_le_add (mul_le_mul_right hX _) (mul_le_mul_right hS _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_add hd hc,
    nsmul_eq_mul]
  unfold gamOmega
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hx)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg hd hc))),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem gammaW_qSrc_ne_top (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    gammaW T (qSrc (molVg T h) (molG T (expW h) h)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (gammaW_qSrc_le_gamOmega hh hB hR hw ha hωm hω0 hω hT one_pos one_pos)

theorem toReal_gammaW_qSrc_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    (gammaW T (qSrc (molVg T h) (molG T (expW h) h))).toReal ≤
      gamOmega B (∫ y, ‖a y‖ ^ 2) ω T ρ₁ ρ₂ := by
  have hle := gammaW_qSrc_le_gamOmega hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂
  have h0 := (gamOmega_nonneg hh hB hR hw ha hωm hω0 hω hT hρ₁ hρ₂).2.2
  simpa [ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end Split

/-! ## Section 3: the rank rate with no `Γ` left (Q5 with Q3 + Q4 explicit) -/

section Rate

open MathlibExt.Analysis.Scattering.W12StabRank3D
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D

variable {B R : ℝ} {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {ω₁ ω₂ : ℝ → ℝ}

/-- `kRateOmega` with each `Γ_T(qSrc)` replaced by `gamOmega` (radii `ρ₁, ρ₂` free). Every
quantity here is explicit in `B, A_j = ‖a_j‖₂², ω_j, T, T', ρ₁, ρ₂`. -/
def kRateExplicit (B A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T T' ρ₁ ρ₂ : ℝ) : ℝ :=
  max 0 ((3 * (C₁ (molRad B) * 8 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω₁ T⁻¹ ^ 2) +
        C₂ (molRad B) * 2 * gamOmega B A₁ ω₁ T ρ₁ ρ₂) +
      3 * (C₁ (molRad B) * 8 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω₂ T⁻¹ ^ 2) +
        C₂ (molRad B) * 2 * gamOmega B A₂ ω₂ T ρ₁ ρ₂)) /
      molDelta B +
    4 * (2 * ballE (molRad B) / (8 * π ^ 3) *
      (vbOmega B A₁ ω₁ T T' + vbOmega B A₂ ω₂ T T')) / molDelta' B)

theorem kRateOmega_le_kRateExplicit (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T' ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    kRateOmega B h₁ h₂ (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ≤
      kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂ := by
  have hR0 : 0 ≤ molRad B := by linarith [one_le_molRad hB₁]
  have c2 : 0 ≤ C₂ (molRad B) := by have := (convC_pos hR0).le; unfold C₂; positivity
  have hδ := molDelta_pos B
  have g₁ := toReal_gammaW_qSrc_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ₁ hρ₂
  have g₂ := toReal_gammaW_qSrc_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂
  unfold kRateOmega kRateExplicit
  gcongr

/-- **The explicit rank count with no `Γ` left**: `K(T, τ) ≤ T · kRateExplicit` on `[T, 2T]`,
and the finiteness hypotheses of `Kmol_le_omega` are discharged. -/
theorem Kmol_le_explicit (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T' τ ρ₁ ρ₂ : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') (hτ : τ ∈ Icc T (2 * T))
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    Kmol B h₁ h₂ hh₁ hh₂ T τ ≤
      T * kRateExplicit B (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' ρ₁ ρ₂ :=
  (Kmol_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hT' hτ
    (gammaW_qSrc_ne_top hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT)
    (gammaW_qSrc_ne_top hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT)).trans
    (mul_le_mul_of_nonneg_left (kRateOmega_le_kRateExplicit hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁
      hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ₁ hρ₂) (by linarith))

end Rate

end MathlibExt.Analysis.Scattering.W12StabGamma3D
