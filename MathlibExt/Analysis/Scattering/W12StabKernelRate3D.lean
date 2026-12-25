/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabKernel3D
public import MathlibExt.Analysis.Scattering.W12StabRank3D

/-!
# Explicit `L¹` limits and the uniform kernel bound (SB3 slice 2, Q10)

CAL-STAB-ROUGH-W12-3D, rung SB3 (paper `PAPER_STABILITY.md` §4.4). Under the `L²` modulus `ω` of
the weak gradient `a` (as in `W12StabRank3D`), with `A = ‖a‖₂²` and `V = |B_{R+1}|`, `T ≥ 1`:

* `integral_norm_molR_le_omega`: `‖r_T‖₁ ≤ √V · 18 e^{4B} ω(1/T) / T`.
* `integral_norm_molG_sub_le_omega`: `‖G_{T,m} − a_m‖₁ ≤ √V · √(gL2 B ω T)`,
  `gL2 = 2 ((Bκ)² (18 e^{4B})² + 1) ω(1/T)²`.
* `integral_norm_molV_sub_le_omega`: `‖V_T − |a|²‖₁ ≤ 3 (18 Bκ e^{4B} + 2) √A ω(1/T)`.
* `norm_kerQT_sub_limSym_le`: **the hypothesis `hK` of SB2's
  `lintegral_closedBall_sq_le_of_link`** for the concrete kernel `kerQT h₁ h₂` and limit symbol
  `limSym a₁ a₂`: for `1 ≤ T`, `0 < ρ ≤ T`, all `λ ∈ (0, ρ]`, `τ ∈ [T, 2T]`, frames and `θ`,
  `|kerQT(circMap (λ/τ) θ, θ) − limSym(λ b'(θ))| ≤ kerOmega₁ + kerOmega₂` (`kerOmega`, explicit).

The paper's §4.4 form `|f̂_T − f̂|(ξ) ≤ C(1+|ξ|) η₁(T)` with `η₁ = C M ω(2/T)`: here the error is
`O((1+ρ)² (ω(1/T) + 1/T))`, the extra `(ρ²/T)` term coming from the tested frequency being
`O(ρ²/T)` away from `λ b'(θ)` (CJLT's `ξ₁ − ξ₀`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabKernelRate3D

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

/-! ## Section 1: Cauchy–Schwarz and `L¹ ≤ √V L²` -/

/-- Cauchy–Schwarz for nonnegative `L²` functions. -/
theorem integral_mul_le_sqrt {u v : R3 → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ x, u x * v x ≤ √(∫ x, u x ^ 2) * √(∫ x, v x ^ 2) := by
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure R3))
    Real.HolderConjugate.two_two (f := u) (g := v) (Eventually.of_forall hu0)
    (Eventually.of_forall hv0) (by simpa using hu) (by simpa using hv)
  have e : ∀ f : R3 → ℝ, (∫ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∫ x, f x ^ 2) := by
    intro f
    rw [Real.sqrt_eq_rpow]
    congr 2
    funext x
    exact Real.rpow_natCast (f x) 2
  rwa [e u, e v] at hH

/-- The volume `|B_{R+1}|`. -/
def volB (R : ℝ) : ℝ := (volume (Metric.closedBall (0 : R3) (R + 1))).toReal

theorem volB_nonneg (R : ℝ) : 0 ≤ volB R := ENNReal.toReal_nonneg

/-- **`‖f‖₁ ≤ √V ‖f‖₂`** for `f` vanishing a.e. off `B_{R+1}`. -/
theorem integral_norm_le_sqrt_volB {f : R3 → ℂ} (hf : MemLp f 2 volume) {R : ℝ}
    (hfar : ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ → f x = 0) :
    ∫ x, ‖f x‖ ≤ √(volB R) * √(∫ x, ‖f x‖ ^ 2) := by
  set S := Metric.closedBall (0 : R3) (R + 1)
  set u : R3 → ℝ := S.indicator fun _ => 1
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hSf : (volume : Measure R3) S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hu2 : MemLp u 2 volume := memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hSf)
  have hu0 : ∀ x, 0 ≤ u x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have e1 : ∫ x, ‖f x‖ = ∫ x, u x * ‖f x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hfar] with x hx
    by_cases hxS : x ∈ S
    · simp [u, Set.indicator_of_mem hxS]
    · have : R + 1 < ‖x‖ := by
        simpa [S, Metric.mem_closedBall, dist_zero_right, not_le] using hxS
      simp [hx this]
  have e2 : ∫ x, u x ^ 2 = volB R := by
    have : (fun x => u x ^ 2) = S.indicator fun _ => (1 : ℝ) := by
      funext x
      by_cases hxS : x ∈ S
      · simp [u, Set.indicator_of_mem hxS]
      · simp [u, Set.indicator_of_notMem hxS]
    rw [this, integral_indicator_const _ hS, smul_eq_mul, mul_one]
    rfl
  rw [e1, ← e2]
  exact integral_mul_le_sqrt hu0 (fun _ => norm_nonneg _) hu2 hf.norm

theorem sqrt_le_of_sq_le {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c := by
  rw [Real.sqrt_le_left hc]; exact h

/-! ## Section 2: the coefficients of one medium -/

section One

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {ω : ℝ → ℝ}

theorem ae_molR_eq (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3),
      molR T (expW h) h x = ((Real.exp (2 * (h x - molH T h x)) - 1 : ℝ) : ℂ) := by
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨e1, _, _⟩
  rw [e1, expW_eq, coefR_exp]

theorem ae_molG_eq (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (m : Fin 3) :
    ∀ᵐ x ∂(volume : Measure R3), molG T (expW h) h m x =
      ((Real.exp (2 * (h x - molH T h x)) * molH T (gradComp a m) x : ℝ) : ℂ) := by
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, _, e3⟩
  rw [e3 m, expW_eq, coefG_exp T (hh.locallyIntegrable (by norm_num)),
    fderiv_molH_apply T (hh.locallyIntegrable (by norm_num)) hw]
  rfl

theorem ae_molV_eq (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) :
    ∀ᵐ x ∂(volume : Measure R3), molV T (expW h) h x =
      ((Real.exp (2 * (h x - molH T h x)) * ∑ m, molH T (gradComp a m) x ^ 2 : ℝ) : ℂ) := by
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨_, e2, _⟩
  rw [e2, expW_eq, coefV_exp T (hh.locallyIntegrable (by norm_num))]
  simp_rw [fderiv_molH_apply T (hh.locallyIntegrable (by norm_num)) hw]
  rfl

theorem abs_molH_gradComp_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hw : HasWeakGrad h a) (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) (x : R3) :
    |molH T (gradComp a m) x| ≤ B * molKap * T := by
  have hl : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hd := abs_fderiv_molH_le T hl hB x (unitE m)
  rw [invEps_eq hT, W12RefOpBound3D.norm_unitE, mul_one, fderiv_molH_apply T hl hw] at hd
  exact hd

theorem memLp_molR (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : MemLp (fun x => molR T (expW h) h x) 2 volume :=
  memLp_two_of_Linf _ (integrable_molR T hh hB hR)

theorem memLp_molG (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (m : Fin 3) :
    MemLp (fun x => molG T (expW h) h m x) 2 volume :=
  memLp_two_of_Linf _ (integrable_molG T hh hB hR m)

theorem memLp_limG (ha : MemLp a 2 volume) (m : Fin 3) : MemLp (limG a m) 2 volume :=
  Complex.ofRealCLM.comp_memLp' (memLp_gradComp ha m)

/-- `‖r_T‖₂² ≤ (18 e^{4B} ω(1/T) / T)²`. -/
theorem integral_sq_molR_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molR T (expW h) h x‖ ^ 2 ≤ (18 * Real.exp (4 * B) * ω T⁻¹ / T) ^ 2 := by
  have key := sq_mul_integral_norm_sq_molR_le_omega hh hB hR hw ha hωm hω0 hω hT
  have hT0 : 0 < T := by linarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc (∫ x, ‖molR T (expW h) h x‖ ^ 2) * T ^ 2 = T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2 :=
        mul_comm _ _
    _ ≤ 81 * (2 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2 := key
    _ = (18 * Real.exp (4 * B) * ω T⁻¹) ^ 2 := by ring

/-- **`‖r_T‖₁ ≤ √V · 18 e^{4B} ω(1/T) / T`.** -/
theorem integral_norm_molR_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molR T (expW h) h x‖ ≤ √(volB R) * (18 * Real.exp (4 * B) * ω T⁻¹ / T) := by
  have hT0 : 0 < T := by linarith
  refine (integral_norm_le_sqrt_volB (memLp_molR T hh hB hR)
    ((molCoef_far T hh hB hR).mono fun _ hx hlt => (hx hlt).1)).trans ?_
  refine mul_le_mul_of_nonneg_left (sqrt_le_of_sq_le (by have := hω0 T⁻¹; positivity)
    (integral_sq_molR_le hh hB hR hw ha hωm hω0 hω hT)) (Real.sqrt_nonneg _)

theorem integral_sq_gradComp_le (ha : MemLp a 2 volume) (m : Fin 3) :
    ∫ x, gradComp a m x ^ 2 ≤ ∫ x, ‖a x‖ ^ 2 :=
  integral_mono (memLp_gradComp ha m).integrable_sq ha.norm.integrable_sq
    fun x => sq_gradComp_le m x

theorem integral_sq_molH_gradComp_le (ha : MemLp a 2 volume) (m : Fin 3) (T : ℝ) :
    ∫ x, molH T (gradComp a m) x ^ 2 ≤ ∫ x, ‖a x‖ ^ 2 := by
  have := (memLp_molH_and_integral_sq_le T (memLp_gradComp ha m)).2
  simp only [Real.norm_eq_abs, sq_abs] at this
  exact this.trans (integral_sq_gradComp_le ha m)

/-- `‖a_m − ρ_T ⋆ a_m‖₂² ≤ ω(1/T)²` as a Bochner integral. -/
theorem integral_sq_gradComp_sub_molH_le (ha : MemLp a 2 volume) (hωm : Monotone ω)
    (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, (gradComp a m x - molH T (gradComp a m) x) ^ 2 ≤ ω T⁻¹ ^ 2 := by
  have hl := lintegral_sq_gradComp_sub_molH_le ha hωm hω0 hω m hT
  have hi : Integrable fun x => (gradComp a m x - molH T (gradComp a m) x) ^ 2 :=
    ((memLp_gradComp ha m).sub (memLp_molH_and_integral_sq_le T
      (memLp_gradComp ha m)).1).integrable_sq
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi.1]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hl

/-- The `L²` bound on `G_{T,m} − a_m`. -/
def gL2 (B : ℝ) (ω : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 * ((B * molKap) ^ 2 * (18 * Real.exp (4 * B)) ^ 2 + 1) * ω T⁻¹ ^ 2

theorem gL2_nonneg (B : ℝ) (ω : ℝ → ℝ) (T : ℝ) : 0 ≤ gL2 B ω T := by
  unfold gL2; positivity

/-- **`‖G_{T,m} − a_m‖₂² ≤ gL2`**: `G − a_m = r ∂_mH + (∂_mH − a_m)`, `|∂_mH| ≤ BκT`. -/
theorem integral_sq_molG_sub_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molG T (expW h) h m x - limG a m x‖ ^ 2 ≤ gL2 B ω T := by
  have hT0 : 0 < T := by linarith
  set c : ℝ := B * molKap * T with hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hc0 : 0 ≤ c := by have := molKap_nonneg; positivity
  have hr2 : Integrable fun x => ‖molR T (expW h) h x‖ ^ 2 :=
    (memLp_molR T hh hB hR).integrable_norm_pow (by norm_num)
  have hd2 : Integrable fun x => (gradComp a m x - molH T (gradComp a m) x) ^ 2 :=
    ((memLp_gradComp ha m).sub (memLp_molH_and_integral_sq_le T
      (memLp_gradComp ha m)).1).integrable_sq
  have hmono : ∫ x, ‖molG T (expW h) h m x - limG a m x‖ ^ 2 ≤
      ∫ x, (2 * c ^ 2 * ‖molR T (expW h) h x‖ ^ 2 +
        2 * (gradComp a m x - molH T (gradComp a m) x) ^ 2) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      ((hr2.const_mul _).add (hd2.const_mul _)) ?_
    filter_upwards [ae_molR_eq T hh hB hR, ae_molG_eq T hh hB hR hw m] with x e1 e3
    rw [e1, e3, limG, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    set E := Real.exp (2 * (h x - molH T h x))
    set u := molH T (gradComp a m) x
    have hu : |u| ≤ c := abs_molH_gradComp_le hh hB hw m hT x
    have hu2 : u ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    change (E * u - gradComp a m x) ^ 2 ≤ 2 * c ^ 2 * (E - 1) ^ 2 + 2 * (gradComp a m x - u) ^ 2
    have e : E * u - gradComp a m x = (E - 1) * u + (u - gradComp a m x) := by ring
    rw [e]
    have h1 : ((E - 1) * u + (u - gradComp a m x)) ^ 2 ≤
        2 * ((E - 1) * u) ^ 2 + 2 * (u - gradComp a m x) ^ 2 := by
      nlinarith [sq_nonneg ((E - 1) * u - (u - gradComp a m x))]
    have h2 : ((E - 1) * u) ^ 2 ≤ c ^ 2 * (E - 1) ^ 2 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
    nlinarith [sq_nonneg (u - gradComp a m x)]
  refine hmono.trans ?_
  rw [integral_add (hr2.const_mul _) (hd2.const_mul _), integral_const_mul, integral_const_mul]
  have i1 := integral_sq_molR_le hh hB hR hw ha hωm hω0 hω hT
  have i2 := integral_sq_gradComp_sub_molH_le ha hωm hω0 hω m hT
  have e : 2 * c ^ 2 * (18 * Real.exp (4 * B) * ω T⁻¹ / T) ^ 2 =
      2 * (B * molKap) ^ 2 * (18 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2 := by
    rw [hc]; field_simp
  calc 2 * c ^ 2 * (∫ x, ‖molR T (expW h) h x‖ ^ 2) +
        2 * ∫ x, (gradComp a m x - molH T (gradComp a m) x) ^ 2
      ≤ 2 * c ^ 2 * (18 * Real.exp (4 * B) * ω T⁻¹ / T) ^ 2 + 2 * ω T⁻¹ ^ 2 := by gcongr
    _ = gL2 B ω T := by rw [e, gL2]; ring

/-- `limG a m` and `limW a` vanish a.e. off `B_{R+1}`. -/
theorem ae_limG_far (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ → limG a m x = 0 := by
  filter_upwards [ae_inner_eq_zero_of_far hR (hh.locallyIntegrable (by norm_num)) hw ha
    (unitE m)] with x hx hlt
  simp [limG, hx hlt]

theorem ae_limW_far (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ → limW a x = 0 := by
  have hall : ∀ᵐ x ∂(volume : Measure R3), ∀ m : Fin 3, R + 1 < ‖x‖ →
      inner ℝ (a x) (unitE m) = 0 :=
    ae_all_iff.2 fun m => ae_inner_eq_zero_of_far hR (hh.locallyIntegrable (by norm_num)) hw ha
      (unitE m)
  filter_upwards [hall] with x hx hlt
  simp [limW, hx _ hlt]

/-- **`‖G_{T,m} − a_m‖₁ ≤ √V √gL2`.** -/
theorem integral_norm_molG_sub_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molG T (expW h) h m x - limG a m x‖ ≤ √(volB R) * √(gL2 B ω T) := by
  have hfar : ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ →
      molG T (expW h) h m x - limG a m x = 0 := by
    filter_upwards [molCoef_far T hh hB hR, ae_limG_far hh hR hw ha m] with x h1 h2 hlt
    rw [(h1 hlt).2.2 m, h2 hlt, sub_zero]
  refine (integral_norm_le_sqrt_volB ((memLp_molG T hh hB hR m).sub (memLp_limG ha m))
    hfar).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (integral_sq_molG_sub_le_omega hh hB hR hw ha hωm hω0 hω m hT)) (Real.sqrt_nonneg _)

/-- **`‖V_T − |a|²‖₁ ≤ 3 (18 Bκ e^{4B} + 2) √A ω(1/T)`**:
`V − |a|² = ∑ₘ (r (∂ₘH)² + (∂ₘH − aₘ)(∂ₘH + aₘ))`, `|∂ₘH| ≤ BκT`, Cauchy–Schwarz. -/
theorem integral_norm_molV_sub_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ x, ‖molV T (expW h) h x - limW a x‖ ≤
      3 * (18 * B * molKap * Real.exp (4 * B) + 2) * √(∫ y, ‖a y‖ ^ 2) * ω T⁻¹ := by
  have hT0 : 0 < T := by linarith
  set A := ∫ y, ‖a y‖ ^ 2 with hA
  clear_value A
  set c : ℝ := B * molKap * T with hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hκ := molKap_nonneg
  have hc0 : 0 ≤ c := by positivity
  have hH2 : ∀ m, MemLp (molH T (gradComp a m)) 2 volume := fun m =>
    (memLp_molH_and_integral_sq_le T (memLp_gradComp ha m)).1
  have hr2 : MemLp (fun x => ‖molR T (expW h) h x‖) 2 volume := (memLp_molR T hh hB hR).norm
  set P : Fin 3 → R3 → ℝ := fun m x => ‖molR T (expW h) h x‖ * |molH T (gradComp a m) x|
  set Q : Fin 3 → R3 → ℝ := fun m x =>
    |molH T (gradComp a m) x - gradComp a m x| * |molH T (gradComp a m) x + gradComp a m x|
  have hP : ∀ m, Integrable (P m) := fun m =>
    MemLp.integrable_mul (p := 2) (q := 2) hr2 (hH2 m).abs
  have hQ : ∀ m, Integrable (Q m) := fun m =>
    MemLp.integrable_mul (p := 2) (q := 2) ((hH2 m).sub (memLp_gradComp ha m)).abs
      ((hH2 m).add (memLp_gradComp ha m)).abs
  have hPd : ∀ m x, P m x = ‖molR T (expW h) h x‖ * |molH T (gradComp a m) x| := fun _ _ => rfl
  have hQd : ∀ m x, Q m x = |molH T (gradComp a m) x - gradComp a m x| *
      |molH T (gradComp a m) x + gradComp a m x| := fun _ _ => rfl
  clear_value P Q
  have hmono : ∫ x, ‖molV T (expW h) h x - limW a x‖ ≤ ∫ x, ∑ m, (c * P m x + Q m x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun m _ => ((hP m).const_mul c).add (hQ m)) ?_
    filter_upwards [ae_molR_eq T hh hB hR, ae_molV_eq T hh hB hR hw] with x e1 e2
    rw [e2, limW, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [hPd, hQd, e1, Complex.norm_real, Real.norm_eq_abs]
    set E := Real.exp (2 * (h x - molH T h x))
    have e : E * ∑ m, molH T (gradComp a m) x ^ 2 - ∑ m, (inner ℝ (a x) (unitE m)) ^ 2 =
        ∑ m, ((E - 1) * molH T (gradComp a m) x ^ 2 +
          (molH T (gradComp a m) x - gradComp a m x) *
            (molH T (gradComp a m) x + gradComp a m x)) := by
      simp only [gradComp, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    change |E * ∑ m, molH T (gradComp a m) x ^ 2 - ∑ m, (inner ℝ (a x) (unitE m)) ^ 2| ≤ _
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_mul _ _)))
    have hu : |molH T (gradComp a m) x| ≤ c := abs_molH_gradComp_le hh hB hw m hT x
    rw [abs_mul, sq, abs_mul]
    calc |E - 1| * (|molH T (gradComp a m) x| * |molH T (gradComp a m) x|) ≤
        |E - 1| * (c * |molH T (gradComp a m) x|) := by gcongr
      _ = c * (|E - 1| * |molH T (gradComp a m) x|) := by ring
  refine hmono.trans ?_
  rw [integral_finsetSum (f := fun m x => c * P m x + Q m x) _
    fun m _ => ((hP m).const_mul c).add (hQ m)]
  have bP : ∀ m, ∫ x, P m x ≤ 18 * Real.exp (4 * B) * ω T⁻¹ / T * √A := by
    intro m
    simp only [hPd]
    refine (integral_mul_le_sqrt (fun _ => norm_nonneg _) (fun _ => abs_nonneg _) hr2
      (hH2 m).abs).trans ?_
    refine mul_le_mul (sqrt_le_of_sq_le (by have := hω0 T⁻¹; positivity)
      (integral_sq_molR_le hh hB hR hw ha hωm hω0 hω hT)) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (by have := hω0 T⁻¹; positivity)
    simp only [sq_abs]
    exact hA ▸ integral_sq_molH_gradComp_le ha m T
  have bQ : ∀ m, ∫ x, Q m x ≤ ω T⁻¹ * (2 * √A) := by
    intro m
    simp only [hQd]
    refine (integral_mul_le_sqrt (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      ((hH2 m).sub (memLp_gradComp ha m)).abs ((hH2 m).add (memLp_gradComp ha m)).abs).trans ?_
    have hA0 : 0 ≤ A := hA ▸ integral_nonneg fun _ => sq_nonneg _
    refine mul_le_mul (sqrt_le_of_sq_le (hω0 _) ?_) ?_ (Real.sqrt_nonneg _) (hω0 _)
    · simp only [sq_abs]
      have := integral_sq_gradComp_sub_molH_le ha hωm hω0 hω m hT
      refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) this
      simp only [Pi.sub_apply]; ring
    · have h4 : ∫ x, |molH T (gradComp a m) x + gradComp a m x| ^ 2 ≤ 4 * A := by
        simp only [sq_abs]
        have i1 : ∫ x, molH T (gradComp a m) x ^ 2 ≤ A := hA ▸ integral_sq_molH_gradComp_le ha m T
        have i2 : ∫ x, gradComp a m x ^ 2 ≤ A := hA ▸ integral_sq_gradComp_le ha m
        have hi1 := (hH2 m).integrable_sq
        have hi2 := (memLp_gradComp ha m).integrable_sq
        have hs := (hi1.add hi2).add (hi1.add hi2)
        have hle : ∫ x, (molH T (gradComp a m) x + gradComp a m x) ^ 2 ≤
            ∫ x, ((molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2) +
              (molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2)) :=
          integral_mono ((hH2 m).add (memLp_gradComp ha m)).integrable_sq hs fun x => by
            nlinarith [sq_nonneg (molH T (gradComp a m) x - gradComp a m x)]
        have e2 : ∫ x, (molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2) =
            (∫ x, molH T (gradComp a m) x ^ 2) + ∫ x, gradComp a m x ^ 2 := integral_add hi1 hi2
        have e1 : ∫ x, ((molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2) +
              (molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2)) =
            (∫ x, (molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2)) +
              ∫ x, (molH T (gradComp a m) x ^ 2 + gradComp a m x ^ 2) :=
          integral_add (hi1.add hi2) (hi1.add hi2)
        rw [e1, e2] at hle
        linarith
      calc √(∫ x, |molH T (gradComp a m) x + gradComp a m x| ^ 2) ≤ √(4 * A) := Real.sqrt_le_sqrt h4
        _ = 2 * √A := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
  calc ∑ m, ∫ x, (c * P m x + Q m x)
      ≤ ∑ _m : Fin 3, (c * (18 * Real.exp (4 * B) * ω T⁻¹ / T * √A) + ω T⁻¹ * (2 * √A)) := by
        gcongr with m
        rw [integral_add ((hP m).const_mul c) (hQ m), integral_const_mul]
        gcongr
        · exact bP m
        · exact bQ m
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
        field_simp
        ring

theorem integral_norm_limG_le (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    ∫ x, ‖limG a m x‖ ≤ √(volB R) * √(∫ y, ‖a y‖ ^ 2) := by
  refine (integral_norm_le_sqrt_volB (memLp_limG ha m) (ae_limG_far hh hR hw ha m)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  simp only [limG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact integral_sq_gradComp_le ha m

theorem integral_norm_limW_le (ha : MemLp a 2 volume) :
    ∫ x, ‖limW a x‖ ≤ 3 * ∫ y, ‖a y‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_limW ha).norm (ha.norm.integrable_sq.const_mul 3) fun x => ?_
  simp only [limW, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ m, (inner ℝ (a x) (unitE m)) ^ 2 ≤ ∑ _m : Fin 3, ‖a x‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => sq_gradComp_le m x
    _ = 3 * ‖a x‖ ^ 2 := by simp

/-- **The explicit kernel error of one medium** (`A = ‖a‖₂²`, `V = |B_{R+1}|`). -/
def kerOmega (B R A : ℝ) (ω : ℝ → ℝ) (ρ T : ℝ) : ℝ :=
  kerErr ρ T (√(volB R) * (18 * Real.exp (4 * B) * ω T⁻¹ / T)) (3 * (√(volB R) * √(gL2 B ω T)))
    (3 * (18 * B * molKap * Real.exp (4 * B) + 2) * √A * ω T⁻¹) (|R| + 1)
    (3 * (√(volB R) * √A)) (3 * A)

/-- **One medium**: the uniform kernel bound with the explicit error `kerOmega`. -/
theorem norm_freeKerQ_mol_sub_le (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {ρ T : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hρT : ρ ≤ T) :
    ∀ lam ∈ Set.Ioc 0 ρ, ∀ τ ∈ Set.Icc T (2 * T), ∀ (F : HabFrame) (e3 : R3), ‖e3‖ = 1 →
      inner ℝ F.e1 e3 = 0 → inner ℝ F.e2 e3 = 0 → ∀ θ : ℝ,
        ‖freeKerQ τ F e3 (fun x => molR T (expW h) h x) (fun x => molV T (expW h) h x)
            (fun m x => molG T (expW h) h m x) (circMap (lam / τ) θ) θ -
          symK (fun _ => 0) (limW a) (limG a) (lam • circB' F e3 θ)‖ ≤
          kerOmega B R (∫ y, ‖a y‖ ^ 2) ω ρ T := by
  intro lam hlam τ hτ F e3 he3 h13 h23 θ
  have hT0 : 0 < T := by linarith
  have hS : R + 1 ≤ |R| + 1 := by linarith [le_abs_self R]
  have hwS : ∀ᵐ x ∂(volume : Measure R3), |R| + 1 < ‖x‖ → limW a x = 0 := by
    filter_upwards [ae_limW_far hh hR hw ha] with x hx hlt using hx (hS.trans_lt hlt)
  have hgS : ∀ m, ∀ᵐ x ∂(volume : Measure R3), |R| + 1 < ‖x‖ → limG a m x = 0 := fun m => by
    filter_upwards [ae_limG_far hh hR hw ha m] with x hx hlt using hx (hS.trans_lt hlt)
  have key := rotKernel_uniform_bound (integrable_molR T hh hB hR) (integrable_molV T hh hB hR)
    (integrable_molG T hh hB hR) (integrable_limW ha) (integrable_limG hh hR hw ha)
    (by positivity) hwS hgS hρ hρT lam hlam τ hτ F e3 he3 h13 h23 θ
  refine key.trans ?_
  have er := integral_norm_molR_le_omega hh hB hR hw ha hωm hω0 hω hT
  have eG : ∑ m, ∫ x, ‖molG T (expW h) h m x - limG a m x‖ ≤
      3 * (√(volB R) * √(gL2 B ω T)) := by
    calc _ ≤ ∑ _m : Fin 3, √(volB R) * √(gL2 B ω T) := Finset.sum_le_sum fun m _ =>
          integral_norm_molG_sub_le_omega hh hB hR hw ha hωm hω0 hω m hT
      _ = _ := by simp
  have eV := integral_norm_molV_sub_le_omega hh hB hR hw ha hωm hω0 hω hT
  have eLg : ∑ m, ∫ x, ‖limG a m x‖ ≤ 3 * (√(volB R) * √(∫ y, ‖a y‖ ^ 2)) := by
    calc _ ≤ ∑ _m : Fin 3, √(volB R) * √(∫ y, ‖a y‖ ^ 2) := Finset.sum_le_sum fun m _ =>
          integral_norm_limG_le hh hR hw ha m
      _ = _ := by simp
  have eLw := integral_norm_limW_le ha
  unfold kerOmega kerErr symLip
  have hS0 : 0 ≤ |R| + 1 := by positivity
  gcongr

end One

/-! ## Section 3: the difference kernel (SB2's `hK`) -/

section Two

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ} {ω₁ ω₂ : ℝ → ℝ}

/-- **SB2's hypothesis `hK`, explicit** (Q10): for `1 ≤ T` and `0 < ρ ≤ T`, uniformly in
`λ ∈ (0, ρ]`, `τ ∈ [T, 2T]`, frames and `θ`, the difference kernel on the rotation graphs is
within `kerOmega₁ + kerOmega₂` of the limit symbol at `λ b'(θ)`. -/
theorem norm_kerQT_sub_limSym_le (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {ρ T : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hρT : ρ ≤ T) :
    ∀ lam ∈ Set.Ioc 0 ρ, ∀ τ ∈ Set.Icc T (2 * T), ∀ (F : HabFrame) (e3 : R3), ‖e3‖ = 1 →
      inner ℝ F.e1 e3 = 0 → inner ℝ F.e2 e3 = 0 → ∀ θ : ℝ,
        ‖kerQT h₁ h₂ T τ F e3 (circMap (lam / τ) θ) θ - limSym a₁ a₂ (lam • circB' F e3 θ)‖ ≤
          kerOmega B R (∫ y, ‖a₁ y‖ ^ 2) ω₁ ρ T + kerOmega B R (∫ y, ‖a₂ y‖ ^ 2) ω₂ ρ T := by
  intro lam hlam τ hτ F e3 he3 h13 h23 θ
  have e1 := norm_freeKerQ_mol_sub_le hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hρ hρT lam hlam τ hτ
    F e3 he3 h13 h23 θ
  have e2 := norm_freeKerQ_mol_sub_le hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hρ hρT lam hlam τ hτ
    F e3 he3 h13 h23 θ
  rw [kerQT, limSym]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add e1 e2))
  congr 1
  ring

end Two

end MathlibExt.Analysis.Scattering.W12StabKernelRate3D
