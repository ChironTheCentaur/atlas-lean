/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabSmoothing3D
public import MathlibExt.Analysis.Scattering.W12TraceDecayRates3D

/-!
# Explicit rank-count rate for stability of the 3D `W^{1,2}` Calderón problem (SB3, slice 1)

CAL-STAB-ROUGH-W12-3D, rung SB3 (paper `PAPER_STABILITY.md`, §4: Q1, Q2 = Lemma U, Q5). RC1's
qualitative uniqueness proof (#1322) bounds the rank count `K(T, τ) ≤ T k(T)` with an explicit
`k(T) = kRate` built from three scalars per medium: `T² ‖r_T‖₂²`, `Γ_T(qSrc)` and `‖V_b‖₁`,
and shows `k(T) → 0` by dominated convergence. Under an `L²` modulus `ω` of the weak gradient `a`
(`∫ ‖a(· − z) − a‖² ≤ ω(|z|)²`, `ω` monotone, `ω ≥ 0`), this file makes two of the three
explicit.

* `sq_mul_integral_norm_sq_molR_le_omega` (Q1 → `τ‖r‖`):
  `T² ‖r_T‖₂² ≤ 81 (2e^{4B})² ω(1/T)²`.
* `setIntegral_sq_molH_gradComp_le`: Lemma U for one derivative `∂_m H_T = ρ_T ⋆ a_m` at a
  second scale `T' ≥ 1`:
  `∫_{λ ≤ (∂_m H)²} (∂_m H)² ≤ 4(ω(1/T)² + ω(1/T')²) + 2 T'³ ‖ρ₁‖₂² ‖a‖₂⁴ / λ`.
* `integral_molVb_le_omega` (Q2): `‖V_b‖₁ = ‖(V_T − T)⁺‖₁ ≤ vbOmega`, i.e.
  `≤ 12 e^{4B} (ω(1/T)² + ω(1/T')²) + 18 e^{8B} T'³ ‖ρ₁‖₂² ‖a‖₂⁴ / T`.
* `kRate_le_kRateOmega`, `Kmol_le_omega` (Q5): `K(T, τ) ≤ T · kRateOmega` on `[T, 2T]`, where
  `kRateOmega` is `kRate` with those two scalars replaced by the explicit bounds; the `Γ_T(qSrc)`
  terms are kept as in `kRate` (slice 2: Q3/Q4).

Status: PARTIAL (SB3 slice 1). Open in SB3: explicit `Γ_T(qSrc)` (Q3, Q4) and the `L¹` limits
(Q10).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabRank3D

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
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MeasureTheory Filter
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.W12StabSmoothing3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ} {ω : ℝ → ℝ}

/-! ## Section 1: `T² ‖r_T‖₂²` (Q1) -/

/-- **`T² ‖r_T‖₂² ≤ 81 (2e^{4B})² ω(1/T)²`**: explicit form of
`tendsto_sq_mul_integral_norm_sq_molR`. -/
theorem sq_mul_integral_norm_sq_molR_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T : ℝ} (hT : 1 ≤ T) :
    T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2 ≤
      81 * (2 * Real.exp (4 * B)) ^ 2 * ω T⁻¹ ^ 2 := by
  set c : ℝ := (2 * Real.exp (4 * B)) ^ 2
  have hc : 0 ≤ c := by positivity
  have hi : Integrable (fun x => c * (h x - molH T h x) ^ 2) := by
    have hm : MemLp (fun x => h x - molH T h x) 2 volume :=
      hh.sub (memLp_molH_and_integral_sq_le T hh).1
    exact (hm.integrable_sq).const_mul c
  have hle : ∫ x, ‖molR T (expW h) h x‖ ^ 2 ≤ c * ∫ x, (h x - molH T h x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hi ?_
    filter_upwards [norm_molR_ae_le T hh hB hR] with x hx
    have h0 : 0 ≤ ‖molR T (expW h) h x‖ := norm_nonneg _
    calc ‖molR T (expW h) h x‖ ^ 2 ≤ (2 * Real.exp (4 * B) * |h x - molH T h x|) ^ 2 :=
          pow_le_pow_left₀ h0 hx 2
      _ = c * (h x - molH T h x) ^ 2 := by rw [mul_pow, sq_abs]
  have key := sq_mul_integral_sq_sub_molH_le_omega hh hw ha hωm hω0 hω hT
  calc T ^ 2 * ∫ x, ‖molR T (expW h) h x‖ ^ 2
        ≤ T ^ 2 * (c * ∫ x, (h x - molH T h x) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c * (T ^ 2 * ∫ x, (h x - molH T h x) ^ 2) := by ring
    _ ≤ c * (81 * ω T⁻¹ ^ 2) := mul_le_mul_of_nonneg_left key hc
    _ = 81 * c * ω T⁻¹ ^ 2 := by ring

/-! ## Section 2: Lemma U for one derivative of `H_T` -/

/-- The `m`-th component `a_m = ⟪a, e_m⟫` of the weak gradient. -/
def gradComp (a : R3 → R3) (m : Fin 3) : R3 → ℝ := fun y => inner ℝ (a y) (unitE m)

theorem memLp_gradComp (ha : MemLp a 2 volume) (m : Fin 3) : MemLp (gradComp a m) 2 volume :=
  ha.inner_const _

theorem sq_gradComp_le (m : Fin 3) (y : R3) : gradComp a m y ^ 2 ≤ ‖a y‖ ^ 2 := by
  have := sq_inner_single_sub_le (a y) 0 m
  simpa [gradComp, unitE] using this

/-- A component has the modulus of `a`. -/
theorem lintegral_sq_gradComp_sub_le
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) (z : R3) :
    ∫⁻ x, ENNReal.ofReal ((gradComp a m (x - z) - gradComp a m x) ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2) :=
  (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sq_inner_single_sub_le _ _ m)).trans (hω z)

/-- `‖a_m − ρ_T ⋆ a_m‖₂² ≤ ω(1/T)²` for `T ≥ 1`. -/
theorem lintegral_sq_gradComp_sub_molH_le (ha : MemLp a 2 volume) (hωm : Monotone ω)
    (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ x, ENNReal.ofReal ((gradComp a m x - molH T (gradComp a m) x) ^ 2) ≤
      ENNReal.ofReal (ω T⁻¹ ^ 2) :=
  lintegral_sq_sub_molH_le_translate T (memLp_gradComp ha m) fun z hz =>
    (lintegral_sq_gradComp_sub_le hω m z).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hω0 _) (hωm (hz.trans (molEps_eq T hT).le)) 2))

theorem two_mul_ofReal (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- **Lemma U for `∂_m H_T = ρ_T ⋆ a_m`**, with a free second scale `T' ≥ 1`:
`∫_{λ ≤ (ρ_T ⋆ a_m)²} (ρ_T ⋆ a_m)² ≤ 4 (ω(1/T)² + ω(1/T')²) + 2 T'³ ‖ρ₁‖₂² ‖a‖₂² · ‖a‖₂² / λ`. -/
theorem setIntegral_sq_molH_gradComp_le (ha : MemLp a 2 volume) (hωm : Monotone ω)
    (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    (m : Fin 3) {T T' lam : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') (hlam : 0 < lam) :
    ∫ x in {x | lam ≤ molH T (gradComp a m) x ^ 2}, molH T (gradComp a m) x ^ 2 ≤
      4 * (ω T⁻¹ ^ 2 + ω T'⁻¹ ^ 2) +
        2 * (T' ^ 3 * (∫ y, molKer 1 y ^ 2) * (∫ y, ‖a y‖ ^ 2)) * (∫ y, ‖a y‖ ^ 2) / lam := by
  set f := gradComp a m with hf
  have hfm : MemLp f 2 volume := memLp_gradComp ha m
  set g := molH T f with hg
  set φ := molH T' f with hφ
  set A := ∫ y, ‖a y‖ ^ 2 with hA
  set c₁ := ∫ y : R3, molKer 1 y ^ 2 with hc₁
  set k := T' ^ 3 * c₁ * A with hk
  have hT'0 : 0 < T' := by linarith
  have hA0 : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hc₁0 : 0 ≤ c₁ := integral_nonneg fun _ => by positivity
  have hk0 : 0 ≤ k := by positivity
  have hfA : ∫ y, f y ^ 2 ≤ A :=
    integral_mono hfm.integrable_sq ha.norm.integrable_sq fun y => sq_gradComp_le m y
  have hφb : ∀ x, ‖φ x‖ ≤ Real.sqrt k := fun x => by
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have h1 := sq_molH_le T' hfm x
    rw [integral_sq_molKer T', molEps_eq T' hT', inv_inv] at h1
    calc φ x ^ 2 ≤ T' ^ 3 * c₁ * ∫ y, f y ^ 2 := h1
      _ ≤ k := by rw [hk]; gcongr
  have hgc : Continuous g := continuous_molH' T hfm
  have hU := setLIntegral_sq_le_of_bounded (μ := volume) hgc.aestronglyMeasurable hφb hlam
  simp only [Real.norm_eq_abs, sq_abs] at hU
  rw [Real.sq_sqrt hk0] at hU
  -- the two mollifier gaps
  have hgf : ∫⁻ x, ENNReal.ofReal ((g x - φ x) ^ 2) ≤
      2 * ENNReal.ofReal (ω T⁻¹ ^ 2) + 2 * ENNReal.ofReal (ω T'⁻¹ ^ 2) := by
    have e1 : ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ≤ ENNReal.ofReal (ω T⁻¹ ^ 2) :=
      lintegral_sq_gradComp_sub_molH_le ha hωm hω0 hω m hT
    have e2 : ∫⁻ x, ENNReal.ofReal ((f x - φ x) ^ 2) ≤ ENNReal.ofReal (ω T'⁻¹ ^ 2) :=
      lintegral_sq_gradComp_sub_molH_le ha hωm hω0 hω m hT'
    have hpt : ∀ x, ENNReal.ofReal ((g x - φ x) ^ 2) ≤
        2 * ENNReal.ofReal ((f x - g x) ^ 2) + 2 * ENNReal.ofReal ((f x - φ x) ^ 2) := fun x => by
      rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f x - φ x + (f x - g x))])
    have hm1 : AEMeasurable (fun x => 2 * ENNReal.ofReal ((f x - g x) ^ 2)) volume :=
      ((hfm.aestronglyMeasurable.aemeasurable.sub hgc.aemeasurable).pow_const
        2).ennreal_ofReal.const_mul 2
    calc ∫⁻ x, ENNReal.ofReal ((g x - φ x) ^ 2)
        ≤ ∫⁻ x, (2 * ENNReal.ofReal ((f x - g x) ^ 2) + 2 * ENNReal.ofReal ((f x - φ x) ^ 2)) :=
          lintegral_mono hpt
      _ ≤ _ := by
          rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          gcongr
  -- the mass of `g`
  have hgL := memLp_molH_and_integral_sq_le T hfm
  have hgi : Integrable fun x => g x ^ 2 := hgL.1.integrable_sq
  have hg2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hfA)
    simpa only [Real.norm_eq_abs, sq_abs] using hgL.2
  -- the set integral as a lintegral
  set S := {x | lam ≤ g x ^ 2} with hS
  have hSI : ENNReal.ofReal (∫ x in S, g x ^ 2) = ∫⁻ x in S, ENNReal.ofReal (g x ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hgi.integrableOn
      (Eventually.of_forall fun x => sq_nonneg _)
  have hω1 : 0 ≤ ω T⁻¹ ^ 2 := sq_nonneg _
  have hω2 : 0 ≤ ω T'⁻¹ ^ 2 := sq_nonneg _
  have hfin : 2 * (2 * ENNReal.ofReal (ω T⁻¹ ^ 2) + 2 * ENNReal.ofReal (ω T'⁻¹ ^ 2)) +
      2 * ENNReal.ofReal k * (ENNReal.ofReal A / ENNReal.ofReal lam) =
      ENNReal.ofReal (4 * (ω T⁻¹ ^ 2 + ω T'⁻¹ ^ 2) + 2 * k * A / lam) := by
    rw [two_mul_ofReal (ω T⁻¹ ^ 2), two_mul_ofReal (ω T'⁻¹ ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul_ofReal,
      ← ENNReal.ofReal_div_of_pos hlam, mul_assoc (2 : ℝ≥0∞), ← ENNReal.ofReal_mul hk0,
      two_mul_ofReal (k * (A / lam)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have key : ENNReal.ofReal (∫ x in S, g x ^ 2) ≤
      ENNReal.ofReal (4 * (ω T⁻¹ ^ 2 + ω T'⁻¹ ^ 2) + 2 * k * A / lam) := by
    rw [hSI, ← hfin]
    refine hU.trans ?_
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-! ## Section 3: `‖V_b‖₁` (Q2) -/

/-- The explicit bound on `‖V_b‖₁ = ‖(V_T − T)⁺‖₁`, at a second scale `T'`
(`A = ‖a‖₂²`). -/
def vbOmega (B A : ℝ) (ω : ℝ → ℝ) (T T' : ℝ) : ℝ :=
  12 * Real.exp (4 * B) * (ω T⁻¹ ^ 2 + ω T'⁻¹ ^ 2) +
    18 * Real.exp (4 * B) ^ 2 * (T' ^ 3 * (∫ y : R3, molKer 1 y ^ 2) * A ^ 2) / T

/-- **`‖V_b‖₁ ≤ vbOmega`** (Q2, explicit form of `tendsto_integral_molVb`). -/
theorem integral_molVb_le_omega (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume)
    (hωm : Monotone ω) (hω0 : ∀ t, 0 ≤ ω t)
    (hω : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a (x - z) - a x‖ ^ 2) ≤
      ENNReal.ofReal (ω ‖z‖ ^ 2))
    {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') :
    ∫ x, molVb T h hh B x ≤ vbOmega B (∫ y, ‖a y‖ ^ 2) ω T T' := by
  set E := Real.exp (4 * B) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hT0 : 0 < T := by linarith
  set lam := T / (3 * E) with hlamdef
  have hlam : 0 < lam := by positivity
  have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  set g : Fin 3 → R3 → ℝ := fun m => molH T (gradComp a m) with hgdef
  have hgc : ∀ m, Continuous (g m) := fun m => continuous_molH' T (memLp_gradComp ha m)
  set S : Fin 3 → Set R3 := fun m => {x | lam ≤ g m x ^ 2} with hSdef
  have hSm : ∀ m, MeasurableSet (S m) := fun m =>
    measurableSet_le measurable_const ((hgc m).measurable.pow_const 2)
  have hfd : ∀ x m, fderiv ℝ (molH T h) x (unitE m) = g m x := fun x m =>
    fderiv_molH_apply T hloc hw x (unitE m)
  set I : Fin 3 → R3 → ℝ := fun m => (S m).indicator (fun x => g m x ^ 2) with hIdef
  have hI0 : ∀ m x, 0 ≤ I m x := fun m x => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hIi : ∀ m, Integrable (I m) := fun m =>
    (memLp_molH_and_integral_sq_le T (memLp_gradComp ha m)).1.integrable_sq.indicator (hSm m)
  have hpt : ∀ᵐ x ∂(volume : Measure R3), molVb T h hh B x ≤ E * ∑ m, I m x := by
    filter_upwards [molVb_ae hT hh hB] with x hx
    rw [hx]
    have hind : ∀ m, g m x ^ 2 ≤ I m x + lam := fun m => by
      by_cases hm : x ∈ S m
      · rw [hIdef]; simp only; rw [indicator_of_mem hm]; linarith
      · rw [hIdef]; simp only; rw [indicator_of_notMem hm]
        simp only [hSdef, Set.mem_ofPred_eq, not_le] at hm; linarith
    have hsum : ∑ m, g m x ^ 2 ≤ ∑ m, I m x + 3 * lam := by
      have := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin 3))) => hind m
      rw [Finset.sum_add_distrib] at this
      simpa using this
    have hV : molVr T h x ≤ E * ∑ m, g m x ^ 2 := by
      unfold molVr
      simp_rw [hfd x]
      exact mul_le_mul_of_nonneg_right (exp_two_sub_le hB T x)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : E * (3 * lam) = T := by rw [hlamdef]; field_simp
    have hIs : 0 ≤ ∑ m, I m x := Finset.sum_nonneg fun m _ => hI0 m x
    refine max_le ?_ (by positivity)
    nlinarith
  have hRi : Integrable fun x => E * ∑ m, I m x :=
    (integrable_finsetSum _ fun m _ => hIi m).const_mul E
  have h1 : ∫ x, molVb T h hh B x ≤ ∫ x, E * ∑ m, I m x :=
    integral_mono_ae (integrable_molVb hT hh hB hR) hRi hpt
  have h2 : ∫ x, E * ∑ m, I m x = E * ∑ m, ∫ x in S m, g m x ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun m _ => hIi m]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    exact integral_indicator (hSm m)
  set bd : ℝ := 4 * (ω T⁻¹ ^ 2 + ω T'⁻¹ ^ 2) +
    2 * (T' ^ 3 * (∫ y : R3, molKer 1 y ^ 2) * (∫ y, ‖a y‖ ^ 2)) * (∫ y, ‖a y‖ ^ 2) / lam
    with hbd
  have h3 : ∀ m, ∫ x in S m, g m x ^ 2 ≤ bd := fun m =>
    setIntegral_sq_molH_gradComp_le ha hωm hω0 hω m hT hT' hlam
  have h4 : E * ∑ m, ∫ x in S m, g m x ^ 2 ≤ E * (3 * bd) := by
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    calc ∑ m, ∫ x in S m, g m x ^ 2 ≤ ∑ _m : Fin 3, bd := Finset.sum_le_sum fun m _ => h3 m
      _ = 3 * bd := by simp
  refine h1.trans (h2 ▸ h4.trans (le_of_eq ?_))
  rw [hbd, hlamdef, vbOmega]
  field_simp
  ring

/-! ## Section 4: the rank count (Q5) -/

/-- `kRate` with `T² ‖r_T‖₂²` and `‖V_b‖₁` replaced by their explicit bounds (`A_j = ‖a_j‖₂²`,
moduli `ω_j`, second scale `T'`); the `Γ_T(qSrc)` terms are kept. -/
def kRateOmega (B : ℝ) (h₁ h₂ : R3 → ℝ) (A₁ A₂ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (T T' : ℝ) : ℝ :=
  max 0 ((3 * (C₁ (molRad B) * 8 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω₁ T⁻¹ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁))).toReal) +
      3 * (C₁ (molRad B) * 8 * (81 * (2 * Real.exp (4 * B)) ^ 2 * ω₂ T⁻¹ ^ 2) +
        C₂ (molRad B) * 2 * (gammaW T (qSrc (molVg T h₂) (molG T (expW h₂) h₂))).toReal)) /
      molDelta B +
    4 * (2 * ballE (molRad B) / (8 * π ^ 3) *
      (vbOmega B A₁ ω₁ T T' + vbOmega B A₂ ω₂ T T')) / molDelta' B)

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {ω₁ ω₂ : ℝ → ℝ}

/-- **`k(T) ≤ kRateOmega`**. -/
theorem kRate_le_kRateOmega (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') :
    kRate B h₁ h₂ hh₁ hh₂ T ≤
      kRateOmega B h₁ h₂ (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' := by
  have hR0 : 0 ≤ molRad B := by linarith [one_le_molRad hB₁]
  have c1 : 0 ≤ C₁ (molRad B) := by have := bodyC_nonneg hR0; unfold C₁; positivity
  have hE : 0 ≤ ballE (molRad B) := by unfold ballE; positivity
  have hδ := molDelta_pos B
  have hδ' := molDelta'_pos B
  have x₁ := sq_mul_integral_norm_sq_molR_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT
  have x₂ := sq_mul_integral_norm_sq_molR_le_omega hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT
  have v₁ := integral_molVb_le_omega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁ hT hT'
  have v₂ := integral_molVb_le_omega hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hT'
  unfold kRate kRateOmega
  gcongr

/-- **The explicit rank count** `K(T, τ) ≤ T · kRateOmega` on `[T, 2T]` (Q5). -/
theorem Kmol_le_omega (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B)
    (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0) (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hωm₁ : Monotone ω₁) (hω0₁ : ∀ t, 0 ≤ ω₁ t)
    (hω₁ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₁ (x - z) - a₁ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₁ ‖z‖ ^ 2))
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B)
    (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0) (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (hωm₂ : Monotone ω₂) (hω0₂ : ∀ t, 0 ≤ ω₂ t)
    (hω₂ : ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖a₂ (x - z) - a₂ x‖ ^ 2) ≤
      ENNReal.ofReal (ω₂ ‖z‖ ^ 2))
    {T T' τ : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') (hτ : τ ∈ Icc T (2 * T))
    (hf₁ : gammaW T (qSrc (molVg T h₁) (molG T (expW h₁) h₁)) ≠ ⊤)
    (hf₂ : gammaW T (qSrc (molVg T h₂) (molG T (expW h₂) h₂)) ≠ ⊤) :
    Kmol B h₁ h₂ hh₁ hh₂ T τ ≤
      T * kRateOmega B h₁ h₂ (∫ y, ‖a₁ y‖ ^ 2) (∫ y, ‖a₂ y‖ ^ 2) ω₁ ω₂ T T' :=
  (Kmol_le hh₁ hh₂ hB₁ hB₂ (by linarith) hτ hf₁ hf₂).trans
    (mul_le_mul_of_nonneg_left (kRate_le_kRateOmega hh₁ hB₁ hR₁ hw₁ ha₁ hωm₁ hω0₁ hω₁
      hh₂ hB₂ hR₂ hw₂ ha₂ hωm₂ hω0₂ hω₂ hT hT') (by linarith))

end MathlibExt.Analysis.Scattering.W12StabRank3D
