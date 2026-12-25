/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
public import MathlibExt.Analysis.Scattering.W12CalderonCapstone3D

/-!
# RC1 PT4f-5b: `W12TraceDecay` for the mollified family, and Theorem 1.4 (`n = 3`)

Status: DONE (PT4f-5b).

* `trNormQT_le_frameA`: the per-frame bound `‖Q_T‖₁ ≤ frameA + 2 √K √M_A`.
* `w12TraceDecay_of_equalDtN`: equal DtN maps give `W12TraceDecay` (Lemma 3.2's conclusion).
* `calderon_w12`: **Theorem 1.4 (`n = 3`)**, two `W^{1,2}` conductivities with equal DtN maps on a
  box of side `L ≥ 2(R+2)` are equal a.e.

The per-frame bound `trNormQT_le_frameA` instantiates `trNormQT_le_of_packages_split` at the
mollified family `γ = e^{2h}`, `χ = χ_T(h)` of two media with equal (measurable, anisotropic,
box) Dirichlet-to-Neumann maps, with the fixed constants of `exists_tailPackage_mol`, the free
response split `Q_T = Q_A + Q_B` at a potential `φ`, and the source Bessel bounds in `srcHS` form.

## References
* arXiv 2612.17170v3, Theorem 1.4 and the proof of Lemma 3.2 (trace estimate).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D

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

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

open MathlibExt.Analysis.Scattering.W12TraceDecayRates3D
open MathlibExt.Analysis.Scattering.W12FTWindow3D
open MathlibExt.Analysis.Scattering.W12FTKernel3D
open MathlibExt.Analysis.Scattering.W12PointMassTrace3D
open MathlibExt.Analysis.Scattering.W12TraceAverage3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12WindowMajorant3D
open MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
open MathlibExt.Analysis.Scattering.W12MollifiedRates3D
open MathlibExt.Analysis.Scattering.W12MollifiedRate3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D


/-! ## Section 1: scalar facts -/

/-- `(√a + √s)(√b + √s) ≤ a + b + 2s`. -/
theorem sqrt_add_mul_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (√a + √s) * (√b + √s) ≤ a + b + 2 * s := by
  have e1 := Real.sq_sqrt ha; have e2 := Real.sq_sqrt hb; have e3 := Real.sq_sqrt hs
  nlinarith [sq_nonneg (√a - √b), sq_nonneg (√a - √s), sq_nonneg (√b - √s)]

theorem ofReal_split_le {C a b s : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    ENNReal.ofReal (2 * C * ((√a + √s) * (√b + √s))) ≤
      ENNReal.ofReal (2 * C) * (ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal (2 * s)) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sqrt_add_mul_le ha hb hs) (by positivity))

theorem ofReal_split_toReal_le {C : ℝ} (hC : 0 ≤ C) {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (2 * C * ((√x.toReal + √s) * (√y.toReal + √s))) ≤
      ENNReal.ofReal (2 * C) * (x + y + ENNReal.ofReal (2 * s)) := by
  have := ofReal_split_le hC (ENNReal.toReal_nonneg (a := x)) (ENNReal.toReal_nonneg (a := y)) hs
  rwa [ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy] at this

theorem abs_expW_le_exp {h : R3 → ℝ} {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : R3) :
    |expW h x| ≤ Real.exp (2 * B) := by
  rw [expW, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB x)).2])

theorem one_le_molC (B : ℝ) : 1 ≤ molC B :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- A cut-off equal to `1` on `B_{R+1}` squares to the identity on functions vanishing off it. -/
theorem cut_sq_mul_ae {η₀ : R3 → ℝ} {R₀ : ℝ} (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {f : R3 → ℂ} (hf : ∀ᵐ x ∂(volume : Measure R3), R₀ + 1 < ‖x‖ → f x = 0) :
    ∀ᵐ x ∂(volume : Measure R3), ((η₀ x : ℂ)) ^ 2 * f x = f x := by
  filter_upwards [hf] with x hx
  by_cases hxR : ‖x‖ ≤ R₀ + 1
  · simp [hone x hxR]
  · simp [hx (not_le.1 hxR)]

/-! ## Section 2: the box is far -/

theorem le_norm_of_not_mem_box {L : ℝ} {x : R3} (hx : x ∉ boxSetND b3 L) : L / 2 ≤ ‖x‖ := by
  simp only [boxSetND, Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  have hn : |⟪b3 j, x⟫_ℝ| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm (b3 j) x
    rwa [b3.orthonormal.1 j, one_mul] at this
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hj
  rcases hj with hj | hj
  · linarith [neg_abs_le ⟪b3 j, x⟫_ℝ]
  · linarith [le_abs_self ⟪b3 j, x⟫_ℝ]

theorem le_norm_boxPoint (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : |t| ≤ ‖boxPoint b3 j t y‖ := by
  have := abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)
  rwa [b3.orthonormal.1 j, one_mul, boxPoint_inner_same] at this

variable {h₁ h₂ : R3 → ℝ} {R₀ L : ℝ}

theorem vanishesBoxBdryR_molChi (T : ℝ) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0) (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) :
    VanishesBoxBdryR L (fun y => molChi T h₁ y - molChi T h₂ y) := by
  have hε : molEps T ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  have far : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
      molChi T h₁ (boxPoint b3 j t y) - molChi T h₂ (boxPoint b3 j t y) = 0 := by
    intro j t y ht
    have hn := le_norm_boxPoint j t y
    rw [molChi_eq_one_of_far T hR₁ (by linarith), molChi_eq_one_of_far T hR₂ (by linarith),
      sub_self]
  intro j y _
  have hL0 : 0 ≤ L / 2 := by linarith
  exact ⟨far j _ y (abs_of_nonneg hL0), far j _ y (by rw [neg_div, abs_neg, abs_of_nonneg hL0])⟩

theorem hout_molChi (T : ℝ) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0) (hLR : 2 * (R₀ + 2) ≤ L) :
    ∀ x ∉ boxSetND b3 L,
      coefR (expW h₁) (molChi T h₁) x = coefR (expW h₂) (molChi T h₂) x ∧
      coefV (expW h₁) (molChi T h₁) x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, coefG (expW h₁) (molChi T h₁) m x = coefG (expW h₂) (molChi T h₂) m x := by
  intro x hx
  have hε : molEps T ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  have hn := le_norm_of_not_mem_box hx
  have hxR : R₀ + molEps T < ‖x‖ := by linarith
  obtain ⟨a1, b1, c1⟩ := coef_eq_zero_of_far T (expW_eq_one_of_far hR₁) hR₁ hxR
  obtain ⟨a2, b2, c2⟩ := coef_eq_zero_of_far T (expW_eq_one_of_far hR₂) hR₂ hxR
  exact ⟨a1.trans a2.symm, b1.trans b2.symm, fun m => (c1 m).trans (c2 m).symm⟩

/-! ## Section 3: the per-frame bound -/

/-- The two source majorants of one medium in one frame (`srcPlus` in `F`, `srcMinus` in
`F.neg` with the conjugated cut-off). -/
def srcA (η₀ : R3 → ℝ) (T τ : ℝ) (F : HabFrame) (e3 : R3) (h : R3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h) h) (molVg T h) (molG T (expW h) h) τ) τ F e3 +
    ENNReal.ofReal ((2 * π) ^ 3)⁻¹ * srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ))
      (molR T (expW h) h) (molVg T h) (molG T (expW h) h) τ) τ F.neg e3

/-- The `ε`-part of the per-frame bound: sources, tails and the point-mass potential. -/
def frameA (η₀ : R3 → ℝ) (B T τ : ℝ) (F : HabFrame) (e3 : R3) (h₁ h₂ : R3 → ℝ)
    (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) (φ : Lp ℂ ∞ (volume : Measure R3)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (2 * molC B) * (srcA η₀ T τ F e3 h₁ + srcA η₀ T τ F e3 h₂ +
      ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) + ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) +
    2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖)

theorem srcHS_ne_top_of_srcA {η₀ : R3 → ℝ} {T τ : ℝ} {F : HabFrame} {e3 : R3} {h : R3 → ℝ}
    (hA : srcA η₀ T τ F e3 h ≠ ⊤) :
    srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h) h) (molVg T h) (molG T (expW h) h) τ) τ F e3 ≠ ⊤ ∧
    srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ))
      (molR T (expW h) h) (molVg T h) (molG T (expW h) h) τ) τ F.neg e3 ≠ ⊤ := by
  have hc : ENNReal.ofReal ((2 * π) ^ 3)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hA
  exact ⟨fun e => h1 (by rw [e, ENNReal.mul_top hc]), fun e => h2 (by rw [e, ENNReal.mul_top hc])⟩

variable {a₁ a₂ : R3 → R3} {B : ℝ}

set_option maxHeartbeats 1600000 in
-- instantiates the split per-frame bound: two media, two packages, four sources, `Q_A + Q_B`
/-- **The per-frame bound for the mollified family.** For `T ≥ 1`, `τ ∈ [T, 2T]`, a frame with
unit `e₃ ⊥ F.e₁, F.e₂`, piece data `P` with cut-off `η₀` (`|η₀| ≤ 1`, `η₀ = 1` on `B_{R+1}`), two
media with equal DtN maps on a box of side `L ≥ 2(R+2)` and a potential `φ`:
`‖Q_T‖₁ ≤ frameA + 2 √K(T,τ) √M_A`, `M_A = ‖K_{Q_A}‖²_{𝔖₂}`. -/
theorem trNormQT_le_frameA
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    {T τ : ℝ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (P : PieceData τ F) (hPη : P.η = η₀) (hR6 : HabRealise6 τ F P.Φ P.DΦ)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (φ : Lp ℂ ∞ (volume : Measure R3)) (hφ : Integrable (fun x => φ x))
    (hηφ : ∀ᵐ x ∂(volume : Measure R3), conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 ∨ φ x = 0)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ))) :
    trNormQT hη hηc h₁ h₂ T τ F e3 ≤ frameA η₀ B T τ F e3 h₁ h₂ hh₁ hh₂ φ +
      ENNReal.ofReal (2 * (√(Kmol B h₁ h₂ hh₁ hh₂ T τ) *
        √((hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F e3).toReal))) := by
  subst hPη
  have hτ0 : 0 < τ := by linarith [hτ.1]
  have hT0 : 0 < T := by linarith
  -- sources: the infinite case is trivial
  by_cases hfin : srcA P.η T τ F e3 h₁ ≠ ⊤ ∧ srcA P.η T τ F e3 h₂ ≠ ⊤
  swap
  · have hC : ENNReal.ofReal (2 * molC B) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by linarith [one_le_molC B])).ne'
    have htop : frameA P.η B T τ F e3 h₁ h₂ hh₁ hh₂ φ = ⊤ := by
      rw [not_and_or, not_not, not_not] at hfin
      unfold frameA
      rcases hfin with e | e <;> rw [e] <;> simp only [top_add, add_top, ENNReal.mul_top hC]
    rw [htop, top_add]; exact le_top
  obtain ⟨hf₁p, hf₁m⟩ := srcHS_ne_top_of_srcA hfin.1
  obtain ⟨hf₂p, hf₂m⟩ := srcHS_ne_top_of_srcA hfin.2
  -- the cut-off and the far field
  have h01' : ∀ x, |P.η x| ≤ 1 := h01
  have hηC1 : ∀ x, ‖x‖ ≤ R₀ + 1 → conj (ηC P x) * ηC P x = 1 := fun x hx => by
    simp [ηC, hone x hx]
  have hηr : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R₀ < ‖y‖ → h y = 0) →
      ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h) h x = 0 ∧
        molV T (expW h) h x = 0 ∧ ∀ m, molG T (expW h) h m x = 0) := fun hh hB hR => by
    filter_upwards [molCoef_far T hh hB hR] with x hx
    by_cases hxR : ‖x‖ ≤ R₀ + 1
    · exact Or.inl (by rw [hone x hxR]; norm_num)
    · exact Or.inr (hx (not_le.1 hxR))
  -- the three low pieces (b5) and the tail packages
  have hlow : ∀ {h : R3 → ℝ} (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
      (hR : ∀ y, R₀ < ‖y‖ → h y = 0), ∃ Fr W : L2 →L[ℂ] L2,
      TailPackage hτ0 (molRad B) P (molR T (expW h) h)
        (molVg T h) (molV T (expW h) h - molVg T h) (molG T (expW h) h)
        (measurable_molVb T hh B) (molVb_le hT hh hB) (molDelta B) (molDelta' B) (molC B)
        (lowMol B T τ h + lowMol B T τ h + lowMol B T τ h) Fr W := by
    intro h hh hB hR
    have hfar := molCoef_far T hh hB hR
    have hfarg := molVg_molG_far hT0.le hh hB hR
    obtain ⟨b1, b2, b3'⟩ := lowPieces_besselBound hτ0 (zero_le_one.trans (one_le_molRad hB))
      P.hΦ P.hD P.hη P.hηc P.hLφ P.hLd (molR T (expW h) h) (molVg T h) (molG T (expW h) h)
      (integrable_molR T hh hB hR) (integrable_molVg hT0.le hh hB hR) (integrable_molG T hh hB hR)
      (cut_sq_mul_ae hone (hfar.mono fun x hx hxR => (hx hxR).1))
      (cut_sq_mul_ae hone (hfarg.mono fun x hx hxR => (hx hxR).1))
      (fun m => cut_sq_mul_ae hone (hfarg.mono fun x hx hxR => (hx hxR).2 m))
    exact exists_tailPackage_mol hh hB hR hT hτ hτ0 P h01' b1 b2 b3'
  obtain ⟨Fr₁, W₁, hP₁⟩ := hlow hh₁ hB₁ hR₁
  obtain ⟨Fr₂, W₂, hP₂⟩ := hlow hh₂ hB₂ hR₂
  obtain ⟨N₁, hN₁⟩ := exists_isCut_molChi T (hh₁.locallyIntegrable (by norm_num)) hR₁
  obtain ⟨N₂, hN₂⟩ := exists_isCut_molChi T (hh₂.locallyIntegrable (by norm_num)) hR₂
  -- the four source Bessel bounds at `V_g`
  have h₁p := besselBound_srcPlus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₁p
  have h₁m := besselBound_srcMinus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₁m
  have h₂p := besselBound_srcPlus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₂p
  have h₂m := besselBound_srcMinus_srcHS F hτ0 (continuous_ηC P) (hasCompactSupport_ηC P) he3
    h13 h23 (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) P.hη P.hηc hR6 P.hLφ P.hLd
    hf₂m
  -- the free response split
  have hA := (besselBound_QA (τ := τ) (continuous_ηC P) (hasCompactSupport_ηC P) hh₁ hB₁ hR₁ hw₁ ha₁
    hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23 hηC1 hφ hηφ T).1
  have hvB := hηr_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hηC1 hηφ T
  have hvBi := integrable_vB hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hφ T
  have hQB := trNormW_freeQ_pot_le (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) he3 _ hvB
      hvBi
  have key := trNormQT_le_of_packages_split T hτ0 P h01' hR6 he3 h13 h23 hL hc_min hdtn
    (aesm_expW hh₁) (aesm_expW hh₂) (abs_expW_le_exp hB₁) (abs_expW_le_exp hB₂)
    (contDiff_molChi T (hh₁.locallyIntegrable (by norm_num)))
    (contDiff_molChi T (hh₂.locallyIntegrable (by norm_num)))
    (fun x => (molChi_pos T h₁ x).ne') (fun x => (molChi_pos T h₂ x).ne') hN₁ hN₂
    (vanishesBoxBdryR_molChi T hR₁ hR₂ hL hLR) (hout_molChi T hR₁ hR₂ hLR)
    (molCoef_ae' T hh₁ hB₁ hR₁) (molCoef_ae' T hh₂ hB₂ hR₂) (hηr hh₁ hB₁ hR₁) (hηr hh₂ hB₂ hR₂)
    (molVg T h₁) (molVg T h₂) (molDelta_pos B) (molDelta'_pos B) hP₁ hP₂
    (molVb_nonneg T hh₁ B) (molVb_nonneg T hh₂ B) (molVt_ae hT hh₁ hB₁ hR₁)
    (molVt_ae hT hh₂ hB₂ hR₂) (integrable_molVb hT hh₁ hB₁ hR₁) (integrable_molVb hT hh₂ hB₂ hR₂)
    h₁p h₁m h₂p h₂m (qT_eq_qA_add_qB (continuous_ηC P) (hasCompactSupport_ηC P) T τ F he3 h₁ h₂ φ)
    hA hQB.1 (trNormW_compress_freeQ_pot_le (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P)
        he3 _
      hvB hvBi _).1
  refine key.trans ?_
  have hC : 0 ≤ molC B := zero_le_one.trans (one_le_molC B)
  have hc : ENNReal.ofReal ((2 * π) ^ 3)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  set c' := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have e₁ : _ ≤ ENNReal.ofReal (2 * molC B) *
      (c' * srcHS (srcWeight P.η (fun x => conj (P.η x : ℂ))
        (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ F.neg e3 +
       c' * srcHS (srcWeight P.η (fun x => (P.η x : ℂ))
        (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ F e3 +
       ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x)) :=
    ofReal_split_toReal_le hC (ENNReal.mul_ne_top hc hf₁m) (ENNReal.mul_ne_top hc hf₁p)
      (integral_nonneg (molVb_nonneg T hh₁ B))
  have e₂ : _ ≤ ENNReal.ofReal (2 * molC B) *
      (c' * srcHS (srcWeight P.η (fun x => conj (P.η x : ℂ))
        (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ F.neg e3 +
       c' * srcHS (srcWeight P.η (fun x => (P.η x : ℂ))
        (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ F e3 +
       ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) :=
    ofReal_split_toReal_le hC (ENNReal.mul_ne_top hc hf₂m) (ENNReal.mul_ne_top hc hf₂p)
      (integral_nonneg (molVb_nonneg T hh₂ B))
  have eK : ENNReal.ofReal (2 * (√((lowMol B T τ h₁ + lowMol B T τ h₁ + lowMol B T τ h₁ +
      (lowMol B T τ h₂ + lowMol B T τ h₂ + lowMol B T τ h₂)) / molDelta B +
      4 * (τ * ballE (molRad B) / (8 * π ^ 3) *
        ((∫ x, molVb T h₁ hh₁ B x) + ∫ x, molVb T h₂ hh₂ B x)) / molDelta' B) *
      √(hsKer (kerF (gTil T h₁ a₁ h₂ a₂) fun x => φ x) τ F e3).toReal)) ≤
      ENNReal.ofReal (2 * (√(Kmol B h₁ h₂ hh₁ hh₂ T τ) *
        √((hsKer (kerF (gTil T h₁ a₁ h₂ a₂) fun x => φ x) τ F e3).toReal))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_right _ _
  have hQP := (trNormW_compress_freeQ_pot_le (τ := τ) F (continuous_ηC P)
    (hasCompactSupport_ηC P) he3 _ hvB hvBi
    (compat Fr₁ Fr₂ W₁ W₂
      (srcPlus hτ0.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
      (srcMinus hτ0.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)))).2
  refine (add_le_add (add_le_add (add_le_add (add_le_add e₁ e₂) eK) hQB.2) hQP).trans
    (le_of_eq ?_)
  unfold frameA srcA
  ring

/-! ## Section 4: averages over `τ` and directions -/

theorem frame_map_neg (U : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) : (F.map U).neg = F.neg.map U := by
  cases F
  simp only [HabFrame.map, HabFrame.neg, map_neg]

theorem norm_rot_e3 {e3 : R3} (he3 : ‖e3‖ = 1) (U : Rot) : ‖(rotU U).symm e3‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, he3]

theorem inner_rot_e1 {F : HabFrame} {e3 : R3} (h13 : inner ℝ F.e1 e3 = 0) (U : Rot) :
    inner ℝ (F.map (rotU U).symm).e1 ((rotU U).symm e3) = 0 := by
  simp only [HabFrame.map]; rw [LinearIsometryEquiv.inner_map_map, h13]

theorem inner_rot_e2 {F : HabFrame} {e3 : R3} (h23 : inner ℝ F.e2 e3 = 0) (U : Rot) :
    inner ℝ (F.map (rotU U).symm).e2 ((rotU U).symm e3) = 0 := by
  simp only [HabFrame.map]; rw [LinearIsometryEquiv.inner_map_map, h23]

theorem lintegral_rot_measurable {f : ℝ → Rot → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun τ => ∫⁻ U, f τ U ∂rotRho :=
  hf.lintegral_prod_right'

theorem measurable_rot_slice {f : ℝ → Rot → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (τ : ℝ) : Measurable (f τ) :=
  hf.comp measurable_prodMk_left

/-- Linearity of `𝔸_T 𝔼_U` on the shape of `frameA`. -/
theorem avgT_dir_eq {T : ℝ} (hT : 0 < T) {s₁ s₂ s₃ s₄ : ℝ → Rot → ℝ≥0∞}
    (m₁ : Measurable (Function.uncurry s₁)) (m₂ : Measurable (Function.uncurry s₂))
    (m₃ : Measurable (Function.uncurry s₃)) (m₄ : Measurable (Function.uncurry s₄))
    {c c' : ℝ≥0∞} (hc : c ≠ ⊤) (hc' : c' ≠ ⊤) (k₁ k₂ k₃ : ℝ≥0∞) :
    avgT T (fun τ => ∫⁻ U, (c * (c' * s₁ τ U + c' * s₂ τ U + (c' * s₃ τ U + c' * s₄ τ U) +
      k₁ + k₂) + k₃) ∂rotRho) =
    c * (c' * avgT T (fun τ => ∫⁻ U, s₁ τ U ∂rotRho) + c' * avgT T (fun τ => ∫⁻ U, s₂ τ U ∂rotRho) +
      (c' * avgT T (fun τ => ∫⁻ U, s₃ τ U ∂rotRho) + c' * avgT T (fun τ => ∫⁻ U, s₄ τ U ∂rotRho)) +
      k₁ + k₂) + k₃ := by
  have inner : ∀ τ, ∫⁻ U, (c * (c' * s₁ τ U + c' * s₂ τ U + (c' * s₃ τ U + c' * s₄ τ U) +
      k₁ + k₂) + k₃) ∂rotRho =
      c * (c' * ∫⁻ U, s₁ τ U ∂rotRho + c' * ∫⁻ U, s₂ τ U ∂rotRho +
        (c' * ∫⁻ U, s₃ τ U ∂rotRho + c' * ∫⁻ U, s₄ τ U ∂rotRho) + k₁ + k₂) + k₃ := by
    intro τ
    have n₁ := (measurable_rot_slice m₁ τ).const_mul c'
    have n₂ := (measurable_rot_slice m₂ τ).const_mul c'
    have n₃ := (measurable_rot_slice m₃ τ).const_mul c'
    have n₄ := (measurable_rot_slice m₄ τ).const_mul c'
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc,
      lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_add_left (f := fun U => c' * s₁ τ U + c' * s₂ τ U) (n₁.add n₂),
      lintegral_add_left (f := fun U => c' * s₁ τ U) n₁,
      lintegral_add_left (f := fun U => c' * s₃ τ U) n₃,
      lintegral_const_mul' _ _ hc', lintegral_const_mul' _ _ hc', lintegral_const_mul' _ _ hc',
      lintegral_const_mul' _ _ hc']
    simp [lintegral_const, measure_univ]
  simp_rw [inner]
  have l₁ := lintegral_rot_measurable m₁
  have l₂ := lintegral_rot_measurable m₂
  have l₃ := lintegral_rot_measurable m₃
  have l₄ := lintegral_rot_measurable m₄
  set I₁ := fun τ => ∫⁻ U, s₁ τ U ∂rotRho
  set I₂ := fun τ => ∫⁻ U, s₂ τ U ∂rotRho
  set I₃ := fun τ => ∫⁻ U, s₃ τ U ∂rotRho
  set I₄ := fun τ => ∫⁻ U, s₄ τ U ∂rotRho
  have hX : Measurable fun τ => c' * I₁ τ + c' * I₂ τ + (c' * I₃ τ + c' * I₄ τ) := by fun_prop
  rw [avgT_add_left (f := fun τ => c * (c' * I₁ τ + c' * I₂ τ + (c' * I₃ τ + c' * I₄ τ) + k₁ + k₂))
      (by fun_prop),
    avgT_const_mul hc,
    avgT_add_left (f := fun τ => c' * I₁ τ + c' * I₂ τ + (c' * I₃ τ + c' * I₄ τ) + k₁) (by
        fun_prop),
    avgT_add_left (f := fun τ => c' * I₁ τ + c' * I₂ τ + (c' * I₃ τ + c' * I₄ τ)) hX,
    avgT_add_left (f := fun τ => c' * I₁ τ + c' * I₂ τ) (by fun_prop),
    avgT_add_left (f := fun τ => c' * I₁ τ) (by fun_prop),
    avgT_add_left (f := fun τ => c' * I₃ τ) (by fun_prop),
    avgT_const_mul hc', avgT_const_mul hc', avgT_const_mul hc', avgT_const_mul hc',
    avgT_const hT, avgT_const hT, avgT_const hT]

/-! ## Section 5: `W12TraceDecay` for two media with equal DtN maps -/

set_option maxHeartbeats 1600000 in
-- the final averaging: per-frame bound, measurability, three averaged majorants
/-- **Lemma 3.2 (`n = 3`), PT4f-5b**: for two `W^{1,2}`-type media `γᵢ = e^{2hᵢ}` with equal
DtN maps on a box of side `L ≥ 2(R+2)`, a smooth cut-off `η₀` with `|η₀| ≤ 1`, `η₀ = 1` on
`B_{R+1}`, and any frame with unit `e₃ ⊥ F.e₁, F.e₂`, the mollified response has averaged
trace decay. -/
theorem w12TraceDecay_of_equalDtN
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ))) :
    W12TraceDecay hη hηc h₁ h₂ F e3 := by
  have hη1C : ∀ x, ‖x‖ ≤ R₀ + 1 → conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  refine W12TraceDecay_of_frameBound hη hηc F e3 (Kmol B h₁ h₂ hh₁ hh₂)
    (measurable_Kmol hh₁ hh₂) (Kmol_nonneg hh₁ hh₂)
    (avgT_Kmol_le hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂) ?_
  intro ε hε
  obtain ⟨T₀, -, hT₀⟩ := exists_phiT hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ (ε / 4) (by positivity)
  set φ := phiT T₀ h₁ h₂
  have hφ : Integrable (fun x => φ x) := integrable_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have hφ2 : MemLp (fun x => φ x) 2 volume := memLp_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀
  have hηφ := hηr_phiT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ T₀ hη1C
  set Cst : ℝ≥0∞ := 2 * (ENNReal.ofReal ((2 * π) ^ 3) * (ENNReal.ofReal (6 * Real.exp (8 * B)) *
      ((∫⁻ x, ‖a₁ x‖ₑ ^ 2) + ∫⁻ x, ‖a₂ x‖ₑ ^ 2))) + 2 * hdotNegOneSq (fun x => φ x)
  have hCst : Cst ≠ ⊤ := by
    have h1 := (lintegral_a_lt_top ha₁ ha₂).ne
    have h2 := (hdotNegOneSq_lt_top hφ hφ2).ne
    simp only [Cst]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)),
      ENNReal.mul_ne_top (by norm_num) h2⟩
  refine ⟨3 / (4 * π) * Cst.toReal, by positivity, ?_⟩
  -- the vanishing part of the averaged majorant
  set c := ENNReal.ofReal (2 * molC B)
  set c' := ENNReal.ofReal ((2 * π) ^ 3)⁻¹
  have hG : Tendsto (fun T => c * (c' * srcBnd T h₁ + c' * srcBnd T h₁ +
      (c' * srcBnd T h₂ + c' * srcBnd T h₂) + ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
      ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x))) atTop (𝓝 0) := by
    have s₁ := tendsto_srcBnd hh₁ hB₁ hR₁ hw₁ ha₁
    have s₂ := tendsto_srcBnd hh₂ hB₂ hR₂ hw₂ ha₂
    have v₁ : Tendsto (fun T => ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_integral_molVb hh₁ hB₁ hR₁ hw₁ ha₁).const_mul 2)
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    have v₂ : Tendsto (fun T => ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_integral_molVb hh₂ hB₂ hR₂ hw₂ ha₂).const_mul 2)
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    have m₁ := ENNReal.Tendsto.const_mul s₁ (Or.inr (ENNReal.ofReal_ne_top (r := ((2 * π) ^ 3)⁻¹)))
    have m₂ := ENNReal.Tendsto.const_mul s₂ (Or.inr (ENNReal.ofReal_ne_top (r := ((2 * π) ^ 3)⁻¹)))
    have := ENNReal.Tendsto.const_mul ((((m₁.add m₁).add (m₂.add m₂)).add v₁).add v₂)
      (Or.inr (ENNReal.ofReal_ne_top (r := 2 * molC B)))
    simp only [mul_zero, add_zero] at this
    exact this
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [eventually_ge_atTop 1, hT₀, hG.eventually (gt_mem_nhds hε2)] with T hT hvB hGT
  have hT0 : 0 < T := by linarith
  have ms₁p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₁m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₁) h₁) (molVg T h₁) (molG T (expW h₁) h₁) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have ms₂p : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ))
      (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm) ((rotU
      U).symm e3)) :=
    measurable_srcHS_srcWeight_rot _ _ _ hη0.continuous hη hηc F e3
  have ms₂m : Measurable (Function.uncurry fun τ U => srcHS (srcWeight η₀ (fun x => conj (η₀ x :
      ℂ)) (molR T (expW h₂) h₂) (molVg T h₂) (molG T (expW h₂) h₂) τ) τ (F.map (rotU U).symm).neg
      ((rotU U).symm e3)) :=
    measurable_srcHS_srcWeight_rot_neg _ _ _ hη0.continuous hη hηc F e3
  have hconj : Continuous (fun x => conj (η₀ x : ℂ)) := Complex.continuous_conj.comp hη
  have hconjc : HasCompactSupport (fun x => conj (η₀ x : ℂ)) :=
    hηc.comp_left (g := conj) (map_zero _)
  have hn1 : ∀ x, ‖(η₀ x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h01 x
  have hn1' : ∀ x, ‖conj (η₀ x : ℂ)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj]; exact hn1 x
  have hcut : ∀ x, ‖x‖ ≤ R₀ + 1 → (η₀ x : ℂ) * (η₀ x : ℂ) = 1 := fun x hx => by simp [hone x hx]
  have hcut' : ∀ x, ‖x‖ ≤ R₀ + 1 → (η₀ x : ℂ) * conj (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hn13 : inner ℝ F.neg.e1 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h13]
  have hn23 : inner ℝ F.neg.e2 e3 = 0 := by simp [HabFrame.neg, inner_neg_left, h23]
  have avgP : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R₀ < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => (η₀ x : ℂ)) (molR T (expW h) h) (molVg
          T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm) ((rotU U).symm e3) ∂rotRho) ≤ srcBnd
          T h := fun hh hB hR =>
    avg_srcHS_le_srcBnd hη0.continuous hη hηc h01 hn1 hcut hh hB hR hT0 F he3 h13 h23
  have avgM : ∀ {h : R3 → ℝ}, MemLp h 2 volume → (∀ x, |h x| ≤ B) → (∀ y, R₀ < ‖y‖ → h y = 0) →
      avgT T (fun τ => ∫⁻ U, srcHS (srcWeight η₀ (fun x => conj (η₀ x : ℂ)) (molR T (expW h) h)
          (molVg T h) (molG T (expW h) h) τ) τ (F.map (rotU U).symm).neg ((rotU U).symm e3)
          ∂rotRho) ≤ srcBnd T h := fun hh hB hR => by
    simp_rw [frame_map_neg]
    exact avg_srcHS_le_srcBnd hη0.continuous hconj hconjc h01 hn1' hcut' hh hB hR hT0 F.neg he3
      hn13 hn23
  refine ⟨fun τ U => frameA η₀ B T τ (F.map (rotU U).symm) ((rotU U).symm e3) h₁ h₂ hh₁ hh₂ φ,
    fun τ U => (hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ (F.map (rotU U).symm)
      ((rotU U).symm e3)).toReal, ?_, ?_, ?_, ?_⟩
  · unfold frameA srcA
    exact ((((((ms₁p.const_mul _).add (ms₁m.const_mul _)).add ((ms₂p.const_mul _).add
      (ms₂m.const_mul _))).add measurable_const).add measurable_const).const_mul _).add
      measurable_const
  · have e := avgT_dir_eq hT0 ms₁p ms₁m ms₂p ms₂m (c := c) (c' := c') ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x))
      (ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) (2 * ENNReal.ofReal (∫ x, ‖vB T h₁ h₂ φ x‖))
    refine (le_of_eq e).trans ?_
    calc _ ≤ c * (c' * srcBnd T h₁ + c' * srcBnd T h₁ + (c' * srcBnd T h₂ + c' * srcBnd T h₂) +
          ENNReal.ofReal (2 * ∫ x, molVb T h₁ hh₁ B x) +
          ENNReal.ofReal (2 * ∫ x, molVb T h₂ hh₂ B x)) + 2 * ENNReal.ofReal (ε / 4) := by
          gcongr
          · exact avgP hh₁ hB₁ hR₁
          · exact avgM hh₁ hB₁ hR₁
          · exact avgP hh₂ hB₂ hR₂
          · exact avgM hh₂ hB₂ hR₂
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr
          rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · have e : ∀ τ, ∫⁻ U, ENNReal.ofReal ((hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ
        (F.map (rotU U).symm) ((rotU U).symm e3)).toReal) ∂rotRho =
        dirAvg (fun F' e' => hsKer (kerF (gTil T h₁ a₁ h₂ a₂) (fun x => φ x)) τ F' e') F e3 :=
      fun τ => by
        unfold dirAvg
        refine lintegral_congr fun U => ENNReal.ofReal_toReal ?_
        exact (besselBound_QA (τ := τ) hη hηc hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ _
          (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) hη1C hφ hηφ T).2.ne
    simp_rw [e]
    refine (window_QA_uniform hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hφ hT0 F he3 h23).trans
      (le_of_eq ?_)
    change ENNReal.ofReal (3 / (4 * π * T)) * Cst = _
    conv_lhs => rw [← ENNReal.ofReal_toReal hCst]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · intro τ hτ U
    obtain ⟨P, hPη, hR6⟩ := exists_pieceData (by linarith [hτ.1] : 1 ≤ τ) (F.map (rotU U).symm)
      hη0 hη0c
    exact le_add_right (trNormQT_le_frameA hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ hT hτ _
      (norm_rot_e3 he3 U) (inner_rot_e1 h13 U) (inner_rot_e2 h23 U) P hPη hR6 h01 hone hL hLR
      hc_min hdtn φ hφ hηφ hη hηc)

/-- `w12TraceDecay_of_equalDtN` with the DtN data stated for media `γᵢ = e^{2hᵢ}`. -/
theorem w12TraceDecay_of_equalDtN' {γ₁ γ₂ : R3 → ℝ} (e₁ : expW h₁ = γ₁) (e₂ : expW h₂ = γ₂)
    (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R₀ < ‖y‖ → h₁ y = 0)
    (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
    (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R₀ < ‖y‖ → h₂ y = 0)
    (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    {η₀ : R3 → ℝ} (hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀) (hη0c : HasCompactSupport η₀)
    (h01 : ∀ x, |η₀ x| ≤ 1) (hone : ∀ x, ‖x‖ ≤ R₀ + 1 → η₀ x = 1)
    {c_min C_max : ℝ} (hL : 0 < L) (hLR : 2 * (R₀ + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hη : Continuous (fun x => (η₀ x : ℂ))) (hηc : HasCompactSupport (fun x => (η₀ x : ℂ))) :
    W12TraceDecay hη hηc h₁ h₂ F e3 := by
  subst e₁ e₂
  exact w12TraceDecay_of_equalDtN hh₁ hB₁ hR₁ hw₁ ha₁ hh₂ hB₂ hR₂ hw₂ ha₂ F he3 h13 h23 hη0 hη0c
    h01 hone hL hLR hc_min hdtn hη hηc

/-! ## Section 6: Theorem 1.4 (`n = 3`) -/

/-- The fixed cut-off: a smooth bump, `1` on `B_{max R 0 + 1}`, supported in `B_{max R 0 + 2}`. -/
def cutBump (R : ℝ) : ContDiffBump (0 : R3) where
  rIn := max R 0 + 1
  rOut := max R 0 + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The standard frame `e₁ = (1,0,0)`, `e₂ = (0,1,0)`. -/
def stdFrame3 : HabFrame where
  e1 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  e2 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  norm_e1 := by simp [EuclideanSpace.single, PiLp.norm_single]
  norm_e2 := by simp [EuclideanSpace.single, PiLp.norm_single]
  inner_e1_e2 := by simp [EuclideanSpace.inner_single_left]

theorem norm_single_two : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

theorem inner_std_e1 : inner ℝ stdFrame3.e1 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3) = 0
    := by
  simp [stdFrame3, EuclideanSpace.inner_single_left]

theorem inner_std_e2 : inner ℝ stdFrame3.e2 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3) = 0
    := by
  simp [stdFrame3, EuclideanSpace.inner_single_left]

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **Theorem 1.4 (`n = 3`), arXiv 2612.17170v3**: two `W^{1,2}` conductivities with
`c ≤ γⱼ ≤ C` and `γⱼ = 1` off `B_R` whose (measurable, weak `H¹`) Dirichlet-to-Neumann maps on
a box of side `L ≥ 2(R+2)` agree are equal a.e. -/
theorem calderon_w12 (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R) {L c_min C_max : ℝ} (hL : 0 < L)
    (hLR : 2 * (R + 2) ≤ L) (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    γ₁ =ᵐ[volume] γ₂ := by
  set B := habK c₁ C₁ + habK c₂ C₂
  have hB₁ : ∀ x, |habF γ₁ x| ≤ B := fun x =>
    (hγ₁.abs_habF_le x).trans (le_add_of_nonneg_right (habK_nonneg _ _))
  have hB₂ : ∀ x, |habF γ₂ x| ≤ B := fun x =>
    (hγ₂.abs_habF_le x).trans (le_add_of_nonneg_left (habK_nonneg _ _))
  set η₀ : R3 → ℝ := fun x => cutBump R x
  have hη0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := (cutBump R).contDiff
  have hη0c : HasCompactSupport η₀ := (cutBump R).hasCompactSupport
  have h01 : ∀ x, |η₀ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg ((cutBump R).nonneg)]; exact (cutBump R).le_one
  have hone : ∀ x, ‖x‖ ≤ R + 1 → η₀ x = 1 := fun x hx =>
    (cutBump R).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hx.trans (by simp [cutBump]))
  have hη : Continuous (fun x => (η₀ x : ℂ)) :=
    Complex.continuous_ofReal.comp (cutBump R).continuous
  have hηc : HasCompactSupport (fun x => (η₀ x : ℂ)) :=
    hη0c.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj ((η₀ x : ℂ)) * (η₀ x : ℂ) = 1 := fun x hx => by
    simp [hone x hx]
  have hdecay := w12TraceDecay_of_equalDtN' (h₁ := habF γ₁) (h₂ := habF γ₂)
    (funext fun x => (hγ₁.exp_two_habF x).symm) (funext fun x => (hγ₂.exp_two_habF x).symm)
    (hγ₁.memLp_habF 2) hB₁ hγ₁.habF_out hγ₁.hasWeakGrad_habF (hγ₁.memLp_habA (p := 2) le_rfl)
    (hγ₂.memLp_habF 2) hB₂ hγ₂.habF_out hγ₂.hasWeakGrad_habF (hγ₂.memLp_habA (p := 2) le_rfl)
    stdFrame3 norm_single_two inner_std_e1 inner_std_e2 hη0 hη0c h01 hone hL hLR hc_min hdtn
    hη hηc
  exact calderon_w12_of_traceDecay hγ₁ hγ₂ hη hηc hη1 stdFrame3 norm_single_two inner_std_e1
    inner_std_e2 hdecay

end MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D
