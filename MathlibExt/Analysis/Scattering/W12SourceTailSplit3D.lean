/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FrameInstance3D
public import MathlibExt.Analysis.Scattering.W12SourceFourier3D

/-!
# The sources split at the positive tail (RC1, PT4f-2c)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.2 (`lem:step7c-w12`), "Trace estimate":
`C^± = C_g^± + 𝒰 V_b^{1/2} ℰ`. PT4f-2b bounded the response by the Bessel bounds of the full
sources `C^±` (at `V_T`), whose average need not vanish (`Γ_T` of `V_b` is not `o(1)`). Here the
sources are split at `V_T = V_g + V_t`, `V_t = V_b ≥ 0`:

* `trNormB_adjoint_split_le`: for `A = A_g + 𝒰 S_A`, `B = B_g + 𝒰 S_B` and
  `‖W‖, ‖W𝒰‖, ‖𝒰†W‖, ‖𝒰†W𝒰‖ ≤ c`: `‖A† W B‖₁ ≤ c (√M_{A_g} + √M_{S_A}) (√M_{B_g} + √M_{S_B})`.
* `srcPlus_add_tail`, `srcMinus_add_tail`: `C^±(V_g + V_t) = C^±(V_g) + 𝒰 √V_b ℰ^±`, with
  `ℰ⁺ = extOp`
  and `ℰ⁻ = conjExt`.
* `besselBound_tailSrc`, `besselBound_tailSrcConj`: `‖√V_b ℰ^±‖_{𝔖₂}² ≤ ∫ V_b` for `|η| ≤ 1`.
* `trNormQT_le_of_packages_split`: the per-frame bound of PT4f-2b with the split sources,
  `‖Q_T‖₁ ≤ 2C ∏(√M_g^∓ + √∫V_b) + 2C ∏(…) + 2 √K √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁`.

Status: DONE (PT4f-2c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12SourceTailSplit3D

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

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the split response bound -/

section Generic

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*}

/-- `(A_g + 𝒰S_A)† W (B_g + 𝒰S_B)`, expanded in four terms. -/
theorem adjoint_split_eq (Ag Sa Bg Sb : H →L[ℂ] K) (U W : K →L[ℂ] K) :
    adjoint (Ag + U ∘L Sa) ∘L W ∘L (Bg + U ∘L Sb) =
      adjoint Ag ∘L W ∘L Bg + adjoint Ag ∘L (W ∘L U) ∘L Sb +
        adjoint Sa ∘L (adjoint U ∘L W) ∘L Bg + adjoint Sa ∘L (adjoint U ∘L W ∘L U) ∘L Sb := by
  rw [map_add, adjoint_comp]
  ext x
  simp only [comp_apply, add_apply, map_add]
  abel

theorem trSummable_adjoint_split {Ag Sa Bg Sb : H →L[ℂ] K} {Ma Ms Mb Md : ℝ}
    (ha : BesselBound Ag Ma) (hs : BesselBound Sa Ms) (hb : BesselBound Bg Mb)
    (hd : BesselBound Sb Md) (U W : K →L[ℂ] K) (b : HilbertBasis ι ℂ H) :
    TrSummable b (adjoint (Ag + U ∘L Sa) ∘L W ∘L (Bg + U ∘L Sb)) := by
  rw [adjoint_split_eq]
  exact trSummable_add (trSummable_add (trSummable_add (trSummable_adjoint_comp ha hb W b)
    (trSummable_adjoint_comp ha hd _ b)) (trSummable_adjoint_comp hs hb _ b))
    (trSummable_adjoint_comp hs hd _ b)

omit [CompleteSpace K] in
theorem ofReal_mul_le_of_norm_le {X : K →L[ℂ] K} {c a d : ℝ} (hX : ‖X‖ ≤ c) :
    ENNReal.ofReal (‖X‖ * (√a * √d)) ≤ ENNReal.ofReal (c * (√a * √d)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hX (by positivity))

/-- **The split response bound**: `‖A† W B‖₁ ≤ c (√M_{A_g} + √M_{S_A}) (√M_{B_g} + √M_{S_B})`. -/
theorem trNormB_adjoint_split_le {Ag Sa Bg Sb : H →L[ℂ] K} {Ma Ms Mb Md : ℝ}
    (ha : BesselBound Ag Ma) (hs : BesselBound Sa Ms) (hb : BesselBound Bg Mb)
    (hd : BesselBound Sb Md) {U W : K →L[ℂ] K} {c : ℝ} (hW : ‖W‖ ≤ c) (hWU : ‖W ∘L U‖ ≤ c)
    (hUW : ‖adjoint U ∘L W‖ ≤ c) (hUWU : ‖adjoint U ∘L W ∘L U‖ ≤ c) (b : HilbertBasis ι ℂ H) :
    trNormB b (adjoint (Ag + U ∘L Sa) ∘L W ∘L (Bg + U ∘L Sb)) ≤
      ENNReal.ofReal (c * ((√Ma + √Ms) * (√Mb + √Md))) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hW
  rw [adjoint_split_eq]
  have t1 := trSummable_adjoint_comp ha hb W b
  have t2 := trSummable_adjoint_comp ha hd (W ∘L U) b
  have t3 := trSummable_adjoint_comp hs hb (adjoint U ∘L W) b
  have t4 := trSummable_adjoint_comp hs hd (adjoint U ∘L W ∘L U) b
  refine (trNormB_add_le b (trSummable_add (trSummable_add t1 t2) t3) t4).trans ?_
  refine (add_le_add (trNormB_add_le b (trSummable_add t1 t2) t3) le_rfl).trans ?_
  refine (add_le_add (add_le_add (trNormB_add_le b t1 t2) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add
    ((trNormB_adjoint_comp_le ha hb W b).trans (ofReal_mul_le_of_norm_le hW))
    ((trNormB_adjoint_comp_le ha hd _ b).trans (ofReal_mul_le_of_norm_le hWU)))
    ((trNormB_adjoint_comp_le hs hb _ b).trans (ofReal_mul_le_of_norm_le hUW)))
    ((trNormB_adjoint_comp_le hs hd _ b).trans (ofReal_mul_le_of_norm_le hUWU))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- **Compressed, two media**: for a self-adjoint contraction `P`, the split bound for
`P (A₁† W₁ B₁ − A₂† W₂ B₂) P`, with its summability. -/
theorem trNormB_compress_split_sub_le (b : HilbertBasis ι ℂ H) {P : H →L[ℂ] H}
    (hPa : adjoint P = P) (hP : ‖P‖ ≤ 1)
    {Ag₁ Sa₁ Bg₁ Sb₁ Ag₂ Sa₂ Bg₂ Sb₂ : H →L[ℂ] K} {Ma₁ Ms₁ Mb₁ Md₁ Ma₂ Ms₂ Mb₂ Md₂ : ℝ}
    (ha₁ : BesselBound Ag₁ Ma₁) (hs₁ : BesselBound Sa₁ Ms₁) (hb₁ : BesselBound Bg₁ Mb₁)
    (hd₁ : BesselBound Sb₁ Md₁) (ha₂ : BesselBound Ag₂ Ma₂) (hs₂ : BesselBound Sa₂ Ms₂)
    (hb₂ : BesselBound Bg₂ Mb₂) (hd₂ : BesselBound Sb₂ Md₂)
    {U₁ W₁ U₂ W₂ : K →L[ℂ] K} {c : ℝ} (hW₁ : ‖W₁‖ ≤ c) (hWU₁ : ‖W₁ ∘L U₁‖ ≤ c)
    (hUW₁ : ‖adjoint U₁ ∘L W₁‖ ≤ c) (hUWU₁ : ‖adjoint U₁ ∘L W₁ ∘L U₁‖ ≤ c)
    (hW₂ : ‖W₂‖ ≤ c) (hWU₂ : ‖W₂ ∘L U₂‖ ≤ c)
    (hUW₂ : ‖adjoint U₂ ∘L W₂‖ ≤ c) (hUWU₂ : ‖adjoint U₂ ∘L W₂ ∘L U₂‖ ≤ c) :
    TrSummable b (P ∘L (adjoint (Ag₁ + U₁ ∘L Sa₁) ∘L W₁ ∘L (Bg₁ + U₁ ∘L Sb₁) -
        adjoint (Ag₂ + U₂ ∘L Sa₂) ∘L W₂ ∘L (Bg₂ + U₂ ∘L Sb₂)) ∘L P) ∧
      trNormB b (P ∘L (adjoint (Ag₁ + U₁ ∘L Sa₁) ∘L W₁ ∘L (Bg₁ + U₁ ∘L Sb₁) -
        adjoint (Ag₂ + U₂ ∘L Sa₂) ∘L W₂ ∘L (Bg₂ + U₂ ∘L Sb₂)) ∘L P) ≤
      ENNReal.ofReal (c * ((√Ma₁ + √Ms₁) * (√Mb₁ + √Md₁))) +
        ENNReal.ofReal (c * ((√Ma₂ + √Ms₂) * (√Mb₂ + √Md₂))) := by
  have e : P ∘L (adjoint (Ag₁ + U₁ ∘L Sa₁) ∘L W₁ ∘L (Bg₁ + U₁ ∘L Sb₁) -
        adjoint (Ag₂ + U₂ ∘L Sa₂) ∘L W₂ ∘L (Bg₂ + U₂ ∘L Sb₂)) ∘L P =
      adjoint (Ag₁ ∘L P + U₁ ∘L (Sa₁ ∘L P)) ∘L W₁ ∘L (Bg₁ ∘L P + U₁ ∘L (Sb₁ ∘L P)) -
        adjoint (Ag₂ ∘L P + U₂ ∘L (Sa₂ ∘L P)) ∘L W₂ ∘L (Bg₂ ∘L P + U₂ ∘L (Sb₂ ∘L P)) := by
    rw [sub_comp, comp_sub, compress_adjoint_comp hPa, compress_adjoint_comp hPa, add_comp,
      add_comp, add_comp, add_comp, comp_assoc, comp_assoc, comp_assoc, comp_assoc]
  rw [e]
  have c₁ := fun {A : H →L[ℂ] K} {M : ℝ} (h : BesselBound A M) => besselBound_comp_contraction h hP
  refine ⟨trSummable_sub (trSummable_adjoint_split (c₁ ha₁) (c₁ hs₁) (c₁ hb₁) (c₁ hd₁) U₁ W₁ b)
    (trSummable_adjoint_split (c₁ ha₂) (c₁ hs₂) (c₁ hb₂) (c₁ hd₂) U₂ W₂ b), ?_⟩
  refine (trNormB_sub_le b
    (trSummable_adjoint_split (c₁ ha₁) (c₁ hs₁) (c₁ hb₁) (c₁ hd₁) U₁ W₁ b)
    (trSummable_adjoint_split (c₁ ha₂) (c₁ hs₂) (c₁ hb₂) (c₁ hd₂) U₂ W₂ b)).trans ?_
  exact add_le_add
    (trNormB_adjoint_split_le (c₁ ha₁) (c₁ hs₁) (c₁ hb₁) (c₁ hd₁) hW₁ hWU₁ hUW₁ hUWU₁ b)
    (trNormB_adjoint_split_le (c₁ ha₂) (c₁ hs₂) (c₁ hb₂) (c₁ hd₂) hW₂ hWU₂ hUW₂ hUWU₂ b)

end Generic

/-! ## Section 2: the sources at `V_g + V_t` -/

section Split

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (Lφ : HabXDotSp τ F →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2)
  (r Vg Vt : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
  (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ))

section Forms

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem coefForm₂_add (c₁ c₂ : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2)
    (L₂ : X →L[ℂ] L2) : coefForm₂ (c₁ + c₂) L₁ L₂ = coefForm₂ c₁ L₁ L₂ + coefForm₂ c₂ L₁ L₂ := by
  ext v g
  simp only [coefForm₂_apply, add_apply, mulCoef_add, inner_add_right]

set_option synthInstance.maxHeartbeats 400000 in
-- the `add` instance on the sesquilinear form space times out at the default limit
omit [CompleteSpace X] [CompleteSpace Y] in
theorem formRSrc_add_V (ζ : Fin 3 → ℂ) (r V₁ V₂ : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    (Mφ : Y →L[ℂ] L2) (Md : Fin 3 → Y →L[ℂ] L2) (v : X) (g : Y) :
    formRSrc ζ r (V₁ + V₂) G Lφ Ld Mφ Md v g =
      formRSrc ζ r V₁ G Lφ Ld Mφ Md v g + coefForm₂ V₂ Mφ Lφ v g := by
  simp only [formRSrc, add_apply, sub_apply, coefForm₂_add]
  ring

end Forms

/-- `⟪star y, V_t e⟫ = ⟪star e, V_t y⟫` for a real `V_t`. -/
theorem inner_star_mulCoef_swap (y e : L2) :
    ⟪(star y : L2), mulCoef Vt e⟫_ℂ = ⟪(star e : L2), mulCoef Vt y⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star y, Lp.coeFn_star e, coeFn_mulCoef Vt e, coeFn_mulCoef Vt y]
    with x h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.star_apply, RCLike.inner_apply, RCLike.star_def,
    Complex.conj_conj]
  ring

include hVt hV0 in
/-- **`C⁺(V_g + V_t) = C⁺(V_g) + 𝒰 √V_b ℰ⁺`**, `ℰ⁺ = extOp`. -/
theorem srcPlus_add_tail :
    srcPlus hτ F hη hηc he3 Lφ Ld r (Vg + Vt) G =
      srcPlus hτ F hη hηc he3 Lφ Ld r Vg G +
        tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L
          (mulCoef (sqrtCoef hVm hVM) ∘L extOp hη hηc τ F e3) := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro w
  rw [add_apply, inner_add_right, inner_srcPlus, inner_srcPlus, formRSrc_add_V, coefForm₂_apply,
    comp_apply, tailU, adjoint_inner_right, tailUstar_apply,
    comp_apply, inner_mulCoef_eq_sqrt hVm hVM hV0 hVt]

include hVt hV0 in
/-- **`C⁻(V_g + V_t) = C⁻(V_g) + 𝒰 √V_b ℰ⁻`**, `ℰ⁻ = conjExt`. -/
theorem srcMinus_add_tail :
    srcMinus hτ F hη hηc he3 Lφ Ld r (Vg + Vt) G =
      srcMinus hτ F hη hηc he3 Lφ Ld r Vg G +
        tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L
          (mulCoef (sqrtCoef hVm hVM) ∘L conjExt (τ := τ) F hη hηc (e3 := e3)) := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_right ℂ
  intro z
  rw [add_apply, inner_add_left, inner_srcMinus, inner_srcMinus, formRSrc_add_V, coefForm₂_apply,
    conjMap_habConjDot, comp_apply, tailU, adjoint_inner_left,
    tailUstar_apply, comp_apply, ← inner_mulCoef_eq_sqrt hVm hVM hV0 hVt,
    inner_star_mulCoef_swap]
  rfl

end Split

/-! ## Section 3: the tail sources are Hilbert–Schmidt -/

section TailBessel

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
  (e3 : R3) {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb)
  (hV0 : ∀ x, 0 ≤ Vb x)

include hV0 in
/-- **`‖√V_b ℰ⁺‖_{𝔖₂}² ≤ ∫ V_b`** for `|η| ≤ 1`. -/
theorem besselBound_tailSrc (hη1 : ∀ x, ‖η x‖ ≤ 1) (hVi : Integrable Vb) :
    BesselBound (mulCoef (sqrtCoef hVm hVM) ∘L extOp hη hηc τ F e3) (∫ x, Vb x) := by
  have hc := (isColRep_extOp hη hηc τ F e3).comp (mulCoef (sqrtCoef hVm hVM))
  refine besselBound_mono (besselBound_of_colRep hc) ?_
  have hcol : ∀ θ, ‖mulCoef (sqrtCoef hVm hVM) (extCol hη hηc τ F e3 θ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (∫ x, Vb x) := by
    intro θ
    rw [enorm_sq_eq_lintegral, ofReal_integral_eq_lintegral_ofReal hVi
      (Filter.Eventually.of_forall hV0)]
    refine lintegral_mono_ae ?_
    filter_upwards [coeFn_mulCoef (sqrtCoef hVm hVM) (extCol hη hηc τ F e3 θ),
      coeFn_sqrtCoef hVm hVM, (memLp_kerSlice (isL2Kernel_planeKer hη hηc
        (continuous_circleFreq τ F e3) (c := fun _ => (1 : ℂ)) continuous_const (C := 1)
        (fun _ => by simp)).choose_spec θ).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2]
    rw [extCol, kerCol, h3, eNorm_mul, mul_pow, sqrtFn, ← ofReal_norm, ← ofReal_norm,
      norm_planeKer]
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hV0 x)]
    simp only [norm_one, mul_one]
    have h0 : 0 ≤ ‖η x‖ := norm_nonneg _
    have : ‖η x‖ ^ 2 ≤ 1 := by nlinarith [hη1 x]
    nlinarith [hV0 x]
  have hle : ∫⁻ θ, ‖mulCoef (sqrtCoef hVm hVM) (extCol hη hηc τ F e3 θ)‖ₑ ^ 2 ∂circleMeasure ≤
      ENNReal.ofReal (∫ x, Vb x) := by
    refine (lintegral_mono hcol).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg hV0)] at this

/-- `‖√V_b (star f)‖ = ‖√V_b f‖`. -/
theorem norm_mulCoef_sqrt_star (f : L2) :
    ‖mulCoef (sqrtCoef hVm hVM) (star f)‖ = ‖mulCoef (sqrtCoef hVm hVM) f‖ := by
  have e : mulCoef (sqrtCoef hVm hVM) (star f) = star (mulCoef (sqrtCoef hVm hVM) f) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_mulCoef (sqrtCoef hVm hVM) (star f), Lp.coeFn_star f,
      Lp.coeFn_star (mulCoef (sqrtCoef hVm hVM) f), coeFn_mulCoef (sqrtCoef hVm hVM) f,
      coeFn_sqrtCoef hVm hVM] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.star_apply, Pi.star_apply, h4, h5, sqrtFn, star_mul', Complex.star_def,
      Complex.conj_ofReal]
  rw [e, norm_star_Lp']

include hV0 in
/-- **`‖√V_b ℰ⁻‖_{𝔖₂}² ≤ ∫ V_b`** for `|η| ≤ 1`. -/
theorem besselBound_tailSrcConj (hη1 : ∀ x, ‖η x‖ ≤ 1) (hVi : Integrable Vb) :
    BesselBound (mulCoef (sqrtCoef hVm hVM) ∘L conjExt (τ := τ) F hη hηc (e3 := e3))
      (∫ x, Vb x) := by
  have h := besselBound_tailSrc (τ := τ) F.neg (continuous_conj_cut hη)
    (hasCompactSupport_conj_cut hηc) e3 hVm hVM hV0 (fun x => by simpa using hη1 x) hVi
  intro n v hv
  refine le_of_eq_of_le ?_ (h n (fun j => star (v j)) (orthonormal_star hv))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_apply, comp_apply]
  change ‖mulCoef (sqrtCoef hVm hVM) (star _)‖ ^ 2 = _
  rw [norm_mulCoef_sqrt_star hVm hVM]
  rfl

end TailBessel

/-! ## Section 4: the per-frame bound with the split sources -/

section Compression

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- `trNormW_le_of_compression` with the bound on the compressed response as a hypothesis. -/
theorem trNormW_le_of_compression_gen {F₁ F₂ W₁ W₂ : L →L[ℂ] L} {C₁p C₂m : Weights →L[ℂ] L}
    {k₁ k₂ : ℕ} (hF₁ : RankLe F₁ k₁) (hF₂ : RankLe F₂ k₂) {Q N QA QB : Weights →L[ℂ] Weights}
    (hcomp : (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection =
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)
    (hN : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)) {X : ℝ≥0∞}
    (hX : trNormB wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L N ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) ≤ X)
    (hsplit : Q = QA + QB) {MA : ℝ} (hA : BesselBound QA MA) (hB : TrSummable wBasis QB)
    (hPB : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection)) :
    trNormW Q ≤ X + ENNReal.ofReal (2 * (√((k₁ + k₂ : ℕ) : ℝ) * √MA)) + trNormW QB +
      trNormW ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L QB ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
  obtain ⟨hfd₁, hr₁⟩ := hF₁.finrank_range
  obtain ⟨hfd₂, hr₂⟩ := hF₂.finrank_range
  obtain ⟨hfd, hk⟩ := finrank_compat_orthogonal_le F₁ F₂ W₁ W₂ C₁p C₂m
  have hPQP : TrSummable wBasis ((compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection) := by
    rw [hcomp]; exact hN
  have hsp := trNormB_le_of_split (compat F₁ F₂ W₁ W₂ C₁p C₂m) wBasis hsplit hA
    (hk.trans (add_le_add hr₁ hr₂)) hPQP hB hPB
  unfold trNormW
  rw [hcomp] at hsp
  refine hsp.trans ?_
  gcongr

end Compression

section Frame

variable {τ R : ℝ} {F : HabFrame}

set_option maxHeartbeats 1600000 in
-- carries the full data of both media, two tail packages and the four source bounds
/-- **PT4f-2c, the per-frame bound with the split sources** (PT4f-2b with
`C^± = C_g^± + 𝒰√V_b ℰ^±`). For `τ > 0`, a frame with unit
`e₃ ⊥ F.e₁, F.e₂`, the cut-off `ηC P`, two tail packages `(Frᵢ, Wᵢ)` of the media
`γᵢ = e^{2hᵢ}`, `χᵢ = χ_T(hᵢ)` at `V_T = V_{g,i} + (V_T − V_{g,i})`, Bessel bounds of the four
sources at `V_{g,i}`, tails `V_T − V_{g,i} = V_{b,i} ≥ 0` and a split `Q_T = Q_A + Q_B`:
`‖Q_T‖₁ ≤ Σᵢ 2C (√Mᵢ⁻ + √∫V_{b,i}) (√Mᵢ⁺ + √∫V_{b,i}) + 2 √K √M_A + ‖Q_B‖₁ + ‖P Q_B P‖₁`. -/
theorem trNormQT_le_of_packages_split (T : ℝ) (hτ : 0 < τ) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1)
    (hR6 : HabRealise6 τ F P.Φ P.DΦ) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) {h₁ h₂ : R3 → ℝ}
    {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {N₁ N₂ : ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₁))}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 (expW h₂))}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (hγ₁ : AEStronglyMeasurable (expW h₁) volume) (hγ₂ : AEStronglyMeasurable (expW h₂) volume)
    {Cγ₁ Cγ₂ : ℝ} (hCγ₁ : ∀ x, |expW h₁ x| ≤ Cγ₁) (hCγ₂ : ∀ x, |expW h₂ x| ≤ Cγ₂)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molChi T h₁))
    (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molChi T h₂))
    (hne₁ : ∀ x, molChi T h₁ x ≠ 0) (hne₂ : ∀ x, molChi T h₂ x ≠ 0)
    (hc₁ : IsCut (molChi T h₁) N₁) (hc₂ : IsCut (molChi T h₂) N₂)
    (hb : VanishesBoxBdryR L (fun y => molChi T h₁ y - molChi T h₂ y))
    (hout : ∀ x ∉ boxSetND b3 L,
      coefR (expW h₁) (molChi T h₁) x = coefR (expW h₂) (molChi T h₂) x ∧
      coefV (expW h₁) (molChi T h₁) x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, coefG (expW h₁) (molChi T h₁) m x = coefG (expW h₂) (molChi T h₂) m x)
    (hcoef₁ : ∀ᵐ x ∂(volume : Measure R3),
      molR T (expW h₁) h₁ x = coefR (expW h₁) (molChi T h₁) x ∧
      molV T (expW h₁) h₁ x = coefV (expW h₁) (molChi T h₁) x ∧
      ∀ m, molG T (expW h₁) h₁ m x = coefG (expW h₁) (molChi T h₁) m x)
    (hcoef₂ : ∀ᵐ x ∂(volume : Measure R3),
      molR T (expW h₂) h₂ x = coefR (expW h₂) (molChi T h₂) x ∧
      molV T (expW h₂) h₂ x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, molG T (expW h₂) h₂ m x = coefG (expW h₂) (molChi T h₂) m x)
    (hηr₁ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₁) h₁ x = 0 ∧
      molV T (expW h₁) h₁ x = 0 ∧ ∀ m, molG T (expW h₁) h₁ m x = 0))
    (hηr₂ : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₂) h₂ x = 0 ∧
      molV T (expW h₂) h₂ x = 0 ∧ ∀ m, molG T (expW h₂) h₂ m x = 0))
    (Vg₁ Vg₂ : Lp ℂ ∞ (volume : Measure R3))
    {Fr₁ W₁ Fr₂ W₂ : L2 →L[ℂ] L2} {Vb₁ Vb₂ : R3 → ℝ} {hVm₁ : Measurable Vb₁}
    {hVm₂ : Measurable Vb₂} {Mb : ℝ} {hVM₁ : ∀ x, Vb₁ x ≤ Mb} {hVM₂ : ∀ x, Vb₂ x ≤ Mb}
    {C δ δ' Mlow₁ Mlow₂ : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hP₁ : TailPackage hτ R P (molR T (expW h₁) h₁) Vg₁ (molV T (expW h₁) h₁ - Vg₁)
      (molG T (expW h₁) h₁) hVm₁ hVM₁ δ δ' C Mlow₁ Fr₁ W₁)
    (hP₂ : TailPackage hτ R P (molR T (expW h₂) h₂) Vg₂ (molV T (expW h₂) h₂ - Vg₂)
      (molG T (expW h₂) h₂) hVm₂ hVM₂ δ δ' C Mlow₂ Fr₂ W₂)
    (hV0₁ : ∀ x, 0 ≤ Vb₁ x) (hV0₂ : ∀ x, 0 ≤ Vb₂ x)
    (hVt₁ : ((molV T (expW h₁) h₁ - Vg₁ : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun x => (Vb₁ x : ℂ))
    (hVt₂ : ((molV T (expW h₂) h₂ - Vg₂ : Lp ℂ ∞ (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun x => (Vb₂ x : ℂ))
    (hVi₁ : Integrable Vb₁) (hVi₂ : Integrable Vb₂)
    {M₁p M₁m M₂p M₂m : ℝ}
    (h₁p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) Vg₁ (molG T (expW h₁) h₁)) M₁p)
    (h₁m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₁) h₁) Vg₁ (molG T (expW h₁) h₁)) M₁m)
    (h₂p : BesselBound (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) Vg₂ (molG T (expW h₂) h₂)) M₂p)
    (h₂m : BesselBound (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
      (molR T (expW h₂) h₂) Vg₂ (molG T (expW h₂) h₂)) M₂m)
    {QA QB : Weights →L[ℂ] Weights}
    (hsplit : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB)
    {MA : ℝ} (hA : BesselBound QA MA) (hB : TrSummable wBasis QB)
    (hPB : TrSummable wBasis
      ((compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection ∘L
        QB ∘L
      (compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection)) :
    trNormQT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F e3 ≤
      ENNReal.ofReal (2 * C * ((√M₁m + √(∫ x, Vb₁ x)) * (√M₁p + √(∫ x, Vb₁ x)))) +
      ENNReal.ofReal (2 * C * ((√M₂m + √(∫ x, Vb₂ x)) * (√M₂p + √(∫ x, Vb₂ x)))) +
      ENNReal.ofReal (2 * (√((Mlow₁ + Mlow₂) / δ +
        4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ') * √MA)) +
      trNormW QB +
      trNormW ((compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection ∘L
        QB ∘L
      (compat Fr₁ Fr₂ W₁ W₂
        (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
        (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
          (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂))).starProjection) := by
  have hadd₁ : Vg₁ + (molV T (expW h₁) h₁ - Vg₁) = molV T (expW h₁) h₁ := add_sub_cancel _ _
  have hadd₂ : Vg₂ + (molV T (expW h₂) h₂ - Vg₂) = molV T (expW h₂) h₂ := add_sub_cancel _ _
  obtain ⟨hW₁, hW₂⟩ := inverses_of_tailPackage hτ P _ _ _ _ _ _ _ _ hP₁ hP₂
  have hcoef₁' : ∀ᵐ x ∂(volume : Measure R3), molR T (expW h₁) h₁ x = coefR (expW h₁)
      (molChi T h₁) x ∧ (Vg₁ + (molV T (expW h₁) h₁ - Vg₁)) x = coefV (expW h₁) (molChi T h₁) x ∧
      ∀ m, molG T (expW h₁) h₁ m x = coefG (expW h₁) (molChi T h₁) m x := by
    rw [hadd₁]; exact hcoef₁
  have hcoef₂' : ∀ᵐ x ∂(volume : Measure R3), molR T (expW h₂) h₂ x = coefR (expW h₂)
      (molChi T h₂) x ∧ (Vg₂ + (molV T (expW h₂) h₂ - Vg₂)) x = coefV (expW h₂) (molChi T h₂) x ∧
      ∀ m, molG T (expW h₂) h₂ m x = coefG (expW h₂) (molChi T h₂) m x := by
    rw [hadd₂]; exact hcoef₂
  have hηr₁' : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₁) h₁ x = 0 ∧
      (Vg₁ + (molV T (expW h₁) h₁ - Vg₁)) x = 0 ∧ ∀ m, molG T (expW h₁) h₁ m x = 0) := by
    rw [hadd₁]; exact hηr₁
  have hηr₂' : ∀ᵐ x ∂(volume : Measure R3), P.η x ^ 2 = 1 ∨ (molR T (expW h₂) h₂ x = 0 ∧
      (Vg₂ + (molV T (expW h₂) h₂ - Vg₂)) x = 0 ∧ ∀ m, molG T (expW h₂) h₂ m x = 0) := by
    rw [hadd₂]; exact hηr₂
  have hcomp := compression_of_tailPackage hτ P hR6 he3 h13 h23 hL hc_min hdtn hγ₁ hγ₂ hCγ₁ hCγ₂
    hχ₁ hχ₂ hne₁ hne₂ hc₁ hc₂ hb hout _ _ _ _ _ _ _ _ hcoef₁' hcoef₂' hηr₁' hηr₂' hW₁ hW₂
  rw [hadd₁, hadd₂] at hcomp
  obtain ⟨k₁, m₁, hk₁, hm₁, hrk₁, -, -, hWn₁, hWU₁, hUW₁, hUWU₁⟩ := hP₁
  obtain ⟨k₂, m₂, hk₂, hm₂, hrk₂, -, -, hWn₂, hWU₂, hUW₂, hUWU₂⟩ := hP₂
  have hsplit' : QT (continuous_ηC P) (hasCompactSupport_ηC P) h₁ h₂ T τ F he3 = QA + QB := hsplit
  have hη1' : ∀ x, ‖ηC P x‖ ≤ 1 := fun x => by
    simp only [ηC, Complex.norm_real, Real.norm_eq_abs]; exact hη1 x
  have e₁p := srcPlus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₁) h₁) Vg₁ _ (molG T (expW h₁) h₁) hVm₁ hVM₁ hV0₁ hVt₁
  have e₁m := srcMinus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₁) h₁) Vg₁ _ (molG T (expW h₁) h₁) hVm₁ hVM₁ hV0₁ hVt₁
  have e₂p := srcPlus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₂) h₂) Vg₂ _ (molG T (expW h₂) h₂) hVm₂ hVM₂ hV0₂ hVt₂
  have e₂m := srcMinus_add_tail hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
    (molR T (expW h₂) h₂) Vg₂ _ (molG T (expW h₂) h₂) hVm₂ hVM₂ hV0₂ hVt₂
  rw [hadd₁] at e₁p e₁m
  rw [hadd₂] at e₂p e₂m
  have s₁p := besselBound_tailSrc (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3 hVm₁
    hVM₁ hV0₁ hη1' hVi₁
  have s₁m := besselBound_tailSrcConj (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3
    hVm₁ hVM₁ hV0₁ hη1' hVi₁
  have s₂p := besselBound_tailSrc (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3 hVm₂
    hVM₂ hV0₂ hη1' hVi₂
  have s₂m := besselBound_tailSrcConj (τ := τ) F (continuous_ηC P) (hasCompactSupport_ηC P) e3
    hVm₂ hVM₂ hV0₂ hη1' hVi₂
  obtain ⟨hNs, hNb⟩ := trNormB_compress_split_sub_le wBasis
    (isSelfAdjoint_starProjection (compat Fr₁ Fr₂ W₁ W₂
      (srcPlus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁))
      (srcMinus hτ.ne' F (continuous_ηC P) (hasCompactSupport_ηC P) he3 P.Lφ P.Ld
        (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)))).adjoint_eq
    (Submodule.starProjection_norm_le _) h₁m s₁m h₁p s₁p h₂m s₂m h₂p s₂p
    hWn₁ hWU₁ hUW₁ hUWU₁ hWn₂ hWU₂ hUW₂ hUWU₂
  rw [← e₁p, ← e₁m, ← e₂p, ← e₂m] at hNs hNb
  have hbd := trNormW_le_of_compression_gen hrk₁ hrk₂ (Q := QT (continuous_ηC P)
    (hasCompactSupport_ηC P) h₁ h₂ T τ F he3) hcomp hNs hNb hsplit' hA hB hPB
  have hr₁ := rank_le_of_tailPackage hδ hδ' hk₁ hm₁
  have hr₂ := rank_le_of_tailPackage hδ hδ' hk₂ hm₂
  have hK : (((k₁ + 4 * m₁) + (k₂ + 4 * m₂) : ℕ) : ℝ) ≤ (Mlow₁ + Mlow₂) / δ +
      4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ' := by
    push_cast at hr₁ hr₂ ⊢
    have e : 4 * (τ * ballE R / (8 * π ^ 3) * ((∫ x, Vb₁ x) + ∫ x, Vb₂ x)) / δ' =
        4 * (τ * ballE R / (8 * π ^ 3) * ∫ x, Vb₁ x) / δ' +
          4 * (τ * ballE R / (8 * π ^ 3) * ∫ x, Vb₂ x) / δ' := by ring
    rw [e, add_div]
    linarith
  unfold trNormQT
  rw [dite_eq_left_of_eq_true (eq_true he3)]
  refine hbd.trans ?_
  gcongr

end Frame

end MathlibExt.Analysis.Scattering.W12SourceTailSplit3D
