/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12HighCoercive3D
public import MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
import Mathlib

/-!
# The per-frame inverse of `𝒯 - 𝓕` with a positive tail (RC1, PT4a + PT4b)

`lem:step7c-w12` of arXiv 2612.17170v3, the paragraph "The positive tail and the inverse",
for one fixed `(T, τ, F)`.

* **PT4b (tail identity).** For `V = V_g + V_t` with `V_t = V_b` a.e., `V_b ≥ 0`,
  `𝒯(formR … V …) = 𝒯(formR … V_g …) + 𝒰 𝒰*` with `𝒰 = 𝒜 V_b^{1/2}` (`tailU`, `c = √V_b`).
* **PT4a (inverse package).** From the b3 coercivity (`exists_refOp_inverse_formR`), the b4
  Bessel bounds of the three low pieces of `T_g - S` (taken here as hypotheses `h₁ h₂ h₃`, exactly
  the hypotheses of `exists_refOp_split`), the tail bounds of `W12TailHS3D` and the abstract
  `exists_tail_inverse`: there are `Fr` (the paper's `𝓕`) of rank `≤ k₁ + 4m` and `W` with
  `(𝒯 - Fr) W = 1 = W (𝒯 - Fr)`, `‖W‖, ‖W𝒰‖, ‖𝒰*W‖, ‖𝒰*W𝒰‖ ≤ 2C`, where
  `δ k₁ ≤ M₁ + M₂ + M₃` and `δ' m ≤ τ·ballE R/(8π³) ∫ V_b`.

`C` bounds `‖S‖` and `‖S⁻¹‖`; it is a hypothesis here (`hCS`), since the crude bound
`‖S‖ ≤ 1 + ‖T_g‖` of b3 is not uniform in `τ`.

Status: PT4a + PT4b. The b4 bounds are hypotheses until the "Bound the error pieces" thread lands
`besselBound_refPieces`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TailInverse3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: PT4b, the tail identity -/

section Tail

variable {τ : ℝ} {F : HabFrame}

theorem mulCoef_add (c₁ c₂ : Lp ℂ ∞ (volume : Measure R3)) :
    mulCoef (c₁ + c₂) = mulCoef c₁ + mulCoef c₂ := by
  simp [mulCoef, map_add]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem coefForm_add (c₁ c₂ : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2) :
    coefForm (c₁ + c₂) L₁ L₂ = coefForm c₁ L₁ L₂ + coefForm c₂ L₁ L₂ := by
  ext w z
  simp only [coefForm_apply, add_apply, mulCoef_add, inner_add_right]

theorem formR_add_V (ζ : Fin 3 → ℂ) (r V₁ V₂ : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2) :
    formR ζ r (V₁ + V₂) G Lφ Ld = formR ζ r V₁ G Lφ Ld + coefForm V₂ Lφ Lφ := by
  rw [formR, formR, coefForm_add]
  abel

end Tail

section TailOp

variable {τ : ℝ} {F : HabFrame}


/-- `⟪f, V_t g⟫ = ⟪√V_b f, √V_b g⟫` when `V_t = V_b ≥ 0` a.e. -/
theorem inner_mulCoef_eq_sqrt {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ}
    (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x) {Vt : Lp ℂ ∞ (volume : Measure R3)}
    (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ)) (f g : L2) :
    ⟪f, mulCoef Vt g⟫_ℂ = ⟪mulCoef (sqrtCoef hVm hVM) f, mulCoef (sqrtCoef hVm hVM) g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef Vt g, coeFn_mulCoef (sqrtCoef hVm hVM) f,
    coeFn_mulCoef (sqrtCoef hVm hVM) g, coeFn_sqrtCoef hVm hVM, hVt] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  simp only [sqrtFn, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hs : ((√(Vb x) : ℝ) : ℂ) * ((√(Vb x) : ℝ) : ℂ) = (Vb x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hV0 x)]
  linear_combination (-(starRingEnd ℂ (f x) * g x)) * hs

/-- **PT4b.** `𝒯(formR … (V_g + V_t) …) = 𝒯(formR … V_g …) + 𝒰 𝒰*`, `𝒰 = tailU … (√V_b)`. -/
theorem opT_formR_add_tail (hτ : τ ≠ 0) (ζ : Fin 3 → ℂ) (r Vg Vt : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : HabXDotSp τ F →L[ℂ] L2)
    (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2) {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ}
    (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVt : (Vt : R3 → ℂ) =ᵐ[volume] fun x => (Vb x : ℂ)) :
    opT hτ F (formR ζ r (Vg + Vt) G Lφ Ld) =
      opT hτ F (formR ζ r Vg G Lφ Ld) +
        tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ F Lφ (sqrtCoef hVm hVM)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro w
  have e1 : ⟪w, opT hτ F (formR ζ r (Vg + Vt) G Lφ Ld) z⟫_ℂ =
      ⟪w, opT hτ F (formR ζ r Vg G Lφ Ld) z⟫_ℂ +
        ⟪Lφ (opA hτ F w), mulCoef Vt (Lφ (opA hτ F z))⟫_ℂ := by
    rw [inner_opT, inner_opT, formR_add_V, add_apply,
      add_apply, coefForm_apply]
    ring
  have e2 : ⟪w, (tailU hτ F Lφ (sqrtCoef hVm hVM) ∘L
      adjoint (tailU hτ F Lφ (sqrtCoef hVm hVM))) z⟫_ℂ =
      ⟪Lφ (opA hτ F w), mulCoef Vt (Lφ (opA hτ F z))⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, adjoint_tailU, inner_tailU_tailUstar, tailUstar_apply,
      tailUstar_apply, inner_mulCoef_eq_sqrt hVm hVM hV0 hVt]
  conv_rhs => rw [add_apply, inner_add_right, e2]
  exact e1

end TailOp

/-! ## Section 2: PT4a, the per-frame inverse package -/

section Inverse

variable {τ R : ℝ} {F : HabFrame}

set_option maxHeartbeats 400000 in
-- the statement carries the b3, b4 and tail hypotheses at once; elaboration needs the margin
/-- **PT4a.** The positive-tail inverse for one `(T, τ, F)`. `T_g = 𝒯(formR ζ r V_g G Lφ Ld)`,
`𝒰 = tailU (√V_b)` on the same cut-off `η`. The b4 Bessel bounds `h₁ h₂ h₃` are hypotheses. -/
theorem exists_tail_inverse_W12 (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r Vg : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam ζ r Vg G ≤ lam * (R * τ) ^ 2)
    {M₁ M₂ M₃ : ℝ}
    (h₁ : BesselBound (lowCut τ R * opT hτ.ne' F (formR ζ r Vg G Lφ Ld) * highCut τ R) M₁)
    (h₂ : BesselBound (highCut τ R * opT hτ.ne' F (formR ζ r Vg G Lφ Ld) * lowCut τ R) M₂)
    (h₃ : BesselBound (lowCut τ R * (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) - opT0L hτ.ne' F) *
      lowCut τ R) M₃)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb)
    {C δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hC1 : max 1 (lam / 8)⁻¹ ≤ C)
    (hCS : ‖refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r Vg G Lφ Ld))‖ ≤ C)
    (hsmall : C * (3 * √δ + (C + 1) * (2 * (√δ' + √(2 * Mb) / (R * τ)) +
      (√δ' + √(2 * Mb) / (R * τ)) ^ 2)) ≤ 1 / 2) :
    ∃ Fr W : L2 →L[ℂ] L2, ∃ k₁ m : ℕ,
      δ * k₁ ≤ M₁ + M₂ + M₃ ∧ δ' * m ≤ τ * ballE R / (8 * π ^ 3) * ∫ x, Vb x ∧
      RankLe Fr (k₁ + 4 * m) ∧
      (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) +
          tailU hτ.ne' F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM))
          - Fr) * W = 1 ∧
      W * (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) +
          tailU hτ.ne' F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM))
          - Fr) = 1 ∧
      ‖W‖ ≤ 2 * C ∧ ‖W ∘L tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) ∘L W‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) ∘L W ∘L
        tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C := by
  obtain ⟨Si, hS, hS', hSi, -⟩ :=
    exists_refOp_inverse_formR hτ hR hΦ hDΦ hη hηc hη1 hLφ hLd ζ r Vg G hlam hlam1 hr hRl hK
  -- destructured one layer at a time: the one-shot pattern times out in `whnf`
  have hsp := exists_refOp_split hτ.ne' F R (opT hτ.ne' F (formR ζ r Vg G Lφ Ld)) hδ h₁ h₂ h₃
  obtain ⟨N₁, hsp⟩ := hsp
  obtain ⟨F₁, hsp⟩ := hsp
  obtain ⟨k₁, hsplit, hsp⟩ := hsp
  obtain ⟨hN₁, hsp⟩ := hsp
  obtain ⟨hF₁, hk₁⟩ := hsp
  have hR0 : 0 ≤ R := by linarith
  have hB := besselBound_tailUstar_lowCut (R := R) hτ hR0 hΦ hη hηc hη1 hLφ hVm hVM hV0 hVi
  have hEx := exists_proj_small_of_besselBound hB
    (isCompactOperator_tailUstar_lowCut (R := R) hτ hR0 hΦ hη hηc hη1 hLφ hVm hVM hV0 hVi) hδ'
  obtain ⟨E, hEx⟩ := hEx
  obtain ⟨_, hEx⟩ := hEx
  obtain ⟨hdim, hnorm⟩ := hEx
  have hP : RankLe E.starProjection (Module.finrank ℂ E) :=
    ⟨E, inferInstance, le_rfl, fun x => E.starProjection_apply_mem x⟩
  have hLP : ‖adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) ∘L
      (lowCut τ R * (1 - E.starProjection))‖ ≤ √δ' := hnorm
  have hH := norm_tailUstar_highCut_le hτ hR hΦ hη hηc hη1 hLφ hVm hVM
  have hTI := exists_tail_inverse (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) hS hS' hCS
    (hSi.trans hC1) hsplit hN₁ hF₁ (lowCut_add_highCut τ R) hH hP hLP hsmall
  obtain ⟨Fr, W, hTI⟩ := hTI
  obtain ⟨hFr, hTI⟩ := hTI
  obtain ⟨hW, hTI⟩ := hTI
  obtain ⟨hW', hTI⟩ := hTI
  obtain ⟨hWn, hTI⟩ := hTI
  obtain ⟨hWU, hUW, hUWU⟩ := hTI
  exact ⟨Fr, W, k₁, Module.finrank ℂ E, hk₁, hdim, hFr, hW, hW', hWn, hWU, hUW, hUWU⟩

end Inverse

end MathlibExt.Analysis.Scattering.W12TailInverse3D
