/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ComplexPairing3D

/-!
# The adjoint equation as a fixed point in the reflected frame (RC1 rung 1c, part 3c-ii)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7: the second solution is built
from `z₂ = W₂* C₂⁻ k`, i.e. from the adjoint equation `𝒯₂* z₂ = C₂⁻ k` ("the signs give adjoint
forms"). This file shows that the adjoint of `𝒯 = 𝒯₀ + 𝒜 ℛ 𝒜` in Haberman's frame `F` (`ζ`) is the
complex conjugate of the same operator in the reflected frame `F.neg` (`-ζ`):

  `𝒯_F(ℛ)* z = conj (𝒯_{F.neg}(ℛ') (conj z))`,

where `ℛ'(J a, J b) = ℛ(b, a)` and `J = habConjDot` (`(J g)(ξ) = conj g(-ξ)`). For the form
`formR` of Definition 2.2, `ℛ'` is `formR` at `-ζ` with the conjugated realisation. So part 3b
(`isConjSol_of_opT_eq_opSrc`) applies to the second solution in the frame `F.neg`.

* `fourier_star`: `𝓕 (conj z)(ξ) = conj (𝓕 z (-ξ))` on `L²(ℝ³)`;
* `opA_star`: `𝒜_{F.neg} (conj z) = J (𝒜_F z)`;
* `inner_habPhaseDot_conj`: `⟪J a, σ_{F.neg} J b⟫ = ⟪b, σ_F a⟫`;
* `adjoint_opT_apply`: the adjoint formula above, for any `ℛ, ℛ'` with `ℛ'(J a, J b) = ℛ(b, a)`;
* `formR_conj`: `formR` satisfies that hypothesis;
* `habRealise6_conj`: the conjugated realisation is a realisation for `F.neg`.

## Status

PARTIAL (RC1 rung 1c, part 3c-ii of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12AdjointFrame3D

open MeasureTheory Real FourierTransform SchwartzMap LineDeriv
open scoped ENNReal SchwartzMap _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: conjugation, reflection and the Fourier transform -/

section Conj

variable (τ : ℝ) (F : HabFrame)

theorem measurePreserving_neg_habMuDot' :
    MeasurePreserving (fun ξ : R3 => -ξ) (habMuDot τ F) (habMuDot τ F.neg) :=
  measurePreserving_neg_habWMeasure fun ξ => by rw [habWDot_neg, neg_neg]

/-- The inverse of `J`: `Ẋ^{1/2}_{-ζ} → Ẋ^{1/2}_ζ`, `h ↦ conj h(-·)`. -/
def habConjDotInv : HabXDotSp τ F.neg →L⋆[ℂ] HabXDotSp τ F :=
  (habConjL (habMuDot τ F)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot' τ F)).toContinuousLinearMap

theorem coeFn_habConjDotInv (h : HabXDotSp τ F.neg) :
    habConjDotInv τ F h =ᵐ[habMuDot τ F] fun ξ => conj (h (-ξ)) := by
  have h1 := Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot' τ F) h)
  have h2 := Lp.coeFn_compMeasurePreserving h (measurePreserving_neg_habMuDot' τ F)
  have hJ : habConjDotInv τ F h = star (Lp.compMeasurePreserving (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot' τ F) h) := rfl
  rw [hJ]
  filter_upwards [h1, h2] with ξ e1 e2
  rw [e1, Pi.star_apply, e2, Function.comp_apply, Complex.star_def]

theorem habConjDotInv_habConjDot (g : HabXDotSp τ F) : habConjDotInv τ F (habConjDot τ F g) = g := by
  refine Lp.ext ?_
  have h1 := coeFn_habConjDotInv τ F (habConjDot τ F g)
  have h2 := (measurePreserving_neg_habMuDot' τ F).quasiMeasurePreserving.ae_eq_comp
    (coeFn_habConjDot τ F g)
  filter_upwards [h1, h2] with ξ e1 e2
  rw [e1]
  dsimp only [Function.comp_apply] at e2
  rw [e2, neg_neg, Complex.conj_conj]

theorem habConjDot_habConjDotInv (h : HabXDotSp τ F.neg) : habConjDot τ F (habConjDotInv τ F h) = h := by
  refine Lp.ext ?_
  have h1 := coeFn_habConjDot τ F (habConjDotInv τ F h)
  have h2 := (measurePreserving_neg_habMuDot τ F).quasiMeasurePreserving.ae_eq_comp
    (coeFn_habConjDotInv τ F h)
  filter_upwards [h1, h2] with ξ e1 e2
  rw [e1]
  dsimp only [Function.comp_apply] at e2
  rw [e2, neg_neg, Complex.conj_conj]

/-- The reflection `z ↦ z(-·)` of `L²(ℝ³)`. -/
def negL2 : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : R3 => -ξ)
    (Measure.measurePreserving_neg (volume : Measure R3))).toContinuousLinearMap

theorem coeFn_negL2 (z : L2) : (negL2 z : R3 → ℂ) =ᵐ[volume] fun ξ => z (-ξ) :=
  Lp.coeFn_compMeasurePreserving z (Measure.measurePreserving_neg volume)

/-- **`L²` Fourier conjugation law on `ℝ³`**: `𝓕 (conj z) = conj (𝓕 z (-·))`. -/
theorem fourier_star_eq (z : L2) : (𝓕 (star z) : L2) = star (negL2 (𝓕 z : L2)) := by
  have hcont1 : Continuous (fun g : L2 => (𝓕 (star g) : L2)) :=
    (Lp.fourierTransformₗᵢ R3 ℂ).continuous.comp (habConjL volume).continuous
  have hcont2 : Continuous (fun g : L2 => star (negL2 (𝓕 g : L2))) :=
    (habConjL volume).continuous.comp (negL2.continuous.comp (Lp.fourierTransformₗᵢ R3 ℂ).continuous)
  refine (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (μ := (volume : Measure R3)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on z (isClosed_eq hcont1 hcont2) fun φ => ?_
  let fφ : L2 := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3) φ
  have hconj_toLp : star fφ = (schwartzConj φ).toLp 2 (volume : Measure R3) := by
    apply Lp.ext
    have h2 : (fφ : R3 → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
    filter_upwards [Lp.coeFn_star fφ, h2, (schwartzConj φ).coeFn_toLp 2 volume] with x h1 h2' h3
    rw [h1, Pi.star_apply, h2', h3, schwartzConj_apply, Complex.star_def]
  have hL : (𝓕 (star fφ) : L2) = (𝓕 (schwartzConj φ)).toLp 2 (volume : Measure R3) := by
    rw [hconj_toLp, SchwartzMap.toLp_fourier_eq]
  have hFφ : (𝓕 fφ : L2) = (𝓕 φ).toLp 2 (volume : Measure R3) := SchwartzMap.toLp_fourier_eq φ
  change (𝓕 (star fφ) : L2) = star (negL2 (𝓕 fφ : L2))
  rw [hL, hFφ]
  apply Lp.ext
  have hneg_ae := coeFn_negL2 ((𝓕 φ).toLp 2 (volume : Measure R3))
  have hFφ_neg := (Measure.measurePreserving_neg (volume : Measure R3)).quasiMeasurePreserving.ae_eq_comp
    ((𝓕 φ).coeFn_toLp 2 volume)
  filter_upwards [(𝓕 (schwartzConj φ)).coeFn_toLp 2 volume, Lp.coeFn_star (negL2 _), hneg_ae,
    hFφ_neg] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3]
  dsimp only [Function.comp_apply] at h4
  rw [h4, fourier_schwartzConj, Complex.star_def]

theorem coeFn_fourier_star (z : L2) :
    (𝓕 (star z) : L2) =ᵐ[volume] fun ξ => conj ((𝓕 z : L2) (-ξ)) := by
  rw [fourier_star_eq]
  filter_upwards [Lp.coeFn_star (negL2 (𝓕 z : L2)), coeFn_negL2 (𝓕 z : L2)] with ξ h1 h2
  rw [h1, Pi.star_apply, h2, Complex.star_def]

end Conj

theorem habPhase_neg (τ : ℝ) (F : HabFrame) (ξ : R3) : habPhase τ F.neg ξ = habPhase τ F (-ξ) := by
  simp only [habPhase, habSym_neg, freq, smul_neg]

/-- **`⟪J a, σ_{-ζ} J b⟫ = ⟪b, σ_ζ a⟫`.** -/
theorem inner_habPhaseDot_conj (τ : ℝ) (F : HabFrame) (a b : HabXDotSp τ F) :
    ⟪habConjDot τ F a, habPhaseDot τ F.neg (habConjDot τ F b)⟫_ℂ =
      ⟪b, habPhaseDot τ F a⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hJa := coeFn_habConjDot τ F a
  have hJb := coeFn_habConjDot τ F b
  have hσ := coeFn_habPhaseMul (μ := habMuDot τ F.neg) (measurable_habPhase τ F.neg)
    (norm_habPhase τ F.neg) (habConjDot τ F b)
  have hσa := coeFn_habPhaseMul (μ := habMuDot τ F) (measurable_habPhase τ F)
    (norm_habPhase τ F) a
  have e : ∀ᵐ ξ ∂(habMuDot τ F.neg),
      ⟪(habConjDot τ F a : R3 → ℂ) ξ, (habPhaseDot τ F.neg (habConjDot τ F b) : R3 → ℂ) ξ⟫_ℂ =
        (fun ζ => ⟪(b : R3 → ℂ) ζ, (habPhaseDot τ F a : R3 → ℂ) ζ⟫_ℂ) (-ξ) := by
    have hσa' := (measurePreserving_neg_habMuDot τ F).quasiMeasurePreserving.ae_eq_comp hσa
    filter_upwards [hJa, hJb, hσ, hσa'] with ξ e1 e2 e3 e4
    dsimp only [Function.comp_apply] at e4
    change ⟪_, (habPhaseMul (measurable_habPhase τ F.neg) (norm_habPhase τ F.neg)
      (habConjDot τ F b) : R3 → ℂ) ξ⟫_ℂ =
        ⟪_, (habPhaseMul (measurable_habPhase τ F) (norm_habPhase τ F) a : R3 → ℂ) (-ξ)⟫_ℂ
    rw [e3, e4, e1, e2, habPhase_neg]
    simp only [RCLike.inner_apply, Complex.conj_conj]
    ring
  rw [integral_congr_ae e]
  exact (measurePreserving_neg_habMuDot τ F).integral_comp
    (MeasurableEquiv.neg R3).measurableEmbedding
    (fun ζ => ⟪(b : R3 → ℂ) ζ, (habPhaseDot τ F a : R3 → ℂ) ζ⟫_ℂ)

/-! ## Section 2: `𝒜`, `σ` and `𝒯₀` under conjugation -/

section Ops

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame)

include hτ in
/-- **`𝒜_{-ζ} (conj z) = J (𝒜_ζ z)`.** -/
theorem opA_star (z : L2) : opA hτ F.neg (star z) = habConjDot τ F (opA hτ F z) := by
  refine Lp.ext ?_
  have h1 := coeFn_opA hτ F.neg (star z)
  have h2 := (habWMeasure_ac (habWDot τ F.neg)).ae_le (coeFn_fourier_star z)
  have h3 := coeFn_habConjDot τ F (opA hτ F z)
  have h4 := (measurePreserving_neg_habMuDot τ F).quasiMeasurePreserving.ae_eq_comp
    (coeFn_opA hτ F z)
  filter_upwards [h1, h2, h3, h4] with ξ e1 e2 e3 e4
  rw [e1, e2, e3]
  dsimp only [Function.comp_apply] at e4
  rw [e4, map_mul, wInvSqrt, wInvSqrt, Complex.conj_ofReal, habWDot_neg]

/-- `⟪w, conj y⟫ = conj ⟪conj w, y⟫` on `L²(ℝ³)`. -/
theorem inner_star_right (w y : L2) : ⟪w, star y⟫_ℂ = conj ⟪star w, y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star y, Lp.coeFn_star w] with x h1 h2
  rw [h1, h2]
  simp only [Pi.star_apply, RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_conj]

include hτ in
/-- **The adjoint of `𝒯` is `𝒯` in the reflected frame, conjugated.** If `ℛ'(J a, J b) = ℛ(b, a)`,
then `𝒯_ζ(ℛ)* z = conj (𝒯_{-ζ}(ℛ') (conj z))`. -/
theorem adjoint_opT_apply (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ)
    (R' : HabXDotSp τ F.neg →L⋆[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ)
    (hR : ∀ a b, R' (habConjDot τ F a) (habConjDot τ F b) = R b a) (z : L2) :
    ContinuousLinearMap.adjoint (opT hτ F R) z = star (opT hτ F.neg R' (star z)) := by
  refine ext_inner_left ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_star_right, inner_opT, opA_star hτ F,
    opA_star hτ F, inner_habPhaseDot_conj, hR, ← inner_opT, inner_conj_symm]

include hτ in
/-- **The adjoint equation is a fixed-point equation in the reflected frame**:
`𝒯_ζ(ℛ)* z = y ↔ 𝒯_{-ζ}(ℛ') (conj z) = conj y`. -/
theorem adjoint_opT_eq_iff (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ)
    (R' : HabXDotSp τ F.neg →L⋆[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ)
    (hR : ∀ a b, R' (habConjDot τ F a) (habConjDot τ F b) = R b a) (z y : L2) :
    ContinuousLinearMap.adjoint (opT hτ F R) z = y ↔ opT hτ F.neg R' (star z) = star y := by
  rw [adjoint_opT_apply hτ F R R' hR]
  constructor
  · rintro rfl; rw [star_star]
  · intro h; rw [h, star_star]

end Ops

/-! ## Section 3: the perturbation form under conjugation -/

section Form

variable {X X' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] (J : X → X')

theorem star_sub_L2 (f g : L2) : star (f - g) = star f - star g := by
  rw [sub_eq_add_neg, star_add_Lp, ← neg_one_smul ℂ g, star_smul_Lp, map_neg, map_one,
    neg_one_smul, sub_eq_add_neg]

theorem comb_add_conj {L M : X →L[ℂ] L2} {L' M' : X' →L[ℂ] L2}
    (hL : ∀ a, L' (J a) = star (L a)) (hM : ∀ a, M' (J a) = star (M a)) (c : ℂ) (a : X) :
    (L' + c • M') (J a) = star ((L + (starRingEnd ℂ) c • M) a) := by
  rw [add_apply, add_apply,
    smul_apply, smul_apply, hL, hM, star_add_Lp,
    star_smul_Lp, Complex.conj_conj]

theorem comb_sub_conj {L M : X →L[ℂ] L2} {L' M' : X' →L[ℂ] L2}
    (hL : ∀ a, L' (J a) = star (L a)) (hM : ∀ a, M' (J a) = star (M a)) (c : ℂ) (a : X) :
    (L' - c • M') (J a) = star ((L - (starRingEnd ℂ) c • M) a) := by
  rw [sub_apply, sub_apply,
    smul_apply, smul_apply, hL, hM, star_sub_L2,
    star_smul_Lp, Complex.conj_conj]

/-- `∫ c (L₁' J b) conj(L₂' J a) = ∫ c (L₂ a) conj(L₁ b)` when `L' J = conj L`. -/
theorem coefForm_conj (c : Lp ℂ ∞ (volume : Measure R3)) {L₁ L₂ : X →L[ℂ] L2}
    {L₁' L₂' : X' →L[ℂ] L2} (h₁ : ∀ a, L₁' (J a) = star (L₁ a))
    (h₂ : ∀ a, L₂' (J a) = star (L₂ a)) (a b : X) :
    coefForm c L₁' L₂' (J a) (J b) = coefForm c L₂ L₁ b a := by
  rw [coefForm_eq_integral, coefForm_eq_integral, h₁, h₂]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star (L₁ b), Lp.coeFn_star (L₂ a)] with x e1 e2
  rw [e1, e2]
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_conj]
  ring

/-- **The form (2.5) under conjugation**: `ℛ_{-ζ}(J a, J b) = ℛ_ζ(b, a)` for realisations with
`L' J = conj L`. -/
theorem formR_conj (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) {Lφ : X →L[ℂ] L2} {Ld : Fin 3 → X →L[ℂ] L2}
    {Lφ' : X' →L[ℂ] L2} {Ld' : Fin 3 → X' →L[ℂ] L2}
    (hφ : ∀ a, Lφ' (J a) = star (Lφ a)) (hd : ∀ m a, Ld' m (J a) = star (Ld m a)) (a b : X) :
    formR (-ζ) r V G Lφ' Ld' (J a) (J b) = formR ζ r V G Lφ Ld b a := by
  rw [formR_apply, formR_apply]
  have h1 : ∀ m, coefForm r (Ld' m + (-ζ) m • Lφ') (Ld' m - (starRingEnd ℂ) ((-ζ) m) • Lφ')
      (J a) (J b) = coefForm r (Ld m + ζ m • Lφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ) b a := by
    intro m
    refine coefForm_conj J r (fun x => ?_) (fun x => ?_) a b
    · rw [comb_add_conj J (hd m) hφ]
      congr 2
      ext1 y
      simp [sub_eq_add_neg]
    · rw [comb_sub_conj J (hd m) hφ]
      congr 2
      ext1 y
      simp [sub_eq_add_neg]
  have h2 : ∀ m, coefForm (G m) (Ld' m) Lφ' (J a) (J b) + coefForm (G m) Lφ' (Ld' m) (J a) (J b) =
      coefForm (G m) (Ld m) Lφ b a + coefForm (G m) Lφ (Ld m) b a := by
    intro m
    rw [coefForm_conj J (G m) (hd m) hφ, coefForm_conj J (G m) hφ (hd m), add_comm]
  simp only [h1, h2, coefForm_conj J V hφ hφ]

end Form

/-! ## Section 4: the adjoint of `𝒯 = 𝒯₀ + 𝒜 ℛ 𝒜` for the form (2.5) -/

section Adjoint

variable {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame)

theorem habZeta_neg_fun (τ : ℝ) (F : HabFrame) : habZeta τ F.neg = -habZeta τ F :=
  funext (habZeta_neg τ F)

include hτ in
/-- **`𝒯_ζ* = conj ∘ 𝒯_{-ζ} ∘ conj`** for the form (2.5) with conjugated realisations. -/
theorem adjoint_opT_formR_apply (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    {Lφ' : HabXDotSp τ F.neg →L[ℂ] L2} {Ld' : Fin 3 → HabXDotSp τ F.neg →L[ℂ] L2}
    (hφ : ∀ a, Lφ' (habConjDot τ F a) = star (Lφ a))
    (hd : ∀ m a, Ld' m (habConjDot τ F a) = star (Ld m a)) (z : L2) :
    ContinuousLinearMap.adjoint (opT hτ F (formR (habZeta τ F) r V G Lφ Ld)) z =
      star (opT hτ F.neg (formR (habZeta τ F.neg) r V G Lφ' Ld') (star z)) := by
  refine adjoint_opT_apply hτ F _ _ (fun a b => ?_) z
  rw [habZeta_neg_fun]
  exact formR_conj (habConjDot τ F) (habZeta τ F) r V G hφ hd a b

include hτ in
/-- **The adjoint equation `𝒯₂* z = y` is the fixed-point equation `𝒯_{-ζ} (conj z) = conj y`.** -/
theorem adjoint_opT_formR_eq_iff (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    {Lφ' : HabXDotSp τ F.neg →L[ℂ] L2} {Ld' : Fin 3 → HabXDotSp τ F.neg →L[ℂ] L2}
    (hφ : ∀ a, Lφ' (habConjDot τ F a) = star (Lφ a))
    (hd : ∀ m a, Ld' m (habConjDot τ F a) = star (Ld m a)) (z y : L2) :
    ContinuousLinearMap.adjoint (opT hτ F (formR (habZeta τ F) r V G Lφ Ld)) z = y ↔
      opT hτ F.neg (formR (habZeta τ F.neg) r V G Lφ' Ld') (star z) = star y := by
  refine adjoint_opT_eq_iff hτ F _ _ (fun a b => ?_) z y
  rw [habZeta_neg_fun]
  exact formR_conj (habConjDot τ F) (habZeta τ F) r V G hφ hd a b

end Adjoint

/-! ## Section 5: the conjugated realisation -/

section Realise

variable {τ : ℝ} {F : HabFrame}

/-- The conjugated realisation map `L' = conj ∘ L ∘ J⁻¹ : Ẋ^{1/2}_{-ζ} → L²`. -/
def conjMap (L : HabXDotSp τ F →L[ℂ] L2) : HabXDotSp τ F.neg →L[ℂ] L2 :=
  (habConjL volume).comp (L.comp (habConjDotInv τ F))

theorem conjMap_apply (L : HabXDotSp τ F →L[ℂ] L2) (ψ : HabXDotSp τ F.neg) :
    conjMap L ψ = star (L (habConjDotInv τ F ψ)) := rfl

theorem conjMap_habConjDot (L : HabXDotSp τ F →L[ℂ] L2) (a : HabXDotSp τ F) :
    conjMap L (habConjDot τ F a) = star (L a) := by
  rw [conjMap_apply, habConjDotInv_habConjDot]

/-- The conjugated realisation `Φ' ψ = conj (Φ (J⁻¹ ψ))`. -/
def conjReal (Φ : HabXDotSp τ F → R3 → ℂ) : HabXDotSp τ F.neg → R3 → ℂ :=
  fun ψ x => conj (Φ (habConjDotInv τ F ψ) x)

/-- The conjugated derivative realisation `DΦ' m ψ = conj (DΦ m (J⁻¹ ψ))`. -/
def conjRealD (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) : R3 → HabXDotSp τ F.neg → R3 → ℂ :=
  fun m ψ x => conj (DΦ m (habConjDotInv τ F ψ) x)

theorem coeFn_conjMap {η : R3 → ℂ} {f : HabXDotSp τ F → R3 → ℂ} {L : HabXDotSp τ F →L[ℂ] L2}
    (hL : ∀ ψ, (L ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * f ψ x) (ψ : HabXDotSp τ F.neg) :
    (conjMap L ψ : R3 → ℂ) =ᵐ[volume]
      fun x => conj (η x) * conj (f (habConjDotInv τ F ψ) x) := by
  rw [conjMap_apply]
  filter_upwards [Lp.coeFn_star (L (habConjDotInv τ F ψ)), hL (habConjDotInv τ F ψ)] with x h1 h2
  rw [h1, Pi.star_apply, h2, Complex.star_def, map_mul]

theorem schwartzConj_schwartzConj (u : 𝓢(R3, ℂ)) : schwartzConj (schwartzConj u) = u := by
  ext x; rw [schwartzConj_apply, schwartzConj_apply, Complex.conj_conj]

theorem habConjDotInv_habEmbedDot (u : 𝓢(R3, ℂ)) :
    habConjDotInv τ F (habEmbedDot τ F.neg u) = habEmbedDot τ F (schwartzConj u) := by
  have h := habConjDot_habEmbedDot τ F (schwartzConj u)
  rw [schwartzConj_schwartzConj] at h
  rw [← h, habConjDotInv_habConjDot]

theorem lineDeriv_schwartzConj (m : R3) (u : 𝓢(R3, ℂ)) (x : R3) :
    (∂_{m} (schwartzConj u) : 𝓢(R3, ℂ)) x = conj ((∂_{m} u : 𝓢(R3, ℂ)) x) := by
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv]
  have e : (schwartzConj u : R3 → ℂ) = fun y => star (u y) :=
    funext fun y => by rw [schwartzConj_apply, Complex.star_def]
  rw [e]
  exact congrArg (fun L : R3 →L[ℝ] ℂ => L m) (Complex.conjCLE.comp_fderiv (f := ⇑u) (x := x))

/-- **The conjugated realisation is a realisation of `Ẋ^{1/2}_{-ζ}`.** -/
theorem habRealise6_conj {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hR : HabRealise6 τ F Φ DΦ) : HabRealise6 τ F.neg (conjReal Φ) (conjRealD DΦ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  refine ⟨fun u => ?_, fun m u => ?_, fun χ hχ hχc => ?_, fun m χ hχ hχc => ?_,
    fun ψ m θ hθ hθc => ?_, fun ψ χ hχ hχc => ?_⟩
  · filter_upwards [h1 (schwartzConj u)] with x hx
    simp only [conjReal, habConjDotInv_habEmbedDot, hx, schwartzConj_apply, Complex.conj_conj]
  · filter_upwards [h2 m (schwartzConj u)] with x hx
    simp only [conjRealD, habConjDotInv_habEmbedDot, hx, lineDeriv_schwartzConj,
      Complex.conj_conj]
  · obtain ⟨L, hL⟩ := h3 (fun x => conj (χ x)) (Complex.continuous_conj.comp hχ)
      (hχc.comp_left (map_zero _))
    refine ⟨conjMap L, fun ψ => ?_⟩
    filter_upwards [coeFn_conjMap hL ψ] with x hx
    rw [hx, Complex.conj_conj]; rfl
  · obtain ⟨L, hL⟩ := h4 m (fun x => conj (χ x)) (Complex.continuous_conj.comp hχ)
      (hχc.comp_left (map_zero _))
    refine ⟨conjMap L, fun ψ => ?_⟩
    filter_upwards [coeFn_conjMap hL ψ] with x hx
    rw [hx, Complex.conj_conj]; rfl
  · have hθ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => star (θ x)) :=
      (Complex.conjCLE.contDiff).comp hθ
    have hθc' : HasCompactSupport (fun x => star (θ x)) := hθc.comp_left (star_zero _)
    have key := h5 (habConjDotInv τ F ψ) m _ hθ' hθc'
    have hd : ∀ x, fderiv ℝ (fun x => star (θ x)) x m = conj (fderiv ℝ θ x m) := fun x =>
      congrArg (fun L : R3 →L[ℝ] ℂ => L m) (Complex.conjCLE.comp_fderiv (f := θ) (x := x))
    simp only [hd] at key
    have := congrArg conj key
    rw [← integral_conj, map_neg, ← integral_conj] at this
    simpa only [conjReal, conjRealD, map_mul, Complex.conj_conj, Complex.star_def] using this
  · have := (h6 (habConjDotInv τ F ψ) (fun x => conj (χ x)) (Complex.continuous_conj.comp hχ)
      (hχc.comp_left (map_zero _))).star
    convert this using 1
    funext x
    simp only [conjReal, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj]

end Realise

/-- **Part 3c-ii, packaged.** The adjoint equation `𝒯_ζ* z = y` in Haberman's frame gives the
fixed-point equation `𝒯_{-ζ} (conj z) = conj y` in the reflected frame, for the conjugated
realisation maps `conjMap Lφ`, `conjMap (Ld m)` (which realise `conj η · conjReal Φ`,
`conj η · conjRealD DΦ`, `coeFn_conjMap`). -/
theorem adjoint_fixed_conj {τ : ℝ} (hτ : τ ≠ 0) (F : HabFrame) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (Lφ : HabXDotSp τ F →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2) {z y : L2}
    (hadj : ContinuousLinearMap.adjoint (opT hτ F (formR (habZeta τ F) r V G Lφ Ld)) z = y) :
    opT hτ F.neg (formR (habZeta τ F.neg) r V G (conjMap Lφ) fun m => conjMap (Ld m)) (star z) =
      star y :=
  (adjoint_opT_formR_eq_iff hτ F r V G (conjMap_habConjDot Lφ)
    (fun m => conjMap_habConjDot (Ld m)) z y).1 hadj

end MathlibExt.Analysis.Scattering.W12AdjointFrame3D
