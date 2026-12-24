/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
public import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

/-!
# The gap expansion of Haberman's CGO solutions (AH93, CGO rung D)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, proof of Theorem 1.1 (the expansion before
(30)).

For the tilde frames `ζ̃₁ + ζ̃₂ = 2ir e₃` the CGO solutions `v_j = e^{x·ζ̃_j}(1 + ψ_j)` have
`v₁ v₂ = e_k (1 + ψ₁)(1 + ψ₂)` with `e_k = e^{2ir⟨x,e₃⟩}` (Mathlib's plane wave at
`k = -(r/π) e₃`), so the complex Brown gap is
`⟨q₁ - q₂, e_k⟩ + ⟨q₁ - q₂, e_k ψ₁⟩ + ⟨q₁ - q₂, e_k ψ₂⟩ + ⟨q₁ - q₂, e_k ψ₁ ψ₂⟩`.
The three last terms are `L₁ψ₁ + L₂ψ₂ + Bψ₁ψ₂` with norms `≤ Cε`: multiplication by `e_k` is an
isometry `Ẋ_{ζ̃₁} → Ẋ_{-ζ̃₂}` and `Ẋ_{ζ̃₂} → Ẋ_{-ζ̃₁}` (a translation on the Fourier side).

Status: PARTIAL (packaging; the gap identity joins the weak-equation rung B).

## Main results

* `habShiftDot`: Fourier-side translation `g ↦ g(· + t)` as a linear isometry
  `Ẋ_F → Ẋ_G` when the weights match; on Schwartz functions it is `ι_F u ↦ ι_G (e_t u)`
  (`habShiftDot_habEmbedDot`).
* `habWDot_tildeFrame₁_neg`, `habWDot_tildeFrame₂_neg`: the two weight identities, so
  `habShift₂₁ : Ẋ_{F̃₂} → Ẋ_{F̃₁.neg}` and `habShift₁₂ : Ẋ_{F̃₁} → Ẋ_{F̃₂.neg}` (both multiply by
  `e_k`, `k = -(r/π) e₃`).
* `habermanCGOSolutionsX_of_factors`: the product packaging `E = X₁ × X₂` of
  `HabermanCGOSolutionsX` from one model per frame.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGOGap3D

open MeasureTheory Real Set Metric SchwartzMap FourierTransform Filter Topology LineDeriv
open scoped ENNReal NNReal SchwartzMap InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Fourier-side translations of `Ẋ^{1/2}` -/

section Shift

variable {τ : ℝ} {F G : HabFrame}

/-- **Fourier-side translation** `g ↦ g(· + t)` as a linear isometry `Ẋ_F → Ẋ_G`, given
`W_G(ξ) = W_F(ξ + t)`. On the `x` side it is multiplication by `e_t`. -/
def habShiftDot (t : R3) (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t)) :
    HabXDotSp τ F →ₗᵢ[ℂ] HabXDotSp τ G :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ => ξ + t) (measurePreserving_add_habWMeasure t h)

theorem coeFn_habShiftDot (t : R3) (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t))
    (g : HabXDotSp τ F) :
    habShiftDot t h g =ᵐ[habMuDot τ G] fun ξ => g (ξ + t) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- **The shift on Schwartz functions**: `ι_F u ↦ ι_G (e_t u)`. -/
theorem habShiftDot_habEmbedDot (t : R3) (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t))
    (u : 𝓢(R3, ℂ)) :
    habShiftDot t h (habEmbedDot τ F u) = habEmbedDot τ G (planeMul t u) := by
  have hmp := measurePreserving_add_habWMeasure t h
  refine Lp.ext ?_
  have h1 := coeFn_habShiftDot t h (habEmbedDot τ F u)
  have h2 : (fun ξ => (habEmbedDot τ F u : R3 → ℂ) (ξ + t)) =ᵐ[habMuDot τ G]
      fun ξ => (𝓕 u : 𝓢(R3, ℂ)) (ξ + t) :=
    hmp.quasiMeasurePreserving.ae_eq_comp ((𝓕 u : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ F))
  have h3 := (𝓕 (planeMul t u) : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ G)
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  rw [e1, e2]
  change _ = ((𝓕 (planeMul t u) : 𝓢(R3, ℂ)).toLp 2 _ : R3 → ℂ) ξ
  rw [e3, fourier_planeMul]

theorem norm_habShiftDot_le (t : R3) (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t)) :
    ‖(habShiftDot t h).toContinuousLinearMap‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

end Shift

/-! ## Section 2: the two tilde-frame shifts (multiplication by `e_k`, `k = -(r/π) e₃`) -/

section TildeShift

variable (T : HabTriple) {τ r : ℝ}

/-- The gap frequency `k = -(r/π) e₃`: `e_k(x) = e^{2ir⟨x,e₃⟩} = e^{x·(ζ̃₁ + ζ̃₂)}`. -/
def habGapK (T : HabTriple) (r : ℝ) : R3 := -(r / π) • T.e3

/-- `W_{-ζ̃₁}(ξ) = W_{ζ̃₂}(ξ + k)`. -/
theorem habWDot_tildeFrame₁_neg (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (ξ : R3) :
    habWDot τ (tildeFrame₁ T hτ hr hr0).neg ξ =
      habWDot τ (tildeFrame₂ T hτ hr hr0) (ξ + habGapK T r) := by
  rw [habWDot_tildeFrame₂, habGapK, neg_smul, ← sub_eq_add_neg, sub_add_cancel]

/-- `W_{-ζ̃₂}(ξ) = W_{ζ̃₁}(ξ + k)`. -/
theorem habWDot_tildeFrame₂_neg (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (ξ : R3) :
    habWDot τ (tildeFrame₂ T hτ hr hr0).neg ξ =
      habWDot τ (tildeFrame₁ T hτ hr hr0) (ξ + habGapK T r) := by
  rw [habWDot_neg, habWDot_tildeFrame₂, habWDot_neg, habGapK, neg_smul]
  congr 1
  abel

/-- `e_k · : Ẋ_{ζ̃₂} → Ẋ_{-ζ̃₁}`. -/
def habShift₂₁ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) :
    HabXDotSp τ (tildeFrame₂ T hτ hr hr0) →ₗᵢ[ℂ] HabXDotSp τ (tildeFrame₁ T hτ hr hr0).neg :=
  habShiftDot (habGapK T r) (habWDot_tildeFrame₁_neg T hτ hr hr0)

/-- `e_k · : Ẋ_{ζ̃₁} → Ẋ_{-ζ̃₂}`. -/
def habShift₁₂ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) :
    HabXDotSp τ (tildeFrame₁ T hτ hr hr0) →ₗᵢ[ℂ] HabXDotSp τ (tildeFrame₂ T hτ hr hr0).neg :=
  habShiftDot (habGapK T r) (habWDot_tildeFrame₂_neg T hτ hr hr0)

theorem habShift₂₁_habEmbedDot (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (u : 𝓢(R3, ℂ)) :
    habShift₂₁ T hτ hr hr0 (habEmbedDot τ _ u) =
      habEmbedDot τ (tildeFrame₁ T hτ hr hr0).neg (planeMul (habGapK T r) u) :=
  habShiftDot_habEmbedDot _ _ u

theorem habShift₁₂_habEmbedDot (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (u : 𝓢(R3, ℂ)) :
    habShift₁₂ T hτ hr hr0 (habEmbedDot τ _ u) =
      habEmbedDot τ (tildeFrame₂ T hτ hr hr0).neg (planeMul (habGapK T r) u) :=
  habShiftDot_habEmbedDot _ _ u

/-- `e_k(x) = e^{2ir⟨x, e₃⟩}`. -/
theorem planeWave_habGapK (x : R3) :
    planeWave (habGapK T r) x = Complex.exp (2 * Complex.I * ((r * inner ℝ x T.e3 : ℝ) : ℂ)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [planeWave, habGapK, inner_smul_right]
  congr 1
  push_cast
  field_simp

end TildeShift

/-! ## Section 3: packaging `E = X₁ × X₂` -/

section Package

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The model data of one frame: a CGO equation `φ = f + Tφ` on `X` and the gap coefficients. -/
theorem norm_inl_comp_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] X) : ‖(ContinuousLinearMap.inl ℂ X Y).comp
      (A.comp (ContinuousLinearMap.fst ℂ X Y))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coe_fst', Prod.norm_def, norm_zero]
  rw [max_eq_left (norm_nonneg _)]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))

theorem norm_inr_comp_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Y →L[ℂ] Y) : ‖(ContinuousLinearMap.inr ℂ X Y).comp
      (A.comp (ContinuousLinearMap.snd ℂ X Y))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero]
  rw [max_eq_right (norm_nonneg _)]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

/-- **Product packaging of `HabermanCGOSolutionsX`.** It suffices to give, for every
admissible `(τ, r, ε, T)`, one CGO model per frame (`X₁`, `X₂` with `φ_j = f_j + T_jφ_j`) and
gap coefficients `L₁ : X₁ → ℂ`, `L₂ : X₂ → ℂ`, `B : X₁ × X₂ → ℂ`, all of norm `≤ Cε`: the
product `E = X₁ × X₂` with `T₁ = inl ∘ T'₁ ∘ fst` etc. is then a model of the target. -/
theorem habermanCGOSolutionsX_of_factors {a₁ a₂ : R3 → R3}
    (h : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r ε : ℝ) (T : HabTriple) (hτ : 1 ≤ τ) (hr0 : 0 ≤ r)
      (hr : r ≤ τ), r ≤ ρ → 0 < ε →
      HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ ε →
      HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ ε →
      ∃ (X₁ : Type) (_ : NormedAddCommGroup X₁) (_ : NormedSpace ℂ X₁) (_ : CompleteSpace X₁)
        (X₂ : Type) (_ : NormedAddCommGroup X₂) (_ : NormedSpace ℂ X₂) (_ : CompleteSpace X₂)
        (T₁ : X₁ →L[ℂ] X₁) (T₂ : X₂ →L[ℂ] X₂) (f₁ : X₁) (f₂ : X₂) (L₁ : X₁ →L[ℂ] ℂ)
        (L₂ : X₂ →L[ℂ] ℂ) (B : X₁ →L[ℂ] X₂ →L[ℂ] ℂ),
        ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
        ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
        ∀ φ₁ φ₂, φ₁ = f₁ + T₁ φ₁ → φ₂ = f₂ + T₂ φ₂ →
          ∃ (v₁r v₁i v₂r v₂i : R3 → ℝ) (dv₁r dv₁i dv₂r dv₂i : R3 → R3),
            HabBrownPairX a₁ a₂ v₁r dv₁r v₂r dv₂r ∧ HabBrownPairX a₁ a₂ v₁i dv₁i v₂i dv₂i ∧
            HabBrownPairX a₁ a₂ v₁r dv₁r v₂i dv₂i ∧ HabBrownPairX a₁ a₂ v₁i dv₁i v₂r dv₂r ∧
            habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i =
              habPotHat a₁ (-(r / π) • T.e3) - habPotHat a₂ (-(r / π) • T.e3) +
                L₁ φ₁ + L₂ φ₂ + B φ₁ φ₂) :
    HabermanCGOSolutionsX a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := h ρ
  refine ⟨C, hC, fun τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂ => ?_⟩
  obtain ⟨X₁, i₁, j₁, c₁, X₂, i₂, j₂, c₂, T₁, T₂, f₁, f₂, L₁, L₂, B, hT₁, hT₂, hf₁, hf₂, hL₁,
    hL₂, hB, hid⟩ := hsol τ r ε T hτ hr0 hr hrρ hε hs₁ hs₂
  let P₁ := ContinuousLinearMap.fst ℂ X₁ X₂
  let P₂ := ContinuousLinearMap.snd ℂ X₁ X₂
  refine ⟨X₁ × X₂, inferInstance, inferInstance, inferInstance,
    (ContinuousLinearMap.inl ℂ X₁ X₂).comp (T₁.comp P₁),
    (ContinuousLinearMap.inr ℂ X₁ X₂).comp (T₂.comp P₂), (f₁, 0), (0, f₂), L₁.comp P₁,
    L₂.comp P₂, ((B.comp P₁).flip.comp P₂).flip, (norm_inl_comp_le T₁).trans hT₁,
    (norm_inr_comp_le T₂).trans hT₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Prod.norm_def] using hf₁
  · simpa [Prod.norm_def] using hf₂
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖L₁‖ * ‖P₁‖ ≤ ‖L₁‖ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_fst_le ℂ X₁ X₂
      _ ≤ C * ε := by rw [mul_one]; exact hL₁
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖L₂‖ * ‖P₂‖ ≤ ‖L₂‖ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_snd_le ℂ X₁ X₂
      _ ≤ C * ε := by rw [mul_one]; exact hL₂
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun p q => ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    refine (B.le_opNorm₂ _ _).trans ?_
    have h1 : ‖P₁ p‖ ≤ ‖p‖ := by simp [P₁, Prod.norm_def]
    have h2 : ‖P₂ q‖ ≤ ‖q‖ := by simp [P₂, Prod.norm_def]
    gcongr
  · rintro ψ₁ ψ₂ hψ₁ hψ₂
    have e₁ : ψ₁.1 = f₁ + T₁ ψ₁.1 := by
      simpa [P₁] using congrArg Prod.fst hψ₁
    have e₂ : ψ₂.2 = f₂ + T₂ ψ₂.2 := by
      simpa [P₂] using congrArg Prod.snd hψ₂
    obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ :=
      hid ψ₁.1 ψ₂.2 e₁ e₂
    exact ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩

end Package

/-! ## Section 4: transporting realisations along the shift -/

section Transport

/-- Local a.e. equality against every continuous compactly supported cut-off is a.e. equality. -/
theorem ae_eq_of_cutoff {A B : R3 → ℂ}
    (h : ∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
      (fun x => χ x * A x) =ᵐ[volume] fun x => χ x * B x) : A =ᵐ[volume] B := by
  have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure R3), ‖x‖ ≤ n → A x = B x := by
    intro n
    let b : ContDiffBump (0 : R3) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    have hc : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp b.continuous
    have hs : HasCompactSupport fun x => (b x : ℂ) :=
      b.hasCompactSupport.comp_left Complex.ofReal_zero
    filter_upwards [h _ hc hs] with x hx hxn
    have hb : b x = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; show ‖x‖ ≤ (n : ℝ) + 1; linarith)
    simpa [hb] using hx
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_ge ‖x‖
  exact hx n hn'

theorem continuous_planeWave (t : R3) : Continuous (planeWave t) :=
  (hasTemperateGrowth_planeWave t).1.continuous

/-- `∂_m (e_t u) = e_t (∂_m u - 2πi⟨m,t⟩ u)`. -/
theorem lineDeriv_planeMul (t m : R3) (u : 𝓢(R3, ℂ)) (x : R3) :
    (∂_{m} (planeMul t u) : 𝓢(R3, ℂ)) x =
      planeWave t x * ((∂_{m} u : 𝓢(R3, ℂ)) x +
        -(2 * π * Complex.I) * ((inner ℝ m t : ℝ) : ℂ) * u x) := by
  have hfun : (⇑(planeMul t u)) = fun y => planeWave t y * u y :=
    funext (planeMul_apply t u)
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, hfun,
    fderiv_fun_mul (hasFDerivAt_planeWave t x).differentiableAt u.differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_planeWave_apply]
  ring

variable {τ : ℝ} {F G : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
  {DΦ : R3 → HabXDotSp τ F → R3 → ℂ} {Φ' : HabXDotSp τ G → R3 → ℂ}
  {DΦ' : R3 → HabXDotSp τ G → R3 → ℂ}

/-- **Transport of the realisation along the shift**: `Φ'(S ψ) = e_t Φψ` a.e. -/
theorem habRealise_shift (hR : HabRealise6 τ F Φ DΦ) (hR' : HabRealise6 τ G Φ' DΦ') (t : R3)
    (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t)) (ψ : HabXDotSp τ F) :
    Φ' (habShiftDot t h ψ) =ᵐ[volume] fun x => planeWave t x * Φ ψ x := by
  refine ae_eq_of_cutoff fun χ hχ hχc => ?_
  obtain ⟨L', hL'⟩ := hR'.2.2.1 χ hχ hχc
  obtain ⟨L, hL⟩ := hR.2.2.1 (fun x => χ x * planeWave t x) (hχ.mul (continuous_planeWave t))
    hχc.mul_right
  have heq : (L'.comp (habShiftDot t h).toContinuousLinearMap) ∘ habEmbedDot τ F =
      L ∘ habEmbedDot τ F := by
    funext u
    refine Lp.ext ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, habShiftDot_habEmbedDot]
    filter_upwards [hL' (habEmbedDot τ G (planeMul t u)), hR'.1 (planeMul t u),
      hL (habEmbedDot τ F u), hR.1 u] with x e1 e2 e3 e4
    rw [e1, e2, e3, e4, planeMul_apply]
    ring
  have hall := congrFun ((denseRange_habEmbedDot τ F).equalizer
    (L'.comp (habShiftDot t h).toContinuousLinearMap).continuous L.continuous heq) ψ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hall
  filter_upwards [hL' (habShiftDot t h ψ), hL ψ] with x e1 e2
  rw [← e1, hall, e2]
  ring

/-- **Transport of the weak derivative along the shift**:
`DΦ' m (S ψ) = e_t (DΦ m ψ - 2πi⟨m,t⟩ Φψ)` a.e. -/
theorem habRealise_shift_deriv (hR : HabRealise6 τ F Φ DΦ) (hR' : HabRealise6 τ G Φ' DΦ')
    (t : R3) (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + t)) (m : R3) (ψ : HabXDotSp τ F) :
    DΦ' m (habShiftDot t h ψ) =ᵐ[volume] fun x => planeWave t x *
      (DΦ m ψ x + -(2 * π * Complex.I) * ((inner ℝ m t : ℝ) : ℂ) * Φ ψ x) := by
  refine ae_eq_of_cutoff fun χ hχ hχc => ?_
  set c : ℂ := -(2 * π * Complex.I) * ((inner ℝ m t : ℝ) : ℂ)
  obtain ⟨L', hL'⟩ := hR'.2.2.2.1 m χ hχ hχc
  obtain ⟨LD, hLD⟩ := hR.2.2.2.1 m (fun x => χ x * planeWave t x)
    (hχ.mul (continuous_planeWave t)) hχc.mul_right
  obtain ⟨LΦ, hLΦ⟩ := hR.2.2.1 (fun x => χ x * planeWave t x) (hχ.mul (continuous_planeWave t))
    hχc.mul_right
  have hsum : ∀ ψ, (LD + c • LΦ) ψ =ᵐ[volume] fun x => χ x * (planeWave t x *
      (DΦ m ψ x + c * Φ ψ x)) := by
    intro ψ
    filter_upwards [Lp.coeFn_add (LD ψ) (c • LΦ ψ), Lp.coeFn_smul c (LΦ ψ), hLD ψ, hLΦ ψ]
      with x a1 a2 a3 a4
    rw [add_apply, smul_apply, a1, Pi.add_apply, a2,
      Pi.smul_apply, a3, a4, smul_eq_mul]
    ring
  have heq : (L'.comp (habShiftDot t h).toContinuousLinearMap) ∘ habEmbedDot τ F =
      (LD + c • LΦ) ∘ habEmbedDot τ F := by
    funext u
    refine Lp.ext ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, habShiftDot_habEmbedDot]
    filter_upwards [hL' (habEmbedDot τ G (planeMul t u)), hR'.2.1 m (planeMul t u),
      hsum (habEmbedDot τ F u), hR.1 u, hR.2.1 m u] with x e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5, lineDeriv_planeMul]
  have hall := congrFun ((denseRange_habEmbedDot τ F).equalizer
    (L'.comp (habShiftDot t h).toContinuousLinearMap).continuous (LD + c • LΦ).continuous
    heq) ψ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hall
  filter_upwards [hL' (habShiftDot t h ψ), hsum ψ] with x e1 e2
  rw [← e1, hall, e2]

end Transport

/-! ## Section 5: assembling `HabBrownPairX` from one-solution facts -/

section Pair

/-- Locally integrable and zero off a compact set: integrable. -/
theorem integrable_of_locInt_compact {f : R3 → ℝ} {K : Set R3} (hf : LocallyIntegrable f volume)
    (hK : IsCompact K) (h0 : ∀ x ∉ K, f x = 0) : Integrable f volume :=
  (hf.integrableOn_isCompact hK).integrable_of_forall_notMem_eq_zero h0

/-- **A `HabBrownPairX` pair from one-solution facts.** Each `v_j` solves its own equation with
`v_j, ∇v_j ∈ L²_loc`, and both products `v_j a_i` are in `L²_loc`; the potentials have compact
support. -/
theorem habBrownPairX_of {a₁ a₂ : R3 → R3} (hac₁ : HasCompactSupport a₁)
    (hac₂ : HasCompactSupport a₂) {v₁ v₂ : R3 → ℝ} {dv₁ dv₂ : R3 → R3}
    (h₁ : HabWeakSolR a₁ v₁ dv₁) (h₂ : HabWeakSolR a₂ v₂ dv₂) (hv₁ : MemL2Loc v₁)
    (hdv₁ : MemL2LocV dv₁) (hv₂ : MemL2Loc v₂) (hdv₂ : MemL2LocV dv₂)
    (x₁₁ : MemL2LocV fun x => v₁ x • a₁ x) (x₁₂ : MemL2LocV fun x => v₁ x • a₂ x)
    (x₂₁ : MemL2LocV fun x => v₂ x • a₁ x) (x₂₂ : MemL2LocV fun x => v₂ x • a₂ x) :
    HabBrownPairX a₁ a₂ v₁ dv₁ v₂ dv₂ := by
  have key : ∀ a : R3 → R3, HasCompactSupport a → MemL2LocV (fun x => v₁ x • a x) →
      MemL2LocV (fun x => v₂ x • a x) → Integrable (fun x =>
        ‖a x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a x)) volume := by
    intro a hac hx₁ hx₂
    have hl := ((locallyIntegrable_inner_of_memL2LocV hx₁ hx₂).sub
      (locallyIntegrable_inner_of_memL2LocV hdv₂ hx₁)).sub
      (locallyIntegrable_inner_of_memL2LocV hdv₁ hx₂)
    refine integrable_of_locInt_compact (hl.congr (Eventually.of_forall fun x => ?_)) hac
      fun x hx => ?_
    · simp only [Pi.sub_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
        real_inner_self_eq_norm_sq]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  exact ⟨⟨⟨h₁, h₂, fun a ha => by
      rcases ha with rfl | rfl
      · exact key _ hac₁ x₁₁ x₂₁
      · exact key _ hac₂ x₁₂ x₂₂⟩, ⟨h₁, hv₁, hdv₁, x₁₁⟩, ⟨h₂, hv₂, hdv₂, x₂₂⟩⟩, x₂₁, x₁₂⟩

end Pair

/-! ## Section 6: the complex gap of the four real pairs -/

section GapAlgebra

/-- The complex weak pairing `⟨q_a, V⟩ = ∫ |a|² V - Σₘ aₘ DVₘ` with a supplied gradient `DV`. -/
def habPotFormC (a : R3 → R3) (V : R3 → ℂ) (DV : R3 → Fin 3 → ℂ) : ℂ :=
  ∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * V x - ∑ m, ((a x m : ℝ) : ℂ) * DV x m

/-- The real integrand of `habBrownGap`. -/
def habPairIntegrand (a : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) (x : R3) : ℝ :=
  ‖a x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a x)

/-- The complex integrand of `⟨q_a, V₁V₂⟩` with `∇(V₁V₂) = V₁∇V₂ + V₂∇V₁`. -/
def habPairIntegrandC (a : R3 → R3) (V₁ : R3 → ℂ) (DV₁ : R3 → Fin 3 → ℂ) (V₂ : R3 → ℂ)
    (DV₂ : R3 → Fin 3 → ℂ) (x : R3) : ℂ :=
  ((‖a x‖ ^ 2 : ℝ) : ℂ) * (V₁ x * V₂ x) - ∑ m, ((a x m : ℝ) : ℂ) * (V₁ x * DV₂ x m + V₂ x * DV₁ x m)

/-- Pointwise: the complex integrand is the `Re/Im` combination of the four real ones. -/
theorem habPairIntegrandC_eq (a : R3 → R3) (V₁ : R3 → ℂ) (DV₁ : R3 → Fin 3 → ℂ) (V₂ : R3 → ℂ)
    (DV₂ : R3 → Fin 3 → ℂ) (x : R3) :
    habPairIntegrandC a V₁ DV₁ V₂ DV₂ x =
      ((habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y)) (fun y => (V₂ y).re)
          (fun y => reVec (DV₂ y)) x -
        habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y)) (fun y => (V₂ y).im)
          (fun y => imVec (DV₂ y)) x : ℝ) : ℂ) +
      ((habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y)) (fun y => (V₂ y).im)
          (fun y => imVec (DV₂ y)) x +
        habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y)) (fun y => (V₂ y).re)
          (fun y => reVec (DV₂ y)) x : ℝ) : ℂ) * Complex.I := by
  simp only [habPairIntegrandC, habPairIntegrand, real_inner_eq_sum, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, reVec_apply, imVec_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- **The complex Brown gap as one complex integral**, given integrability of the eight real
integrands. -/
theorem habBrownGapC_eq_integral {a₁ a₂ : R3 → R3} (V₁ : R3 → ℂ) (DV₁ : R3 → Fin 3 → ℂ)
    (V₂ : R3 → ℂ) (DV₂ : R3 → Fin 3 → ℂ)
    (hi : ∀ a, (a = a₁ ∨ a = a₂) →
      Integrable (habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y))
        (fun y => (V₂ y).re) (fun y => reVec (DV₂ y))) volume ∧
      Integrable (habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y))
        (fun y => (V₂ y).im) (fun y => imVec (DV₂ y))) volume ∧
      Integrable (habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y))
        (fun y => (V₂ y).im) (fun y => imVec (DV₂ y))) volume ∧
      Integrable (habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y))
        (fun y => (V₂ y).re) (fun y => reVec (DV₂ y))) volume) :
    habBrownGapC a₁ a₂ (fun y => (V₁ y).re) (fun y => reVec (DV₁ y)) (fun y => (V₁ y).im)
        (fun y => imVec (DV₁ y)) (fun y => (V₂ y).re) (fun y => reVec (DV₂ y))
        (fun y => (V₂ y).im) (fun y => imVec (DV₂ y)) =
      (∫ x, habPairIntegrandC a₁ V₁ DV₁ V₂ DV₂ x) - ∫ x, habPairIntegrandC a₂ V₁ DV₁ V₂ DV₂ x := by
  have hC : ∀ a, (a = a₁ ∨ a = a₂) → ∫ x, habPairIntegrandC a V₁ DV₁ V₂ DV₂ x =
      (((∫ x, habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y))
          (fun y => (V₂ y).re) (fun y => reVec (DV₂ y)) x) -
        ∫ x, habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y))
          (fun y => (V₂ y).im) (fun y => imVec (DV₂ y)) x : ℝ) : ℂ) +
      (((∫ x, habPairIntegrand a (fun y => (V₁ y).re) (fun y => reVec (DV₁ y))
          (fun y => (V₂ y).im) (fun y => imVec (DV₂ y)) x) +
        ∫ x, habPairIntegrand a (fun y => (V₁ y).im) (fun y => imVec (DV₁ y))
          (fun y => (V₂ y).re) (fun y => reVec (DV₂ y)) x : ℝ) : ℂ) * Complex.I := by
    intro a ha
    obtain ⟨i1, i2, i3, i4⟩ := hi a ha
    simp_rw [habPairIntegrandC_eq]
    rw [integral_add ((i1.sub i2).ofReal) (((i3.add i4).ofReal).mul_const _),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_sub i1 i2,
      integral_add i3 i4]
  rw [hC a₁ (Or.inl rfl), hC a₂ (Or.inr rfl)]
  simp only [habBrownGapC, habBrownGap, habPotFormR]
  have e : ∀ a (v₁ : R3 → ℝ) dv₁ (v₂ : R3 → ℝ) dv₂, (∫ x, ‖a x‖ ^ 2 * (v₁ x * v₂ x) -
      inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a x)) =
      ∫ x, habPairIntegrand a v₁ dv₁ v₂ dv₂ x := fun _ _ _ _ _ => rfl
  simp only [e]
  obtain ⟨j1, j2, j3, j4⟩ := hi a₁ (Or.inl rfl)
  obtain ⟨k1, k2, k3, k4⟩ := hi a₂ (Or.inr rfl)
  push_cast
  ring

end GapAlgebra

/-! ## Section 7: `v₁v₂ = e_k (1 + f₁)(1 + f₂)` for the tilde frames, and the four-term split -/

section Product

variable (T : HabTriple) {τ r : ℝ}

/-- The gradient coefficient of `e_k`: `∂ₘ e_k = cₘ e_k`, `cₘ = -2πi⟨eₘ, k⟩`. -/
def habGapC (T : HabTriple) (r : ℝ) (m : Fin 3) : ℂ :=
  -(2 * π * Complex.I) * ((inner ℝ (unitE m) (habGapK T r) : ℝ) : ℂ)

theorem habGapC_eq (m : Fin 3) : habGapC T r m = 2 * Complex.I * ((r * T.e3 m : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [habGapC, habGapK, unitE, EuclideanSpace.inner_single_left, inner_smul_right,
    map_one, one_mul]
  push_cast
  field_simp

theorem habZeta_tilde_add_eq (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (m : Fin 3) :
    habZeta τ (tildeFrame₁ T hτ hr hr0) m + habZeta τ (tildeFrame₂ T hτ hr hr0) m =
      habGapC T r m := by
  rw [habZeta_tilde_add, habGapC_eq]

theorem habCGOExp_tilde_mul (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (x : R3) :
    habCGOExp τ (tildeFrame₁ T hτ hr hr0) x * habCGOExp τ (tildeFrame₂ T hτ hr hr0) x =
      planeWave (habGapK T r) x := by
  rw [habCGOExp, habCGOExp, ← Complex.exp_add, ← Finset.sum_add_distrib, planeWave_habGapK]
  congr 1
  simp_rw [← add_mul, habZeta_tilde_add T hτ hr hr0, real_inner_eq_sum, Fin.sum_univ_three]
  push_cast
  ring

/-- `v₁ v₂ = e_k (1 + f₁)(1 + f₂)`. -/
theorem habCGOV_tilde_mul (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (f₁ f₂ : R3 → ℂ) (x : R3) :
    habCGOV τ (tildeFrame₁ T hτ hr hr0) f₁ x * habCGOV τ (tildeFrame₂ T hτ hr hr0) f₂ x =
      planeWave (habGapK T r) x * ((1 + f₁ x) * (1 + f₂ x)) := by
  rw [habCGOV, habCGOV, ← habCGOExp_tilde_mul T hτ hr hr0]
  ring

/-- `v₁ ∇ₘv₂ + v₂ ∇ₘv₁ = e_k ((1+f₁) ∂ₘf₂ + (1+f₂) ∂ₘf₁ + cₘ (1+f₁)(1+f₂))`. -/
theorem habCGODV_tilde (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (f₁ f₂ : R3 → ℂ)
    (df₁ df₂ : R3 → R3 → ℂ) (x : R3) (m : Fin 3) :
    habCGOV τ (tildeFrame₁ T hτ hr hr0) f₁ x * habCGODV τ (tildeFrame₂ T hτ hr hr0) f₂ df₂ x m +
      habCGOV τ (tildeFrame₂ T hτ hr hr0) f₂ x * habCGODV τ (tildeFrame₁ T hτ hr hr0) f₁ df₁ x m =
      planeWave (habGapK T r) x * ((1 + f₁ x) * df₂ (unitE m) x + (1 + f₂ x) * df₁ (unitE m) x +
        habGapC T r m * ((1 + f₁ x) * (1 + f₂ x))) := by
  rw [habCGOV, habCGOV, habCGODV, habCGODV, ← habCGOExp_tilde_mul T hτ hr hr0,
    ← habZeta_tilde_add_eq T hτ hr hr0]
  ring

/-- `⟨q_a, w⟩` integrand for `w = e_k W` with `∂ₘw = e_k (DWₘ + cₘ W)`. -/
def habGapTerm (T : HabTriple) (r : ℝ) (a : R3 → R3) (W : R3 → ℂ) (DW : R3 → Fin 3 → ℂ)
    (x : R3) : ℂ :=
  ((‖a x‖ ^ 2 : ℝ) : ℂ) * (planeWave (habGapK T r) x * W x) -
    ∑ m, ((a x m : ℝ) : ℂ) * (planeWave (habGapK T r) x * (DW x m + habGapC T r m * W x))

/-- **The four-term split** of the pairing integrand of `v₁v₂`:
`1`, `f₁`, `f₂`, `f₁f₂`, each with its weak gradient. -/
theorem habPairIntegrandC_tilde (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (a : R3 → R3)
    (f₁ f₂ : R3 → ℂ) (df₁ df₂ : R3 → R3 → ℂ) (x : R3) :
    habPairIntegrandC a (habCGOV τ (tildeFrame₁ T hτ hr hr0) f₁)
        (habCGODV τ (tildeFrame₁ T hτ hr hr0) f₁ df₁)
        (habCGOV τ (tildeFrame₂ T hτ hr hr0) f₂) (habCGODV τ (tildeFrame₂ T hτ hr hr0) f₂ df₂) x =
      habGapTerm T r a (fun _ => 1) (fun _ _ => 0) x +
        habGapTerm T r a f₁ (fun y m => df₁ (unitE m) y) x +
        habGapTerm T r a f₂ (fun y m => df₂ (unitE m) y) x +
        habGapTerm T r a (fun y => f₁ y * f₂ y)
          (fun y m => df₁ (unitE m) y * f₂ y + f₁ y * df₂ (unitE m) y) x := by
  have hsum : ∀ m, habCGOV τ (tildeFrame₁ T hτ hr hr0) f₁ x *
      habCGODV τ (tildeFrame₂ T hτ hr hr0) f₂ df₂ x m +
      habCGOV τ (tildeFrame₂ T hτ hr hr0) f₂ x * habCGODV τ (tildeFrame₁ T hτ hr hr0) f₁ df₁ x m =
      _ := habCGODV_tilde T hτ hr hr0 f₁ f₂ df₁ df₂ x
  simp only [habPairIntegrandC, habGapTerm, hsum, habCGOV_tilde_mul T hτ hr hr0,
    Fin.sum_univ_three]
  ring

/-- The constant term is `q̂_a(k)`. -/
theorem integral_habGapTerm_one (a : R3 → R3) :
    ∫ x, habGapTerm T r a (fun _ => 1) (fun _ _ => 0) x = habPotHat a (habGapK T r) := by
  rw [habPotHat]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [habGapTerm, habGapC, real_inner_eq_sum (a x), Fin.sum_univ_three, unitE,
    EuclideanSpace.inner_single_left, map_one, one_mul, zero_add, mul_one]
  push_cast
  ring

end Product

/-! ## Section 8: the interface with rung B (weak equation, integral forms) -/

section Interface

/-- The one-solution facts a CGO solution has: the weak equation, `v, ∇v ∈ L²_loc`, and
`v b ∈ L²_loc` for every `b ∈ L³`. -/
def HabCGOSolFacts (a : R3 → R3) (v : R3 → ℝ) (dv : R3 → R3) : Prop :=
  HabWeakSolR a v dv ∧ MemL2Loc v ∧ MemL2LocV dv ∧
    ∀ b : R3 → R3, MemLp b 3 volume → MemL2LocV fun x => v x • b x

/-- **Rung B, weak-solution half.** Every `ψ ∈ Ẋ^{1/2}_ζ` satisfying the `+` CGO identity, for a
realisation `(Φ, DΦ)` and a multiplier form `B` with the Schwartz values, gives real and
imaginary parts of `e^{x·ζ}(1 + Φψ)` with the one-solution facts. -/
def HabCGOWeakSolFacts (a : R3 → R3) : Prop :=
  ∀ (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ →
    ∀ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ,
      (∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a fun x => u x * v x) →
      ∀ ψ : HabXDotSp τ F, (∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
        habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ)) →
      HabCGOSolFacts a (habCGOvr τ F (Φ ψ)) (habCGOdvr τ F (Φ ψ) fun n => DΦ n ψ) ∧
        HabCGOSolFacts a (habCGOvi τ F (Φ ψ)) (habCGOdvi τ F (Φ ψ) fun n => DΦ n ψ)

/-- The integrand of `⟨q_a, Φψ⟩`. -/
def habLinIntegrand {τ : ℝ} {F : HabFrame} (a : R3 → R3) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) (ψ : HabXDotSp τ F) (x : R3) : ℂ :=
  ((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x - ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x

/-- The integrand of `⟨q_a, Φψ Φ'χ⟩`. -/
def habBilIntegrand {τ : ℝ} {F G : HabFrame} (a : R3 → R3) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) (Φ' : HabXDotSp τ G → R3 → ℂ)
    (DΦ' : R3 → HabXDotSp τ G → R3 → ℂ) (ψ : HabXDotSp τ F) (χ : HabXDotSp τ G) (x : R3) : ℂ :=
  ((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
    ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x)

/-- **Rung B, integral forms.** The extensions `ℓ`, `B` of `⟨q_a, ·⟩` and `⟨q_a, · ·⟩` are the
(absolutely convergent) integrals of the realised functions. -/
def HabPotIntegralForms (a : R3 → R3) : Prop :=
  (∀ (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ →
    ∀ ℓ : StrongDual ℂ (HabXDotSp τ F), (∀ u, ℓ (habEmbedDot τ F u) = habPotForm a u) →
      ∀ ψ, Integrable (habLinIntegrand a Φ DΦ ψ) volume ∧ ℓ ψ = ∫ x, habLinIntegrand a Φ DΦ ψ x) ∧
  (∀ (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) (Φ' : HabXDotSp τ F.neg → R3 → ℂ)
    (DΦ' : R3 → HabXDotSp τ F.neg → R3 → ℂ), HabRealise6 τ F Φ DΦ →
    HabRealise6 τ F.neg Φ' DΦ' → ∀ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ,
      (∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a fun x => u x * v x) →
      ∀ ψ χ, Integrable (habBilIntegrand a Φ DΦ Φ' DΦ' ψ χ) volume ∧
        B ψ χ = ∫ x, habBilIntegrand a Φ DΦ Φ' DΦ' ψ χ x)

variable (T : HabTriple) {τ r : ℝ}

/-- **The `ψ₁` term**: `ℓ(e_k ψ)` is the `f`-term of the gap, through the shift. -/
theorem habGapTerm_lin {a : R3 → R3} (hI : HabPotIntegralForms a) (hτ : 1 ≤ τ) {F G : HabFrame}
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    {Φ' : HabXDotSp τ G → R3 → ℂ} {DΦ' : R3 → HabXDotSp τ G → R3 → ℂ}
    (hR : HabRealise6 τ F Φ DΦ) (hR' : HabRealise6 τ G Φ' DΦ')
    (h : ∀ ξ, habWDot τ G ξ = habWDot τ F (ξ + habGapK T r))
    (ℓ : StrongDual ℂ (HabXDotSp τ G)) (hℓ : ∀ u, ℓ (habEmbedDot τ G u) = habPotForm a u)
    (ψ : HabXDotSp τ F) :
    Integrable (habGapTerm T r a (Φ ψ) fun y m => DΦ (unitE m) ψ y) volume ∧
      ℓ (habShiftDot (habGapK T r) h ψ) =
        ∫ x, habGapTerm T r a (Φ ψ) (fun y m => DΦ (unitE m) ψ y) x := by
  obtain ⟨hi, he⟩ := hI.1 τ hτ G Φ' DΦ' hR' ℓ hℓ (habShiftDot (habGapK T r) h ψ)
  have hae : habLinIntegrand a Φ' DΦ' (habShiftDot (habGapK T r) h ψ) =ᵐ[volume]
      habGapTerm T r a (Φ ψ) fun y m => DΦ (unitE m) ψ y := by
    have hD := fun m : Fin 3 => habRealise_shift_deriv hR hR' (habGapK T r) h (unitE m) ψ
    filter_upwards [habRealise_shift hR hR' (habGapK T r) h ψ, hD 0, hD 1, hD 2]
      with x e e0 e1 e2
    simp only [habLinIntegrand, habGapTerm, Fin.sum_univ_three, e, e0, e1, e2, habGapC]
  exact ⟨hi.congr hae, he.trans (integral_congr_ae hae)⟩

/-- **The `ψ₁ψ₂` term**: `B(ψ, e_k χ)` is the `f₁f₂`-term of the gap, through the shift. -/
theorem habGapTerm_bil {a : R3 → R3} (hI : HabPotIntegralForms a) (hτ : 1 ≤ τ)
    {F G : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    {Ψ : HabXDotSp τ G → R3 → ℂ} {DΨ : R3 → HabXDotSp τ G → R3 → ℂ}
    {Φ' : HabXDotSp τ F.neg → R3 → ℂ} {DΦ' : R3 → HabXDotSp τ F.neg → R3 → ℂ}
    (hR : HabRealise6 τ F Φ DΦ) (hS : HabRealise6 τ G Ψ DΨ) (hR' : HabRealise6 τ F.neg Φ' DΦ')
    (h : ∀ ξ, habWDot τ F.neg ξ = habWDot τ G (ξ + habGapK T r))
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ)
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a fun x => u x * v x)
    (ψ : HabXDotSp τ F) (χ : HabXDotSp τ G) :
    Integrable (habGapTerm T r a (fun y => Φ ψ y * Ψ χ y)
      fun y m => DΦ (unitE m) ψ y * Ψ χ y + Φ ψ y * DΨ (unitE m) χ y) volume ∧
      B ψ (habShiftDot (habGapK T r) h χ) =
        ∫ x, habGapTerm T r a (fun y => Φ ψ y * Ψ χ y)
          (fun y m => DΦ (unitE m) ψ y * Ψ χ y + Φ ψ y * DΨ (unitE m) χ y) x := by
  obtain ⟨hi, he⟩ := hI.2 τ hτ F Φ DΦ Φ' DΦ' hR hR' B hB ψ (habShiftDot (habGapK T r) h χ)
  have hae : habBilIntegrand a Φ DΦ Φ' DΦ' ψ (habShiftDot (habGapK T r) h χ) =ᵐ[volume]
      habGapTerm T r a (fun y => Φ ψ y * Ψ χ y)
        fun y m => DΦ (unitE m) ψ y * Ψ χ y + Φ ψ y * DΨ (unitE m) χ y := by
    have hD := fun m : Fin 3 => habRealise_shift_deriv hS hR' (habGapK T r) h (unitE m) χ
    filter_upwards [habRealise_shift hS hR' (habGapK T r) h χ, hD 0, hD 1, hD 2]
      with x e e0 e1 e2
    simp only [habBilIntegrand, habGapTerm, Fin.sum_univ_three, e, e0, e1, e2, habGapC]
    ring
  exact ⟨hi.congr hae, he.trans (integral_congr_ae hae)⟩

/-- The constant term is integrable. -/
theorem integrable_habGapTerm_one {a : R3 → R3} (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    Integrable (habGapTerm T r a (fun _ => 1) fun _ _ => 0) volume := by
  have hk : Continuous (planeWave (habGapK T r)) := continuous_planeWave _
  have hpw : ∀ x, ‖planeWave (habGapK T r) x‖ = 1 := norm_planeWave _
  have hb : ∀ c : ℂ, ∀ g : R3 → ℂ, Integrable g volume →
      Integrable (fun x => g x * (planeWave (habGapK T r) x * c)) volume := by
    intro c g hg
    refine (hg.mul_const c).mono ((hg.aestronglyMeasurable.mul
      (hk.aestronglyMeasurable.mul aestronglyMeasurable_const))) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, norm_mul, hpw, one_mul]
  have h0 : Integrable (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ)) volume := ha2.ofReal
  have hm : ∀ m : Fin 3, Integrable (fun x => ((a x m : ℝ) : ℂ)) volume := fun m =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
        |>.integrable_comp ha).ofReal
  refine ((hb 1 _ h0).sub (((hb (habGapC T r 0) _ (hm 0)).add (hb (habGapC T r 1) _ (hm 1))).add
    (hb (habGapC T r 2) _ (hm 2)))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [habGapTerm, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
  ring

end Interface

/-! ## Section 9: the gap expansion and `HabermanCGOSolutionsX` -/

section Expansion

variable (T : HabTriple) {τ r : ℝ}

/-- **The gap expansion for one potential**: `⟨q_a, v₁v₂⟩ = q̂_a(k) + λ(e_kψ₁) + μ(e_kψ₂) +
B(ψ₁, e_kψ₂)`, with `λ`, `μ` the extensions of `⟨q_a, ·⟩` at `-ζ̃₂`, `-ζ̃₁` and `B` that of
`⟨q_a, · ·⟩` at `ζ̃₁`. -/
theorem integral_habPairIntegrandC_tilde {a : R3 → R3} (hI : HabPotIntegralForms a)
    (ha : Integrable a) (ha2 : Integrable fun x => ‖a x‖ ^ 2) (hτ : 1 ≤ τ) (hτ0 : 0 < τ)
    (hr : r ≤ τ) (hr0 : 0 ≤ r)
    {Φ₁ : HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0) → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0) → R3 → ℂ}
    {Ψ₁ : HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0).neg → R3 → ℂ}
    {DΨ₁ : R3 → HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0).neg → R3 → ℂ}
    {Ψ₂ : HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0).neg → R3 → ℂ}
    {DΨ₂ : R3 → HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0).neg → R3 → ℂ}
    (R₁ : HabRealise6 τ (tildeFrame₁ T hτ0 hr hr0) Φ₁ DΦ₁) (R₂ : HabRealise6 τ (tildeFrame₂ T hτ0 hr hr0) Φ₂ DΦ₂)
    (R₁n : HabRealise6 τ (tildeFrame₁ T hτ0 hr hr0).neg Ψ₁ DΨ₁) (R₂n : HabRealise6 τ (tildeFrame₂ T hτ0 hr hr0).neg Ψ₂ DΨ₂)
    (lam : StrongDual ℂ (HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0).neg))
    (hlam : ∀ u, lam (habEmbedDot τ (tildeFrame₂ T hτ0 hr hr0).neg u) = habPotForm a u)
    (μ : StrongDual ℂ (HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0).neg))
    (hμ : ∀ u, μ (habEmbedDot τ (tildeFrame₁ T hτ0 hr hr0).neg u) = habPotForm a u)
    (B : HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0) →L[ℂ]
      HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0).neg →L[ℂ] ℂ)
    (hB : ∀ u v, B (habEmbedDot τ (tildeFrame₁ T hτ0 hr hr0) u) (habEmbedDot τ (tildeFrame₁ T hτ0 hr hr0).neg v) = habPotForm a fun x => u x * v x)
    (φ₁ : HabXDotSp τ (tildeFrame₁ T hτ0 hr hr0)) (φ₂ : HabXDotSp τ (tildeFrame₂ T hτ0 hr hr0)) :
    ∫ x, habPairIntegrandC a (habCGOV τ (tildeFrame₁ T hτ0 hr hr0) (Φ₁ φ₁)) (habCGODV τ (tildeFrame₁ T hτ0 hr hr0) (Φ₁ φ₁) fun n => DΦ₁ n φ₁)
        (habCGOV τ (tildeFrame₂ T hτ0 hr hr0) (Φ₂ φ₂)) (habCGODV τ (tildeFrame₂ T hτ0 hr hr0) (Φ₂ φ₂) fun n => DΦ₂ n φ₂) x =
      habPotHat a (habGapK T r) + lam (habShift₁₂ T hτ0 hr hr0 φ₁) +
        μ (habShift₂₁ T hτ0 hr hr0 φ₂) + B φ₁ (habShift₂₁ T hτ0 hr hr0 φ₂) := by
  obtain ⟨i1, e1⟩ := habGapTerm_lin T hI hτ R₁ R₂n (habWDot_tildeFrame₂_neg T hτ0 hr hr0) lam hlam φ₁
  obtain ⟨i2, e2⟩ := habGapTerm_lin T hI hτ R₂ R₁n (habWDot_tildeFrame₁_neg T hτ0 hr hr0) μ hμ φ₂
  obtain ⟨i3, e3⟩ := habGapTerm_bil T hI hτ R₁ R₂ R₁n (habWDot_tildeFrame₁_neg T hτ0 hr hr0) B hB
    φ₁ φ₂
  have i0 := integrable_habGapTerm_one T (r := r) ha ha2
  simp_rw [habPairIntegrandC_tilde T hτ0 hr hr0]
  have s3 := integral_add ((i0.add i1).add i2) i3
  have s2 := integral_add (i0.add i1) i2
  have s1 := integral_add i0 i1
  simp only [Pi.add_apply] at s1 s2 s3
  rw [s3, s2, s1, integral_habGapTerm_one, habShift₁₂, habShift₂₁, e1, e2, e3]

/-- **`HabermanCGOSolutionsX` from rung B.** For compactly supported `a_i` with `a_i, |a_i|²`
integrable and `a_i ∈ L³`, the weak-solution facts and the integral forms of rung B give
Haberman's CGO model: `E = Ẋ_{ζ̃₁} × Ẋ_{ζ̃₂}`, `T_j = Δ_{ζ̃_j}⁻¹ m_{q_j}`, `f_j = Δ_{ζ̃_j}⁻¹ q_j`,
`L₁ = (lam₁ - lam₂)(e_k ·)`, `L₂ = (μ₁ - μ₂)(e_k ·)`, `B = (B₁ - B₂)(·, e_k ·)`, all `≤ Cε`. -/
theorem habermanCGOSolutionsX_of_forms {a₁ a₂ : R3 → R3} (hac₁ : HasCompactSupport a₁)
    (hac₂ : HasCompactSupport a₂) (ha₁ : Integrable a₁) (ha₂ : Integrable a₂)
    (h2₁ : Integrable fun x => ‖a₁ x‖ ^ 2) (h2₂ : Integrable fun x => ‖a₂ x‖ ^ 2)
    (h3₁ : MemLp a₁ 3 volume) (h3₂ : MemLp a₂ 3 volume)
    (hW₁ : HabCGOWeakSolFacts a₁) (hW₂ : HabCGOWeakSolFacts a₂)
    (hI₁ : HabPotIntegralForms a₁) (hI₂ : HabPotIntegralForms a₂) :
    HabermanCGOSolutionsX a₁ a₂ := by
  obtain ⟨Cl₁, hCl₁, hl₁⟩ := exists_habPotDual_dot hac₁ ha₁ h2₁
  obtain ⟨Cl₂, hCl₂, hl₂⟩ := exists_habPotDual_dot hac₂ ha₂ h2₂
  obtain ⟨Cb₁, hCb₁, hb₁⟩ := exists_habPotBilin_dot hac₁ ha₁ h2₁
  obtain ⟨Cb₂, hCb₂, hb₂⟩ := exists_habPotBilin_dot hac₂ ha₂ h2₂
  refine habermanCGOSolutionsX_of_factors fun ρ => ⟨Cl₁ + Cl₂ + Cb₁ + Cb₂, by positivity,
    fun τ r ε T hτ hr0 hr _ hε hs₁ hs₂ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hε0 : 0 ≤ ε := hε.le
  -- smallness at the four frames
  obtain ⟨ℓ₁, hℓ₁n, hℓ₁⟩ := hl₁ τ hτ _ ε hε0 (hs₁ a₁ (Or.inl rfl) _ (Or.inl rfl)).1
  obtain ⟨B₁, hB₁n, hB₁⟩ := hb₁ τ hτ _ ε hε0 (hs₁ a₁ (Or.inl rfl) _ (Or.inl rfl)).2
  obtain ⟨ℓ₂, hℓ₂n, hℓ₂⟩ := hl₂ τ hτ _ ε hε0 (hs₂ a₂ (Or.inr rfl) _ (Or.inl rfl)).1
  obtain ⟨B₂, hB₂n, hB₂⟩ := hb₂ τ hτ _ ε hε0 (hs₂ a₂ (Or.inr rfl) _ (Or.inl rfl)).2
  obtain ⟨lam₁, hlam₁n, hlam₁⟩ := hl₁ τ hτ _ ε hε0 (hs₂ a₁ (Or.inl rfl) _ (Or.inr rfl)).1
  obtain ⟨lam₂, hlam₂n, hlam₂⟩ := hl₂ τ hτ _ ε hε0 (hs₂ a₂ (Or.inr rfl) _ (Or.inr rfl)).1
  obtain ⟨μ₁, hμ₁n, hμ₁⟩ := hl₁ τ hτ _ ε hε0 (hs₁ a₁ (Or.inl rfl) _ (Or.inr rfl)).1
  obtain ⟨μ₂, hμ₂n, hμ₂⟩ := hl₂ τ hτ _ ε hε0 (hs₁ a₂ (Or.inr rfl) _ (Or.inr rfl)).1
  obtain ⟨B₂', hB₂'n, hB₂'⟩ := hb₂ τ hτ _ ε hε0 (hs₁ a₂ (Or.inr rfl) _ (Or.inl rfl)).2
  have le₁ : ∀ c : ℝ, c ≤ Cl₁ + Cl₂ + Cb₁ + Cb₂ → c * ε ≤ (Cl₁ + Cl₂ + Cb₁ + Cb₂) * ε :=
    fun c hc => mul_le_mul_of_nonneg_right hc hε0
  let S₁₂ := (habShift₁₂ T hτ0 hr hr0).toContinuousLinearMap
  let S₂₁ := (habShift₂₁ T hτ0 hr hr0).toContinuousLinearMap
  have hS₁₂ : ‖S₁₂‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hS₂₁ : ‖S₂₁‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, inferInstance, inferInstance,
    inferInstance, habCGOOpDot τ _ (habSesqOfBilinP τ _ B₁),
    habCGOOpDot τ _ (habSesqOfBilinP τ _ B₂), habCGOSrcDot τ _ ℓ₁, habCGOSrcDot τ _ ℓ₂,
    (lam₁ - lam₂).comp S₁₂, (μ₁ - μ₂).comp S₂₁, ((B₁ - B₂').flip.comp S₂₁).flip, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (norm_habCGOOp_le _ _).trans ((norm_habSesqOfBilinP_le τ _ B₁).trans
      (hB₁n.trans (le₁ _ (by linarith))))
  · exact (norm_habCGOOp_le _ _).trans ((norm_habSesqOfBilinP_le τ _ B₂).trans
      (hB₂n.trans (le₁ _ (by linarith))))
  · rw [habCGOSrcDot, norm_habCGOSrc]; exact hℓ₁n.trans (le₁ _ (by linarith))
  · rw [habCGOSrcDot, norm_habCGOSrc]; exact hℓ₂n.trans (le₁ _ (by linarith))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖lam₁ - lam₂‖ * ‖S₁₂‖ ≤ (Cl₁ * ε + Cl₂ * ε) * 1 := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add hlam₁n hlam₂n)
      _ ≤ _ := by rw [mul_one, ← add_mul]; exact le₁ _ (by linarith)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖μ₁ - μ₂‖ * ‖S₂₁‖ ≤ (Cl₁ * ε + Cl₂ * ε) * 1 := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add hμ₁n hμ₂n)
      _ ≤ _ := by rw [mul_one, ← add_mul]; exact le₁ _ (by linarith)
  · rw [ContinuousLinearMap.opNorm_flip]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    calc ‖B₁ - B₂'‖ * ‖S₂₁‖ ≤ (Cb₁ * ε + Cb₂ * ε) * 1 := by
          gcongr; have := norm_sub_le B₁ B₂'; linarith
      _ ≤ _ := by rw [mul_one, ← add_mul]; exact le₁ _ (by linarith)
  · intro φ₁ φ₂ e₁ e₂
    obtain ⟨Φ₁, DΦ₁, R₁⟩ := exists_habRealise6 hτ (tildeFrame₁ T hτ0 hr hr0)
    obtain ⟨Φ₂, DΦ₂, R₂⟩ := exists_habRealise6 hτ (tildeFrame₂ T hτ0 hr hr0)
    obtain ⟨Ψ₁, DΨ₁, R₁n⟩ := exists_habRealise6 hτ (tildeFrame₁ T hτ0 hr hr0).neg
    obtain ⟨Ψ₂, DΨ₂, R₂n⟩ := exists_habRealise6 hτ (tildeFrame₂ T hτ0 hr hr0).neg
    have id₁ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ _ φ₁, habEmbedDot τ _ θ⟫_ℂ =
        habPotForm a₁ θ + B₁ (habEmbedDot τ _ θ) (habConjDot τ _ φ₁) := fun θ => by
      rw [habCGO_identityP_of_fixed τ _ B₁ ℓ₁ φ₁ e₁, hℓ₁]
    have id₂ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ _ φ₂, habEmbedDot τ _ θ⟫_ℂ =
        habPotForm a₂ θ + B₂ (habEmbedDot τ _ θ) (habConjDot τ _ φ₂) := fun θ => by
      rw [habCGO_identityP_of_fixed τ _ B₂ ℓ₂ φ₂ e₂, hℓ₂]
    obtain ⟨S₁r, S₁i⟩ := hW₁ τ hτ _ Φ₁ DΦ₁ R₁ B₁ hB₁ φ₁ id₁
    obtain ⟨S₂r, S₂i⟩ := hW₂ τ hτ _ Φ₂ DΦ₂ R₂ B₂ hB₂ φ₂ id₂
    have mk : ∀ {v dv w dw}, HabCGOSolFacts a₁ v dv → HabCGOSolFacts a₂ w dw →
        HabBrownPairX a₁ a₂ v dv w dw := fun Sa Sb =>
      habBrownPairX_of hac₁ hac₂ Sa.1 Sb.1 Sa.2.1 Sa.2.2.1 Sb.2.1 Sb.2.2.1 (Sa.2.2.2 a₁ h3₁)
        (Sa.2.2.2 a₂ h3₂) (Sb.2.2.2 a₁ h3₁) (Sb.2.2.2 a₂ h3₂)
    have p₁ := mk S₁r S₂r
    have p₂ := mk S₁i S₂i
    have p₃ := mk S₁r S₂i
    have p₄ := mk S₁i S₂r
    refine ⟨_, _, _, _, _, _, _, _, p₁, p₂, p₃, p₄, ?_⟩
    have hgap := habBrownGapC_eq_integral (a₁ := a₁) (a₂ := a₂)
      (habCGOV τ _ (Φ₁ φ₁)) (habCGODV τ _ (Φ₁ φ₁) fun n => DΦ₁ n φ₁)
      (habCGOV τ _ (Φ₂ φ₂)) (habCGODV τ _ (Φ₂ φ₂) fun n => DΦ₂ n φ₂)
      (fun a ha => ⟨p₁.1.1.2.2 a ha, p₂.1.1.2.2 a ha, p₃.1.1.2.2 a ha, p₄.1.1.2.2 a ha⟩)
    refine hgap.trans ?_
    rw [integral_habPairIntegrandC_tilde T hI₁ ha₁ h2₁ hτ hτ0 hr hr0 R₁ R₂ R₁n R₂n lam₁ hlam₁ μ₁ hμ₁
        B₁ hB₁ φ₁ φ₂,
      integral_habPairIntegrandC_tilde T hI₂ ha₂ h2₂ hτ hτ0 hr hr0 R₁ R₂ R₁n R₂n lam₂ hlam₂ μ₂ hμ₂
        B₂' hB₂' φ₁ φ₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sub_apply, LinearIsometry.coe_toContinuousLinearMap, S₁₂, S₂₁, habGapK]
    ring

/-! ### Rung B's weak-solution facts, discharged -/

/-- `HabCGOWeakSolFacts a` holds for every `a ∈ L¹ ∩ L³` with `‖a‖² ∈ L¹` (rung B,
`habCGO_weakSol`). -/
theorem habCGOWeakSolFacts_of {a : R3 → R3} (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume) : HabCGOWeakSolFacts a :=
  fun _ _ _ _ _ hR _ hB ψ hψ =>
    have h := habCGO_weakSol ha ha2 ha3 hR hB ψ hψ
    ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, fun b hb => h.1.2.2.2.1 b hb⟩,
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun b hb => h.2.2.2.2.1 b hb⟩⟩

/-- **Gap expansion with the weak-solution facts discharged.** The only rung-B input left is
`HabPotIntegralForms`. -/
theorem habermanCGOSolutionsX_of_integralForms {a₁ a₂ : R3 → R3} (hac₁ : HasCompactSupport a₁)
    (hac₂ : HasCompactSupport a₂) (ha₁ : Integrable a₁) (ha₂ : Integrable a₂)
    (h2₁ : Integrable fun x => ‖a₁ x‖ ^ 2) (h2₂ : Integrable fun x => ‖a₂ x‖ ^ 2)
    (h3₁ : MemLp a₁ 3 volume) (h3₂ : MemLp a₂ 3 volume)
    (hI₁ : HabPotIntegralForms a₁) (hI₂ : HabPotIntegralForms a₂) :
    HabermanCGOSolutionsX a₁ a₂ :=
  habermanCGOSolutionsX_of_forms hac₁ hac₂ ha₁ ha₂ h2₁ h2₂ h3₁ h3₂
    (habCGOWeakSolFacts_of ha₁ h2₁ h3₁) (habCGOWeakSolFacts_of ha₂ h2₂ h3₂) hI₁ hI₂

/-! ### Rung B's integral forms, discharged: the unconditional gap expansion -/

/-- `HabPotIntegralForms a` holds for every compactly supported `a ∈ L¹ ∩ L³` with
`‖a‖² ∈ L¹` (rung B, `habCGO_linForm` and `habCGO_bilForm`). -/
theorem habPotIntegralForms_of {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume) : HabPotIntegralForms a :=
  ⟨fun _ _ _ _ _ hR ℓ hℓ ψ => habCGO_linForm hac ha ha2 ha3 hR ℓ hℓ ψ,
    fun _ _ _ _ _ _ _ hR hR' _ hB ψ χ => habCGO_bilForm hac ha ha3 hR hR' hB ψ χ⟩

/-- **Haberman's CGO solutions with the gap expansion** (`HabermanCGOSolutionsX`) for any two
compactly supported `a₁, a₂ ∈ L¹ ∩ L³` with `‖aᵢ‖² ∈ L¹`. No named hypotheses. -/
theorem habermanCGOSolutionsX_of_compact {a₁ a₂ : R3 → R3} (hac₁ : HasCompactSupport a₁)
    (hac₂ : HasCompactSupport a₂) (ha₁ : Integrable a₁) (ha₂ : Integrable a₂)
    (h2₁ : Integrable fun x => ‖a₁ x‖ ^ 2) (h2₂ : Integrable fun x => ‖a₂ x‖ ^ 2)
    (h3₁ : MemLp a₁ 3 volume) (h3₂ : MemLp a₂ 3 volume) :
    HabermanCGOSolutionsX a₁ a₂ :=
  habermanCGOSolutionsX_of_integralForms hac₁ hac₂ ha₁ ha₂ h2₁ h2₂ h3₁ h3₂
    (habPotIntegralForms_of hac₁ ha₁ h2₁ h3₁) (habPotIntegralForms_of hac₂ ha₂ h2₂ h3₂)

end Expansion

end MathlibExt.Analysis.Scattering.HabermanCGOGap3D
