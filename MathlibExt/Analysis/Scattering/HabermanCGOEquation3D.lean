/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGORealise3D

/-!
# The CGO equation on `Ẋ^{1/2}_ζ` with the conjugation isometry (AH93, CGO rung A)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Section 2 (`Δ_ζ ψ = -q(1 + ψ)` by
contraction) and Section 6 (localized smallness).

The contraction `exists_habCGO_fixed_dot` uses a SESQUILINEAR form on one space `Ẋ_ζ`, while the
multiplier of Lemma 6.2 (`exists_habPotBilin_dot`) is a BILINEAR form on `Ẋ_ζ × Ẋ_{-ζ}`. They are
matched by the conjugate-linear isometry `J : Ẋ_ζ → Ẋ_{-ζ}`, `(Jg)(ξ) = conj (g(-ξ))`, which is
`u ↦ conj u` on Schwartz functions (`𝓕 (conj u)(ξ) = conj (𝓕 u(-ξ))` and `p_{-ζ}(k) = p_ζ(-k)`).

## Main results

* `habSym_neg`, `habWDot_neg`: `p_{-ζ}(k) = p_ζ(-k)`.
* `measurePreserving_neg_habWMeasure`, `habConjL`, `habConjDot`: the isometry `J`, with
  `habConjDot_habEmbedDot : J (ι u) = ι (conj u)`.
* `fourier_schwartzConj`: `𝓕 (conj u)(ξ) = conj (𝓕 u (-ξ))`.
* `habSesqOfBilin`: `B'(ψ, w) = -B w (J ψ)`, `‖B'‖ ≤ ‖B‖`.
* `exists_habCGO_sol`: under Haberman's smallness at `ζ`, a fixed point `ψ ∈ Ẋ^{1/2}_ζ` with
  `‖ψ‖ ≤ 2Cε` and, for every Schwartz `θ`,
  `⟪σ ψ, ι θ⟫ = -⟨q_a, θ⟩ - B (ι θ) (J ψ)` (the weak, conjugated form of `Δ_ζ ψ = -q(1 + ψ)`),
  where `B (ι u) (ι v) = ⟨q_a, uv⟩`.

## Status

PARTIAL for the CGO rung: the passage from this tested identity to `HabWeakSolR` for
`e^{x·ζ}(1 + Φψ)` (rung B) needs `Φψ ∈ L⁶_loc` (rung C) to evaluate `B (ι θ) (J ψ)` as
`⟨q_a, θ conj(Φψ)⟩` for `a ∈ L³`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGOEquation3D

open MeasureTheory Real Set SchwartzMap FourierTransform
open scoped ENNReal SchwartzMap InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `p_{-ζ}(k) = p_ζ(-k)` and the reflection -/

section Reflect

theorem habSym_neg (τ : ℝ) (F : HabFrame) (k : R3) : habSym τ F.neg k = habSym τ F (-k) := by
  simp only [habSym, HabFrame.neg, inner_neg_left, inner_neg_right, norm_neg]

theorem habWDot_neg (τ : ℝ) (F : HabFrame) (ξ : R3) : habWDot τ F.neg ξ = habWDot τ F (-ξ) := by
  simp only [habWDot, habSym_neg, freq, smul_neg]

/-- Reflection `ξ ↦ -ξ` carries `W' dξ` to `W dξ` when `W' = W (-·)`. -/
theorem measurePreserving_neg_habWMeasure {W W' : R3 → ℝ} (h : ∀ ξ, W' ξ = W (-ξ)) :
    MeasurePreserving (fun ξ : R3 => -ξ) (habWMeasure W') (habWMeasure W) := by
  refine ⟨measurable_neg, ?_⟩
  ext A hA
  rw [Measure.map_apply measurable_neg hA, habWMeasure, habWMeasure,
    withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator (measurable_neg hA)]
  conv_rhs => rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : -ξ ∈ A
  · rw [indicator_of_mem hξ, indicator_of_mem (show ξ ∈ (fun ξ : R3 => -ξ) ⁻¹' A from hξ), h]
  · rw [indicator_of_notMem hξ,
      indicator_of_notMem (show ξ ∉ (fun ξ : R3 => -ξ) ⁻¹' A from hξ)]

/-- The reflection as a measure-preserving map `|p_{-ζ}| dξ → |p_ζ| dξ`. -/
theorem measurePreserving_neg_habMuDot (τ : ℝ) (F : HabFrame) :
    MeasurePreserving (fun ξ : R3 => -ξ) (habMuDot τ F.neg) (habMuDot τ F) :=
  measurePreserving_neg_habWMeasure (habWDot_neg τ F)

end Reflect

/-! ## Section 2: complex conjugation on `L²` and the isometry `J` -/

section Conj

variable {μ : Measure R3}

theorem star_add_Lp (f g : Lp ℂ 2 μ) : star (f + g) = star f + star g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f, Lp.coeFn_star g] with x h1 h2 h3 h4 h5
  rw [h1, h3, Pi.star_apply, h2, Pi.add_apply, Pi.add_apply, star_add, h4, h5, Pi.star_apply,
    Pi.star_apply]

theorem star_smul_Lp (c : ℂ) (f : Lp ℂ 2 μ) : star (c • f) = (starRingEnd ℂ c) • star f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (starRingEnd ℂ c) (star f),
    Lp.coeFn_star f] with x h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h2, Pi.smul_apply, Pi.smul_apply, h4, Pi.star_apply, smul_eq_mul,
    smul_eq_mul, star_mul', Complex.star_def]

theorem norm_star_Lp (f : Lp ℂ 2 μ) : ‖star f‖ = ‖f‖ := by
  have h : eLpNorm (⇑(star f : Lp ℂ 2 μ)) 2 μ = eLpNorm (⇑f) 2 μ :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) (by
      filter_upwards [Lp.coeFn_star f] with x hx
      rw [hx, Pi.star_apply, norm_star])
  rw [Lp.norm_def, Lp.norm_def, h]

/-- Complex conjugation on `L²(μ)` as a conjugate-linear bounded operator. -/
def habConjL (μ : Measure R3) : Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := star
       map_add' := star_add_Lp
       map_smul' := star_smul_Lp } : Lp ℂ 2 μ →ₗ⋆[ℂ] Lp ℂ 2 μ) 1
    fun f => by rw [one_mul]; exact (norm_star_Lp f).le

theorem habConjL_apply (f : Lp ℂ 2 μ) : habConjL μ f = star f := rfl

theorem norm_habConjL_apply (f : Lp ℂ 2 μ) : ‖habConjL μ f‖ = ‖f‖ := norm_star_Lp f

/-- **The conjugation isometry** `J : Ẋ^{1/2}_ζ → Ẋ^{1/2}_{-ζ}`, `(J g)(ξ) = conj (g(-ξ))`. -/
def habConjDot (τ : ℝ) (F : HabFrame) : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F.neg :=
  (habConjL (habMuDot τ F.neg)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot τ F)).toContinuousLinearMap

theorem norm_habConjDot_apply (τ : ℝ) (F : HabFrame) (g : HabXDotSp τ F) :
    ‖habConjDot τ F g‖ = ‖g‖ := by
  rw [habConjDot, ContinuousLinearMap.comp_apply, norm_habConjL_apply]
  exact LinearIsometry.norm_map _ g

theorem norm_habConjDot_le (τ : ℝ) (F : HabFrame) : ‖habConjDot τ F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    rw [norm_habConjDot_apply, one_mul]

theorem coeFn_habConjDot (τ : ℝ) (F : HabFrame) (g : HabXDotSp τ F) :
    habConjDot τ F g =ᵐ[habMuDot τ F.neg] fun ξ => conj (g (-ξ)) := by
  have h1 := Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot τ F) g)
  have h2 := Lp.coeFn_compMeasurePreserving g (measurePreserving_neg_habMuDot τ F)
  have hJ : habConjDot τ F g = star (Lp.compMeasurePreserving (fun ξ : R3 => -ξ)
      (measurePreserving_neg_habMuDot τ F) g) := rfl
  rw [hJ]
  filter_upwards [h1, h2] with ξ e1 e2
  rw [e1, Pi.star_apply, e2, Function.comp_apply, Complex.star_def]

/-- Complex conjugation of Schwartz functions (real-linear). -/
def schwartzConj : 𝓢(R3, ℂ) →L[ℝ] 𝓢(R3, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap

theorem schwartzConj_apply (u : 𝓢(R3, ℂ)) (x : R3) : schwartzConj u x = conj (u x) := by
  rw [schwartzConj, SchwartzMap.postcompCLM_apply]; rfl

theorem conj_planeWave_neg (y ξ : R3) : conj (planeWave y (-ξ)) = planeWave y ξ := by
  simp only [planeWave, ← Complex.exp_conj, map_mul, map_neg, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_left]
  congr 1
  push_cast
  ring

/-- `𝓕 (conj u)(ξ) = conj (𝓕 u (-ξ))`. -/
theorem fourier_schwartzConj (u : 𝓢(R3, ℂ)) (ξ : R3) :
    (𝓕 (schwartzConj u) : 𝓢(R3, ℂ)) ξ = conj ((𝓕 u : 𝓢(R3, ℂ)) (-ξ)) := by
  rw [fourier_coe, fourier_coe, fourier_eq_planeWave, fourier_eq_planeWave, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [schwartzConj_apply, map_mul, conj_planeWave_neg]

/-- **`J` on Schwartz functions is conjugation**: `J (ι_ζ u) = ι_{-ζ} (conj u)`. -/
theorem habConjDot_habEmbedDot (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habConjDot τ F (habEmbedDot τ F u) = habEmbedDot τ F.neg (schwartzConj u) := by
  refine Lp.ext ?_
  have h1 := coeFn_habConjDot τ F (habEmbedDot τ F u)
  have h2 : (fun ξ => (habEmbedDot τ F u : R3 → ℂ) (-ξ)) =ᵐ[habMuDot τ F.neg]
      fun ξ => (𝓕 u : 𝓢(R3, ℂ)) (-ξ) :=
    (measurePreserving_neg_habMuDot τ F).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 u : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ F))
  have h3 := (𝓕 (schwartzConj u) : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ F.neg)
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  rw [e1, e2]
  change _ = ((𝓕 (schwartzConj u) : 𝓢(R3, ℂ)).toLp 2 _ : R3 → ℂ) ξ
  rw [e3, fourier_schwartzConj]

end Conj

/-! ## Section 3: the sesquilinear multiplier and the CGO solution -/

section Sesq

/-- `B'(ψ, w) = -B w (J ψ)`: the sesquilinear form on `Ẋ_ζ` the contraction uses. -/
def habSesqOfBilin (τ : ℝ) (F : HabFrame) (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) :
    HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ :=
  -(B.flip.comp (habConjDot τ F))

theorem habSesqOfBilin_apply (τ : ℝ) (F : HabFrame)
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) (ψ w : HabXDotSp τ F) :
    habSesqOfBilin τ F B ψ w = -B w (habConjDot τ F ψ) := rfl

theorem norm_habSesqOfBilin_le (τ : ℝ) (F : HabFrame)
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) : ‖habSesqOfBilin τ F B‖ ≤ ‖B‖ := by
  rw [habSesqOfBilin, ContinuousLinearMap.opNorm_neg]
  calc ‖B.flip.comp (habConjDot τ F)‖ ≤ ‖B.flip‖ * ‖habConjDot τ F‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B.flip‖ * 1 := by gcongr; exact norm_habConjDot_le τ F
    _ = ‖B‖ := by rw [mul_one, ContinuousLinearMap.opNorm_flip]

/-- **The CGO solution on `Ẋ^{1/2}_ζ` (Haberman Section 2).** For `a` compactly supported with
`a, |a|² ∈ L¹` there is `C` such that, for `τ ≥ 1`, any frame and `0 ≤ ε` with `C ε ≤ 1/2`,
`ε`-smallness of `q_a` and `m_{q_a}` at `ζ` gives `ψ ∈ Ẋ^{1/2}_ζ`, `‖ψ‖ ≤ 2Cε`, and a bilinear
`B` extending `(u, v) ↦ ⟨q_a, uv⟩`, such that for every Schwartz `θ`
`⟪σ ψ, ι θ⟫ = -⟨q_a, θ⟩ - B (ι θ) (J ψ)`. On Schwartz `ψ = ι u` the left side is
`∫ conj(Δ_ζ u) θ` (`inner_toLp_habDeltaZeta`) and the right side `-⟨q_a, θ (1 + conj u)⟩`, i.e.
this is `Δ_ζ ψ = -q_a (1 + ψ)` tested against `θ`. -/
theorem exists_habCGO_sol {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabPotSmall τ F a (ENNReal.ofReal (ε ^ 2)) → HabMulSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∃ (ψ : HabXDotSp τ F) (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ),
        (∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          habPotForm a (fun x => u x * v x)) ∧
        ‖B‖ ≤ C * ε ∧ ‖ψ‖ ≤ 2 * (C * ε) ∧
        ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
          -habPotForm a θ - B (habEmbedDot τ F θ) (habConjDot τ F ψ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_habPotDual_dot hac ha ha2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_habPotBilin_dot hac ha ha2
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun τ hτ F ε hε hCε hp hm => ?_⟩
  obtain ⟨ℓ, hℓ, hℓu⟩ := h₁ τ hτ F ε hε hp
  obtain ⟨B, hB, hBu⟩ := h₂ τ hτ F ε hε hm
  have hB' : ‖B‖ ≤ max C₁ C₂ * ε :=
    hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  have hℓ' : ‖-ℓ‖ ≤ max C₁ C₂ * ε := by
    rw [norm_neg]; exact hℓ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have hS : ‖habSesqOfBilin τ F B‖ ≤ 1 / 2 := (norm_habSesqOfBilin_le τ F B).trans (hB'.trans hCε)
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F hS (-ℓ)
  refine ⟨ψ, B, hBu, hB', hψn.trans (by linarith), fun θ => ?_⟩
  have hfix := (habCGO_fixed_iff (habPhaseDot τ F) (habSesqOfBilin τ F B) (-ℓ) ψ).mp
    (by rwa [habCGOSrcDot, habCGOOpDot] at hψ) ((habPhaseDot τ F).symm (habEmbedDot τ F θ))
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_eq_flip] at hfix
  rw [hfix, neg_apply, hℓu, habSesqOfBilin_apply, sub_eq_add_neg]

end Sesq

end MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
