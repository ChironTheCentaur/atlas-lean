/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
public import MathlibExt.Analysis.Scattering.FrameVariationKN3D

/-!
# The `E_frame` kernel is a variable-symbol operator (E_frame route (ii-a), piece 4a)

Rung 4d's frame error on a box is

  `E_frame(Z, Δ) = φ(Z) · (|det D(Z)|⁻¹ K_{p(Z)}(D(Z)⁻¹ Δ) − K_{p_j}(Δ))`,
  `D(Z) = diag(a(Z)², a(Z), a(Z))`,

with `K_p` the frozen normal kernel of `ScatteringTensorFrozenKernel3D` (#1689) and `φ` the box
cut-off. Here we show that the operator `u ↦ ∫ E_frame(Z, Δ) u(Z + Δ) dΔ` is exactly the
variable-symbol operator `knOp` of `FrameVariationKN3D` with symbol

  `b(Z, ν) = φ(Z) · (a⁻² Λ_a(i) Λ_a(j) · symP(frameParam a(Z) p(Z), 2πν) − symP(p_j, 2πν))`,

in which only the parameters depend on `Z` (`symP_frame`): no frequency derivatives are needed for
the `Z`-regularity of `b`.

## Main results

* `integral_comp_frameFreq`: `∫ f(Dx) dx = |a⁴|⁻¹ ∫ f`.
* `conv_eq_fourierInv`: a translation-invariant `L¹` kernel acts as the Fourier multiplier
  `∫ K(Δ) e^{2πi⟨Δ, ν⟩} dΔ`.
* `fourier_frameKernel`: the Fourier transform of the kernel in the moving frame.
* `eFrameOp_eq_knOp`: the identification, for continuous `u ∈ L¹` with `𝓕u ∈ L¹`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrameVariationLink3D

open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
open MathlibExt.Analysis.Scattering.FrameVariationKN3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `ζ ↦ Dᵀζ = (a²ζ₀, aζ₁, aζ₂)` as a linear map. -/
def frameFreqL (a : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := frameFreq a
  map_add' x y := by ext k; fin_cases k <;> simp [frameFreq] <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp [frameFreq] <;> ring

theorem det_frameFreqL (a : ℝ) : LinearMap.det (frameFreqL a) = a ^ 4 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, frameFreqL, frameFreq]
  ring

theorem frameFreq_inv {a : ℝ} (ha : a ≠ 0) (x : E3) : frameFreq a⁻¹ (frameFreq a x) = x := by
  ext k; fin_cases k <;> simp [frameFreq] <;> field_simp

theorem frameFreq_inv' {a : ℝ} (ha : a ≠ 0) (x : E3) : frameFreq a (frameFreq a⁻¹ x) = x := by
  ext k; fin_cases k <;> simp [frameFreq] <;> field_simp

/-- `ζ ↦ Dᵀζ` as a measurable equivalence (`a ≠ 0`). -/
def frameFreqE {a : ℝ} (ha : a ≠ 0) : E3 ≃ᵐ E3 where
  toFun := frameFreq a
  invFun := frameFreq a⁻¹
  left_inv := frameFreq_inv ha
  right_inv := frameFreq_inv' ha
  measurable_toFun := (LinearMap.continuous_of_finiteDimensional (frameFreqL a)).measurable
  measurable_invFun := (LinearMap.continuous_of_finiteDimensional (frameFreqL a⁻¹)).measurable

theorem map_frameFreq {a : ℝ} (ha : a ≠ 0) :
    Measure.map (frameFreq a) (volume : Measure E3) = ENNReal.ofReal |(a ^ 4)⁻¹| • volume := by
  have hdet : LinearMap.det (frameFreqL a) ≠ 0 := by rw [det_frameFreqL]; positivity
  have hm := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure E3)) hdet
  rw [det_frameFreqL] at hm
  exact hm

/-- Change of variables: `∫ f(Dx) dx = |det D|⁻¹ ∫ f`, `det D = a⁴`. -/
theorem integral_comp_frameFreq {a : ℝ} (ha : a ≠ 0) (f : E3 → ℂ) :
    ∫ x, f (frameFreq a x) = |(a ^ 4)⁻¹| • ∫ x, f x := by
  have h := (frameFreqE ha).measurableEmbedding.integral_map (μ := volume) f
  change ∫ y, f y ∂(Measure.map (frameFreq a) volume) = ∫ x, f (frameFreq a x) at h
  rw [← h, map_frameFreq ha, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integrable_comp_frameFreq {a : ℝ} (ha : a ≠ 0) {f : E3 → ℂ} (hf : Integrable f) :
    Integrable (fun x => f (frameFreq a x)) := by
  have h := (frameFreqE ha).measurableEmbedding.integrable_map_iff (μ := volume) (g := f)
  change Integrable f (Measure.map (frameFreq a) volume) ↔
    Integrable (fun x => f (frameFreq a x)) volume at h
  rw [← h, map_frameFreq ha]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem inner_frameFreq (a : ℝ) (x y : E3) :
    inner ℝ (frameFreq a x) y = inner ℝ x (frameFreq a y) := by
  simp [frameFreq, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring


/-- A translation-invariant kernel acts as the Fourier multiplier `∫ K(Δ) e^{2πi⟨Δ,ν⟩} dΔ`. -/
theorem conv_eq_fourierInv {K : E3 → ℂ} (hK : Integrable K) {u : E3 → ℂ} (hu_c : Continuous u)
    (hu : Integrable u) (hu3 : Integrable (𝓕 u)) (Z : E3) :
    ∫ Δ, K Δ * u (Z + Δ) = 𝓕⁻ (fun ν => (∫ Δ, K Δ * 𝐞 ⟪Δ, ν⟫) * 𝓕 u ν) Z := by
  have hF := continuous_fourier_of_integrable hu
  set G : E3 → E3 → ℂ := fun Δ ν => K Δ * (𝐞 ⟪ν, Z + Δ⟫ • 𝓕 u ν) with hG
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
    refine hK.1.comp_fst.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_fourierChar.comp (by fun_prop)).smul (hF.comp continuous_snd)
  have hGint : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hK.norm.mul_prod hu3.norm).mono' hGm (ae_of_all _ fun p => ?_)
    obtain ⟨Δ, ν⟩ := p
    simp only [Function.uncurry_apply_pair, hG, norm_mul, Circle.norm_smul, le_refl]
  have hinv : ∀ Δ, u (Z + Δ) = ∫ ν, 𝐞 ⟪ν, Z + Δ⟫ • 𝓕 u ν := fun Δ => by
    have := congrFun (hu_c.fourierInv_fourier_eq hu hu3) (Z + Δ)
    rw [← this, fourierInv_eq]
  have e1 : ∫ Δ, K Δ * u (Z + Δ) = ∫ Δ, ∫ ν, G Δ ν := by
    refine integral_congr_ae (ae_of_all _ fun Δ => ?_)
    simp only [hG]
    rw [hinv Δ, integral_const_mul]
  rw [e1, integral_integral_swap hGint, fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ν => ?_)
  simp only [hG, Circle.smul_def, smul_eq_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Δ => ?_)
  have : 𝐞 ⟪ν, Z + Δ⟫ = 𝐞 ⟪ν, Z⟫ * 𝐞 ⟪Δ, ν⟫ := by
    rw [inner_add_right, real_inner_comm Δ ν, AddChar.map_add_eq_mul]
  simp only []
  rw [this, Circle.coe_mul]
  ring


/-- The frozen kernel read in the frame `D = diag(a², a, a)`: `|det D|⁻¹ K_p(D⁻¹ Δ)`. -/
def frameKernel (a F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  (a ^ 4)⁻¹ * frozenNormalKernel F a₁ a₂ b S χ i j (frameFreq a⁻¹ Δ)

/-- The parameter vector `(F, F, a₁, a₂, b)` of the frozen kernel (`F_z = F_w = F`). -/
def kerParam (F a₁ a₂ b : ℝ) : Fin 5 → ℝ := ![F, F, a₁, a₂, b]

/-- **Fourier transform of the frozen kernel in the moving frame**: by the change of variables
`Δ = DΔ'` it is the frozen symbol at `2πDν`, and by the frame identity (`symP_frame`) this is
`a⁻² Λ_a(i) Λ_a(j)` times the symbol with parameters `frameParam a p` at `2πν`. -/
theorem fourier_frameKernel {a F κ_min κ_max a₁ a₂ b S : ℝ} (ha : 0 < a) (hF : 0 < F)
    (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3, ((frameKernel a F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * (𝐞 ⟪Δ, ν⟫ : ℂ) =
      ((a⁻¹ ^ 2 * frameDiag a i * frameDiag a j : ℝ) : ℂ) *
        symP S χ (frameParam a (kerParam F a₁ a₂ b)) ((2 * Real.pi) • ν) i j := by
  have ha0 : a ≠ 0 := ha.ne'
  set h : E3 → ℂ := fun Δ' => (((a ^ 4)⁻¹ : ℝ) : ℂ) *
    (((frozenNormalKernel F a₁ a₂ b S χ i j Δ' : ℝ) : ℂ) * (𝐞 ⟪Δ', frameFreq a ν⟫ : ℂ)) with hh
  have e1 : (fun Δ : E3 => ((frameKernel a F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * (𝐞 ⟪Δ, ν⟫ : ℂ)) =
      fun Δ => h (frameFreq a⁻¹ Δ) := by
    funext Δ
    simp only [hh, frameKernel]
    rw [← inner_frameFreq, frameFreq_inv' ha0]
    push_cast; ring
  rw [e1, integral_comp_frameFreq (inv_ne_zero ha0), hh, integral_const_mul,
    fourier_frozenNormalKernel hF hκmin hS hbend hχ_cont i j (frameFreq a ν)]
  have hpow : |((a⁻¹) ^ 4)⁻¹| = a ^ 4 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [hpow, ← symP_frame ha]
  obtain ⟨h0, h1, h2⟩ := frameFreq_apply a ν
  obtain ⟨g0, g1, g2⟩ := frameFreq_apply a ((2 * Real.pi) • ν)
  simp only [symP, kerParam, h0, h1, h2, g0, g1, g2, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  rw [Complex.real_smul]
  have : ((a ^ 4 : ℝ) : ℂ) * (((a ^ 4)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← mul_assoc, this, one_mul]
  congr 1 <;> ring

/-- Admissible kernel parameters `p = (F, a₁, a₂, b)`: `F > 0` and the bend form pinched in
`[κ_min, κ_max]` with `κ_min > 0` (the hypotheses of #1689's kernel formulas). -/
def KerAdmissible (p : Fin 4 → ℝ) : Prop :=
  0 < p 0 ∧ ∃ κ_min κ_max : ℝ, 0 < κ_min ∧ ∀ θ : ℝ,
    κ_min ≤ bendForm (p 1) (p 2) (p 3) (Real.cos θ) (Real.sin θ) ∧
      bendForm (p 1) (p 2) (p 3) (Real.cos θ) (Real.sin θ) ≤ κ_max

/-- `(F, a₁, a₂, b) ↦ (F, F, a₁, a₂, b)`. -/
def kerParam4 (p : Fin 4 → ℝ) : Fin 5 → ℝ := kerParam (p 0) (p 1) (p 2) (p 3)

theorem integrable_char_mul {K : E3 → ℂ} (hK : Integrable K) (ν : E3) :
    Integrable (fun Δ => K Δ * (𝐞 ⟪Δ, ν⟫ : ℂ)) := by
  refine hK.norm.mono' (hK.1.mul ?_) (ae_of_all _ fun Δ => ?_)
  · exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).aestronglyMeasurable
  · rw [norm_mul, Circle.norm_coe, mul_one]

theorem integrable_frameKernel {a : ℝ} (ha : 0 < a) {p : Fin 4 → ℝ} (hp : KerAdmissible p)
    (S : ℝ) (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) :
    Integrable (fun Δ => ((frameKernel a (p 0) (p 1) (p 2) (p 3) S χ i j Δ : ℝ) : ℂ)) := by
  obtain ⟨hF, κ₀, κ₁, hκ, hb⟩ := hp
  have h := (integrable_frozenNormalKernel hF hκ hS hb hχ i j).ofReal (𝕜 := ℂ)
  have h2 := (integrable_comp_frameFreq (inv_ne_zero ha.ne') h).const_mul (((a ^ 4)⁻¹ : ℝ) : ℂ)
  refine h2.congr (ae_of_all _ fun Δ => ?_)
  simp only [frameKernel]
  exact (Complex.ofReal_mul _ _).symm

/-- **The `E_frame` kernel** on the box with cut-off `φ`: at `Z`, the frozen kernel in the frame
`D(Z) = diag(a(Z)², a(Z), a(Z))` with parameters `p(Z)`, minus the base kernel `K_{p_j}`. -/
def eFrameKer (S : ℝ) (χ : ℝ → ℝ) (φ aZ : E3 → ℝ) (pZ : E3 → Fin 4 → ℝ)
    (pj : Fin 4 → ℝ) (i j : Fin 6) (Z Δ : E3) : ℂ :=
  (φ Z : ℂ) * (((frameKernel (aZ Z) (pZ Z 0) (pZ Z 1) (pZ Z 2) (pZ Z 3) S χ i j Δ : ℝ) : ℂ) -
    ((frozenNormalKernel (pj 0) (pj 1) (pj 2) (pj 3) S χ i j Δ : ℝ) : ℂ))

/-- The `(i, j)` entry of `φ E_frame`: `(E u)(Z) = ∫ e(Z, Δ) u(Z + Δ) dΔ`. -/
def eFrameOp (S : ℝ) (χ : ℝ → ℝ) (φ aZ : E3 → ℝ) (pZ : E3 → Fin 4 → ℝ)
    (pj : Fin 4 → ℝ) (i j : Fin 6) (u : E3 → ℂ) (Z : E3) : ℂ :=
  ∫ Δ, eFrameKer S χ φ aZ pZ pj i j Z Δ * u (Z + Δ)

/-- **The `E_frame` symbol** (via the frame identity, only parameters move with `Z`):
`b(Z, ν) = φ(Z)·[a⁻² Λ_a(i) Λ_a(j) · symP(frameParam a(Z) p(Z), 2πν) − symP(p_j, 2πν)]`. -/
def eFrameSym (S : ℝ) (χ : ℝ → ℝ) (φ aZ : E3 → ℝ) (pZ : E3 → Fin 4 → ℝ)
    (pj : Fin 4 → ℝ) (i j : Fin 6) (Z ν : E3) : ℂ :=
  (φ Z : ℂ) * (((aZ Z)⁻¹ ^ 2 * frameDiag (aZ Z) i * frameDiag (aZ Z) j : ℝ) *
      symP S χ (frameParam (aZ Z) (kerParam4 (pZ Z))) ((2 * Real.pi) • ν) i j -
    symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j)

/-- The base kernel's Fourier transform in `symP` form. -/
theorem fourier_baseKernel {p : Fin 4 → ℝ} (hp : KerAdmissible p) {S : ℝ} (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3, ((frozenNormalKernel (p 0) (p 1) (p 2) (p 3) S χ i j Δ : ℝ) : ℂ) * (𝐞 ⟪Δ, ν⟫ : ℂ) =
      symP S χ (kerParam4 p) ((2 * Real.pi) • ν) i j := by
  obtain ⟨hF, κ₀, κ₁, hκ, hb⟩ := hp
  rw [fourier_frozenNormalKernel hF hκ hS hb hχ i j ν]
  simp [symP, kerParam4, kerParam]

/-- **Piece 4a: the `E_frame` operator is the variable-symbol operator of `eFrameSym`.** -/
theorem eFrameOp_eq_knOp {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ}
    (ha : ∀ Z, 0 < aZ Z) (hp : ∀ Z, KerAdmissible (pZ Z)) (hpj : KerAdmissible pj)
    (i j : Fin 6) {u : E3 → ℂ} (hu_c : Continuous u) (hu : Integrable u)
    (hu3 : Integrable (𝓕 u)) (Z : E3) :
    eFrameOp S χ φ aZ pZ pj i j u Z = knOp (eFrameSym S χ φ aZ pZ pj i j) u Z := by
  have h1 := integrable_frameKernel (ha Z) (hp Z) S hS hχ i j
  obtain ⟨hF, κ₀, κ₁, hκ, hb⟩ := hpj
  have h2 := (integrable_frozenNormalKernel hF hκ hS hb hχ i j).ofReal (𝕜 := ℂ)
  have hK : Integrable (eFrameKer S χ φ aZ pZ pj i j Z) := (h1.sub h2).const_mul _
  rw [eFrameOp, conv_eq_fourierInv hK hu_c hu hu3 Z, knOp]
  simp only [fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ν => ?_)
  refine congrArg (fun c : ℂ => 𝐞 ⟪ν, Z⟫ • (c * 𝓕 u ν)) ?_
  obtain ⟨hFZ, κ₀', κ₁', hκ', hb'⟩ := hp Z
  have hs : ∫ Δ, ((((frameKernel (aZ Z) (pZ Z 0) (pZ Z 1) (pZ Z 2) (pZ Z 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ)) - ((frozenNormalKernel (pj 0) (pj 1) (pj 2) (pj 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ)) =
      (∫ Δ, ((frameKernel (aZ Z) (pZ Z 0) (pZ Z 1) (pZ Z 2) (pZ Z 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ)) -
        ∫ Δ, ((frozenNormalKernel (pj 0) (pj 1) (pj 2) (pj 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ) :=
    integral_sub (integrable_char_mul h1 ν) (integrable_char_mul h2 ν)
  have e : (fun Δ => eFrameKer S χ φ aZ pZ pj i j Z Δ * (𝐞 ⟪Δ, ν⟫ : ℂ)) = fun Δ =>
      (φ Z : ℂ) * ((((frameKernel (aZ Z) (pZ Z 0) (pZ Z 1) (pZ Z 2) (pZ Z 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ)) - ((frozenNormalKernel (pj 0) (pj 1) (pj 2) (pj 3) S χ i j Δ : ℝ) : ℂ) *
        (𝐞 ⟪Δ, ν⟫ : ℂ)) := by
    funext Δ; simp only [eFrameKer]; ring
  rw [e, integral_const_mul, hs, fourier_frameKernel (ha Z) hFZ hκ' hS hb' hχ i j ν,
    fourier_baseKernel ⟨hF, κ₀, κ₁, hκ, hb⟩ hS hχ i j ν]
  rfl

end MathlibExt.Analysis.Scattering.FrameVariationLink3D
